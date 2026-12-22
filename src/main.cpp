/*
 * ESP32-CAM Switchカウンター 修正版 v2
 *
 * 元コードからの主な修正:
 *  - Bluetooth未接続の間はカウントを進めない。送信途中で切断したら
 *    一時停止し、再開時に同じ番号を最初から送り直す。
 *  - 休憩の残り時間・セット進捗・完了状態・最新写真パスを保存し、
 *    電源断から復帰できるようにした。最大値到達後は再送しない。
 *  - 送信中のWeb操作（セット/開始/一時停止）は現在の番号が終わるまで
 *    保留し、状態が途中で壊れないようにした。
 *  - サブコマンド応答を拡充（0x00/0x03/0x04/0x08/0x21/0x22/0x30/0x40/0x48等）、
 *    振動のみのレポート0x10をサブコマンドと誤解釈しない。
 *    ※0x21応答はレポートIDを除く48バイトが正しい長さ（元コードのままで正解）。
 *  - QoSのservice_type=0（no traffic）をBest Effortに修正。
 *    SSPのIO能力をNoInputNoOutputに設定。
 *  - カメラ/SD/Wi-Fi/Bluetooth初期化の成否をWeb画面とシリアルに表示。
 *  - 写真の上書き防止（同名があれば _2, _3... を付ける）、
 *    書き込み失敗の検出、SD再初期化の試行。
 *  - Web画面HTMLを静的文字列化し、メモリ使用量を削減。
 *
 * ビルド注意:
 *  Arduino-ESP32標準ライブラリはBluetooth HIDデバイス機能が無効なため、
 *  そのままではリンクできない。同梱のplatformio.ini + sdkconfig.defaults
 *  （Arduino + ESP-IDF併用、CONFIG_BT_HID_ENABLED=y）でビルドすること。
 */

#include <Arduino.h>
#include <Preferences.h>
#include <WiFi.h>
#include <WebServer.h>
#include "esp_camera.h"
#include "FS.h"
#include "SD_MMC.h"

#include "esp_bt.h"
#include "esp_bt_main.h"
#include "esp_bt_device.h"
#include "esp_gap_bt_api.h"
#include "esp_hidd_api.h"

Preferences prefs;
WebServer server(80);

// 1. スマホ接続用 Wi-Fi設定
// パスワードはWeb画面から変更でき、本体に保存される。
// 忘れた場合は、GPIO13とGNDをショートした状態で電源を入れるか、
// 起動後10秒以内に電源を切る操作を3回繰り返すか、
// シリアルから reset-pass コマンドを送ると初期値に戻る。
const char* AP_SSID = "ESP32-Switch-Counter";
const char* AP_PASS_DEFAULT = "12345678";
#define PASS_RESET_GPIO 13
String apPassword = AP_PASS_DEFAULT;
unsigned long wifiRestartAt = 0;  // 0以外なら、その時刻に再起動して新パスワードを反映
bool bootStreakCleared = false;   // 起動後10秒経過で電源入れ直し回数をリセット済みか
String serialLine = "";           // シリアルコマンド受信バッファ

// 2. カメラ・LEDピン設定 (AI-Thinker ESP32-CAM 標準)
#define PWDN_GPIO_NUM     32
#define RESET_GPIO_NUM    -1
#define XCLK_GPIO_NUM      0
#define SIOD_GPIO_NUM     26
#define SIOC_GPIO_NUM     27
#define Y9_GPIO_NUM       35
#define Y8_GPIO_NUM       34
#define Y7_GPIO_NUM       39
#define Y6_GPIO_NUM       36
#define Y5_GPIO_NUM       21
#define Y4_GPIO_NUM       19
#define Y3_GPIO_NUM       18
#define Y2_GPIO_NUM        5
#define VSYNC_GPIO_NUM    25
#define HREF_GPIO_NUM     23
#define PCLK_GPIO_NUM     22
#define FLASH_LED_GPIO     4

// 3. カウンター・タイミング設定
const uint8_t BATCH_LIMIT = 6;
const unsigned long REST_DURATION_MS = 1805000UL;  // 30分05秒
const unsigned long START_WAIT_MS = 15000UL;
const unsigned long PHOTO_DELAY_MS = 2000UL;
const int PRESS_HOLD_MS = 100;
const int DIGIT_GAP_MS  = 200;
const unsigned long INPUT_INTERVAL_MS = 800UL;  // 番号と番号の間の空き時間
const unsigned long REST_SAVE_INTERVAL_MS = 30000UL;

// 4. 状態管理変数（4〜8桁可変対応）
uint8_t digitLength = 4;
uint32_t maxCount = 9999;
uint32_t currentCount = 0;
uint8_t batchCounter = 0;
String lastPhotoPath = "";
String lastError = "";

bool isWaitingStart = true;
bool isRunning = false;
bool isResting = false;
bool isCompleted = false;
bool btLostMidNumber = false;
bool busyProcessing = false;  // 番号送信〜撮影の最中はWeb操作を保留する

unsigned long bootTime = 0;
unsigned long lastTick = 0;
unsigned long restStartTime = 0;
unsigned long restRemainingMs = REST_DURATION_MS;
unsigned long lastKeepAlive = 0;
unsigned long lastRestSave = 0;
unsigned long lastBtPoll = 0;

bool cameraAvailable = false;
bool sdAvailable = false;
bool wifiOk = false;
volatile bool btInitOk = false;
volatile bool btConnected = false;

// 送信中に受けたWeb操作の保留キュー（最新の1件だけ保持）
enum PendingAction { PENDING_NONE, PENDING_PAUSE, PENDING_START, PENDING_SET };
PendingAction pendingAction = PENDING_NONE;
uint8_t pendingDigits = 4;
uint32_t pendingNum = 0;
bool pendingHasNum = false;

uint32_t calcMaxCount(uint8_t digits) {
  uint32_t m = 1;
  for (uint8_t i = 0; i < digits; i++) m *= 10;
  return m - 1;
}

// ---- 永続化 ------------------------------------------------------------
// 番号ごとの進捗（現在値とセット進捗）だけを保存する軽い保存
void saveProgress() {
  prefs.putULong("count", currentCount);
  prefs.putUChar("batch", batchCounter);
}

// 状態遷移時の全保存
void saveFullState() {
  prefs.putUChar("digits", digitLength);
  saveProgress();
  prefs.putBool("resting", isResting);
  prefs.putULong("restRemain", (uint32_t)restRemainingMs);
  prefs.putBool("completed", isCompleted);
  prefs.putString("lastPhoto", lastPhotoPath);
}

void setError(const String& msg) {
  lastError = msg;
  Serial.println("[エラー] " + msg);
}

// 5. Switch Proコントローラー Bluetooth HID 通信エンジン
static volatile uint8_t report_timer = 0;
static portMUX_TYPE reportMux = portMUX_INITIALIZER_UNLOCKED;

static const uint8_t procon_hid_descriptor[] = {
  0x05, 0x01, 0x09, 0x05, 0xA1, 0x01, 0x85, 0x30, 0x05, 0x01, 0x05, 0x09,
  0x19, 0x01, 0x29, 0x0A, 0x15, 0x00, 0x25, 0x01, 0x75, 0x01, 0x95, 0x0A,
  0x55, 0x00, 0x65, 0x00, 0x81, 0x02, 0x05, 0x09, 0x19, 0x0B, 0x29, 0x0E,
  0x15, 0x00, 0x25, 0x01, 0x75, 0x01, 0x95, 0x04, 0x81, 0x02, 0x75, 0x01,
  0x95, 0x02, 0x81, 0x03, 0x0B, 0x01, 0x00, 0x01, 0x00, 0xA1, 0x00, 0x0B,
  0x30, 0x00, 0x01, 0x00, 0x0B, 0x31, 0x00, 0x01, 0x00, 0x0B, 0x32, 0x00,
  0x01, 0x00, 0x0B, 0x35, 0x00, 0x01, 0x00, 0x15, 0x00, 0x27, 0xFF, 0xFF,
  0x00, 0x00, 0x75, 0x10, 0x95, 0x04, 0x81, 0x02, 0xC0, 0x0B, 0x39, 0x00,
  0x01, 0x00, 0x15, 0x00, 0x25, 0x07, 0x35, 0x00, 0x46, 0x3B, 0x01, 0x65,
  0x14, 0x75, 0x04, 0x95, 0x01, 0x81, 0x02, 0x05, 0x09, 0x19, 0x0F, 0x29,
  0x12, 0x15, 0x00, 0x25, 0x01, 0x75, 0x01, 0x95, 0x04, 0x81, 0x02, 0x75,
  0x08, 0x95, 0x34, 0x81, 0x03, 0x06, 0x00, 0xFF, 0x85, 0x21, 0x09, 0x01,
  0x75, 0x08, 0x95, 0x3F, 0x81, 0x03, 0x85, 0x81, 0x09, 0x02, 0x75, 0x08,
  0x95, 0x3F, 0x81, 0x03, 0x85, 0x01, 0x09, 0x03, 0x75, 0x08, 0x95, 0x3F,
  0x91, 0x83, 0x85, 0x10, 0x09, 0x04, 0x75, 0x08, 0x95, 0x3F, 0x91, 0x83,
  0x85, 0x80, 0x09, 0x05, 0x75, 0x08, 0x95, 0x3F, 0x91, 0x83, 0x85, 0x82,
  0x09, 0x06, 0x75, 0x08, 0x95, 0x3F, 0x91, 0x83, 0xC0
};

static esp_hidd_app_param_t app_param = {
  .name = "Wireless Gamepad",  // SDPサービス名（実機確認済み実装に合わせる）
  .description = "Nintendo Switch Pro Controller",
  .provider = "Nintendo",
  .subclass = 0x08,
  .desc_list = (uint8_t*)procon_hid_descriptor,
  .desc_list_len = (int)sizeof(procon_hid_descriptor)
};

// service_type: 0=no traffic, 1=best effort, 2=guaranteed
static esp_hidd_qos_param_t both_qos = {
  .service_type = 1,
  .token_rate = 0,          // 0 = don't care
  .token_bucket_size = 0,
  .peak_bandwidth = 0,      // 0 = don't care
  .access_latency = 11250,  // microseconds
  .delay_variation = 0
};

uint8_t btnRight = 0;
uint8_t btnShared = 0;
uint8_t btnLeft = 0;
uint16_t stickLX = 2048;
uint16_t stickLY = 2048;
uint16_t stickRX = 2048;
uint16_t stickRY = 2048;

void clearInputs() {
  portENTER_CRITICAL(&reportMux);
  btnRight = 0;
  btnShared = 0;
  btnLeft = 0;
  stickLX = stickLY = stickRX = stickRY = 2048;
  portEXIT_CRITICAL(&reportMux);
}

// レポート先頭12バイト（タイマー〜バイブレーター）を埋める
void fillReportHeader(uint8_t* rep) {
  uint8_t bR, bS, bL;
  uint16_t lx, ly, rx, ry;
  portENTER_CRITICAL(&reportMux);
  rep[0] = report_timer++;
  bR = btnRight; bS = btnShared; bL = btnLeft;
  lx = stickLX; ly = stickLY; rx = stickRX; ry = stickRY;
  portEXIT_CRITICAL(&reportMux);

  rep[1] = 0x81;  // 電池: 満充電相当
  rep[2] = bR;
  rep[3] = bS;
  rep[4] = bL;
  rep[5] = lx & 0xFF;
  rep[6] = ((lx >> 8) & 0x0F) | ((ly & 0x0F) << 4);
  rep[7] = (ly >> 4) & 0xFF;
  rep[8]  = rx & 0xFF;
  rep[9]  = ((rx >> 8) & 0x0F) | ((ry & 0x0F) << 4);
  rep[10] = (ry >> 4) & 0xFF;
}

void sendProConReport() {
  if (!btConnected) return;
  uint8_t rep[48] = {0};
  fillReportHeader(rep);
  rep[11] = 0x09;  // バイブレーター入力レポート
  esp_bt_hid_device_send_report(ESP_HIDD_REPORT_TYPE_INTRDATA, 0x30, sizeof(rep), rep);
}

void smartDelay(unsigned long ms) {
  unsigned long start = millis();
  while (millis() - start < ms) {
    server.handleClient();
    if (btConnected && (millis() - lastBtPoll >= 100)) {
      lastBtPoll = millis();
      sendProConReport();
    }
    delay(2);
  }
}

// SPIフラッシュの仮想領域。途中アドレスからの読み出しにも対応する
struct SpiRegion {
  uint32_t base;
  const uint8_t* data;
  uint8_t len;
};
static const uint8_t spiColors[] = {
  0x32, 0x32, 0x32, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
};
static const uint8_t spiCalLeft[] = {
  0x00, 0x07, 0x70, 0x00, 0x08, 0x80, 0x00, 0x07, 0x70
};
static const uint8_t spiCalRight[] = {
  0x00, 0x08, 0x80, 0x00, 0x07, 0x70, 0x00, 0x07, 0x70
};
static const uint8_t spiCalBoth[] = {
  0x00, 0x07, 0x70, 0x00, 0x08, 0x80, 0x00, 0x07, 0x70,
  0x00, 0x08, 0x80, 0x00, 0x07, 0x70, 0x00, 0x07, 0x70
};
static const SpiRegion spiRegions[] = {
  {0x603D, spiCalBoth,  sizeof(spiCalBoth)},   // ユーザー校正値
  {0x6050, spiColors,   sizeof(spiColors)},    // 本体・ボタン色
  {0x6086, spiCalLeft,  sizeof(spiCalLeft)},   // 左スティック工場校正値
  {0x6098, spiCalRight, sizeof(spiCalRight)},  // 右スティック工場校正値
};

// data はレポートIDを除いた出力レポート0x01の中身
// （[0]=タイマー, [1..8]=振動, [9]=サブコマンドID, [10..]=引数）
void handleSwitchSubcommand(uint8_t* data, uint16_t len) {
  if (data == nullptr || len < 10) return;
  uint8_t subcmd = data[9];
  uint8_t reply[48] = {0};  // レポートIDを除く48バイトが正しい長さ
  fillReportHeader(reply);
  reply[11] = 0x00;
  reply[13] = subcmd;
  uint8_t* out = &reply[14];  // 応答データ（最大34バイト）

  switch (subcmd) {
    case 0x00:  // コントローラー状態取得
      reply[12] = 0x80;
      out[0] = 0x03;
      break;
    case 0x01:  // Bluetooth手動ペアリング
      reply[12] = 0x81;
      out[0] = 0x03;
      break;
    case 0x02: {  // デバイス情報
      reply[12] = 0x82;
      out[0] = 0x04;  // ファームウェアバージョン
      out[1] = 0x21;
      out[2] = 0x03;  // コントローラータイプ: Pro Controller
      out[3] = 0x02;
      const uint8_t* addr = esp_bt_dev_get_address();
      if (addr != nullptr) memcpy(&out[4], addr, 6);
      out[10] = 0x01;  // SPIの色情報を使う
      out[11] = 0x02;
      break;
    }
    case 0x10: {  // SPIフラッシュ読み出し
      if (len < 15) return;
      reply[12] = 0x90;
      memcpy(out, &data[10], 5);  // アドレスと長さをエコー
      uint32_t addr = (uint32_t)data[10] |
                      ((uint32_t)data[11] << 8) |
                      ((uint32_t)data[12] << 16) |
                      ((uint32_t)data[13] << 24);
      uint8_t readLen = data[14];
      if (readLen > 29) readLen = 29;  // 応答バッファに収まる上限
      memset(&out[5], 0xFF, readLen);  // 未定義領域は消去済みフラッシュ相当
      for (const SpiRegion& r : spiRegions) {
        for (uint8_t i = 0; i < readLen; i++) {
          uint32_t a = addr + i;
          if (a >= r.base && a < r.base + r.len) {
            out[5 + i] = r.data[a - r.base];
          }
        }
      }
      break;
    }
    case 0x21:  // NFC/IR MCU設定
      reply[12] = 0xA0;
      out[0] = 0x01;
      break;
    case 0x04:  // トリガーボタン経過時間
      reply[12] = 0x83;
      break;
    default:  // 0x03 レポートモード, 0x08, 0x22 MCU状態, 0x30 ランプ,
              // 0x38 ホームランプ, 0x40 IMU, 0x41, 0x48 振動 など
      reply[12] = 0x80;
      break;
  }

  esp_bt_hid_device_send_report(ESP_HIDD_REPORT_TYPE_INTRDATA, 0x21, sizeof(reply), reply);
}

void hidCallback(esp_hidd_cb_event_t event, esp_hidd_cb_param_t* param) {
  switch (event) {
    case ESP_HIDD_INIT_EVT:
      esp_bt_hid_device_register_app(&app_param, &both_qos, &both_qos);
      break;
    case ESP_HIDD_REGISTER_APP_EVT:
      if (param->register_app.status == ESP_HIDD_SUCCESS) {
        btInitOk = true;
        esp_bt_gap_set_scan_mode(ESP_BT_CONNECTABLE, ESP_BT_GENERAL_DISCOVERABLE);
        Serial.println("[BT] Pro Controllerとしてペアリング待機中");
      } else {
        Serial.printf("[BTエラー] アプリ登録失敗 status=%d\n", param->register_app.status);
      }
      break;
    case ESP_HIDD_OPEN_EVT:
      if (param->open.status == ESP_HIDD_SUCCESS) {
        btConnected = true;
        // 接続中は他の機器から見えないようにする
        esp_bt_gap_set_scan_mode(ESP_BT_CONNECTABLE, ESP_BT_NON_DISCOVERABLE);
        Serial.println("[BT接続完了] Nintendo Switchと接続しました");
      } else {
        Serial.printf("[BTエラー] 接続失敗 status=%d\n", param->open.status);
      }
      break;
    case ESP_HIDD_CLOSE_EVT:
      btConnected = false;
      clearInputs();
      Serial.println("[BT切断] Switchとの接続が切れました。再接続待機中...");
      esp_bt_gap_set_scan_mode(ESP_BT_CONNECTABLE, ESP_BT_GENERAL_DISCOVERABLE);
      break;
    case ESP_HIDD_INTR_DATA_EVT:
      // 0x01だけがサブコマンド付き。0x10は振動のみなので応答しない
      if (param->intr_data.report_id == 0x01) {
        handleSwitchSubcommand(param->intr_data.data, param->intr_data.len);
      }
      break;
    default:
      break;
  }
}

bool initSwitchBluetooth() {
  if (!btStart()) {
    setError("Bluetoothコントローラーの起動に失敗");
    return false;
  }
  esp_err_t err = esp_bluedroid_init();
  if (err != ESP_OK && err != ESP_ERR_INVALID_STATE) {
    setError("Bluedroid初期化に失敗: " + String((int)err));
    return false;
  }
  err = esp_bluedroid_enable();
  if (err != ESP_OK && err != ESP_ERR_INVALID_STATE) {
    setError("Bluedroid有効化に失敗: " + String((int)err));
    return false;
  }

  esp_bt_sleep_disable();  // モデムスリープ無効（接続安定化）
#if ESP_IDF_VERSION >= ESP_IDF_VERSION_VAL(5, 0, 0)
  esp_bt_gap_set_device_name("Pro Controller");
#else
  esp_bt_dev_set_device_name("Pro Controller");
#endif

  esp_bt_cod_t cod;
  cod.major = 0x05;  // Peripheral
  cod.minor = 0x02;  // Gamepad
  cod.service = 0x01;  // Limited Discoverable（CoD 0x002508）
  esp_bt_gap_set_cod(cod, ESP_BT_SET_COD_ALL);

  // SSP: 入出力なし（Just Works）として振る舞う
  esp_bt_io_cap_t iocap = ESP_BT_IO_CAP_NONE;
  esp_bt_gap_set_security_param(ESP_BT_SP_IOCAP_MODE, &iocap, sizeof(iocap));
  // レガシーペアリング用PIN
  esp_bt_pin_code_t pin = {'0', '0', '0', '0'};
  esp_bt_gap_set_pin(ESP_BT_PIN_TYPE_FIXED, 4, pin);

  err = esp_bt_hid_device_register_callback(hidCallback);
  if (err != ESP_OK) {
    setError("HIDコールバック登録に失敗: " + String((int)err));
    return false;
  }
  err = esp_bt_hid_device_init();
  if (err != ESP_OK) {
    setError("HIDデバイス初期化に失敗: " + String((int)err));
    return false;
  }
  return true;  // btInitOk は登録完了イベントで立つ
}

// 6. 1文字（0〜9）の入力送信。途中で切断したら false
bool sendDigitToSwitch(char digit) {
  static const uint16_t stickMap[8][2] = {
    {2048, 3800},  // 1: 上
    {3300, 3300},  // 2: 右上
    {3800, 2048},  // 3: 右
    {3300,  800},  // 4: 右下
    {2048,  300},  // 5: 下
    { 800,  800},  // 6: 左下
    { 300, 2048},  // 7: 左
    { 800, 3300}   // 8: 左上
  };

  if (!btConnected) return false;

  portENTER_CRITICAL(&reportMux);
  if (digit == '0') {
    btnRight = 0x02;  // Xボタン
  } else if (digit == '9') {
    btnRight = 0x01;  // Yボタン
  } else if (digit >= '1' && digit <= '8') {
    int idx = digit - '1';
    stickLX = stickMap[idx][0];
    stickLY = stickMap[idx][1];
  }
  portEXIT_CRITICAL(&reportMux);

  sendProConReport();
  smartDelay(PRESS_HOLD_MS);
  clearInputs();
  sendProConReport();

  if (!btConnected) return false;
  smartDelay(DIGIT_GAP_MS);
  return btConnected;
}

bool processCurrentNumber(uint32_t num) {
  char buf[12];
  snprintf(buf, sizeof(buf), "%0*lu", digitLength, (unsigned long)num);
  Serial.printf("BT送信 [%d桁モード] (%d/%d): %s\n",
                digitLength, batchCounter + 1, BATCH_LIMIT, buf);
  for (uint8_t i = 0; i < digitLength; i++) {
    if (!sendDigitToSwitch(buf[i])) return false;
  }
  return true;
}

// ---- Web操作の適用（保留キュー経由でも同じ処理を使う） ------------------
void applySet(uint8_t digits, uint32_t num, bool hasNum) {
  digitLength = digits;
  maxCount = calcMaxCount(digitLength);
  if (hasNum) {
    if (num > maxCount) num = maxCount;
    currentCount = num;
    batchCounter = 0;
    isResting = false;
    restRemainingMs = REST_DURATION_MS;
    isCompleted = false;
    btLostMidNumber = false;
    isWaitingStart = false;
    isRunning = true;
    lastTick = millis();
    Serial.printf("[スマホ設定] %d桁モード / 番号 %0*lu にセットし、開始しました\n",
                  digitLength, digitLength, (unsigned long)currentCount);
  } else {
    if (currentCount > maxCount) currentCount = maxCount;
    Serial.printf("[スマホ設定] %d桁モードに変更しました\n", digitLength);
  }
  saveFullState();
}

void applyStart() {
  if (isCompleted) {
    Serial.println("[スマホ操作] 完了済みです。新しい開始番号をセットしてください");
    return;
  }
  isWaitingStart = false;
  btLostMidNumber = false;
  if (isResting) {
    // 一時停止していた休憩の残りから再開する
    restStartTime = millis() - (REST_DURATION_MS - restRemainingMs);
    lastRestSave = millis();
  }
  isRunning = true;
  lastTick = millis();
  Serial.printf("[スマホ操作] %0*lu から開始 / 再開しました\n",
                digitLength, (unsigned long)currentCount);
}

void applyPause() {
  isWaitingStart = false;
  if (isResting) {
    unsigned long elapsed = millis() - restStartTime;
    restRemainingMs = (elapsed < REST_DURATION_MS)
                          ? (REST_DURATION_MS - elapsed) : 0;
  }
  isRunning = false;
  clearInputs();
  saveFullState();
  Serial.printf("[スマホ操作] 一時停止しました（現在値: %0*lu 保存済）\n",
                digitLength, (unsigned long)currentCount);
}

void applyPending() {
  PendingAction action = pendingAction;
  pendingAction = PENDING_NONE;
  switch (action) {
    case PENDING_SET:   applySet(pendingDigits, pendingNum, pendingHasNum); break;
    case PENDING_START: applyStart(); break;
    case PENDING_PAUSE: applyPause(); break;
    default: break;
  }
}

// 7. スマホ用Web操作画面
String jsonEscape(const String& s) {
  String out;
  for (size_t i = 0; i < s.length(); i++) {
    char c = s[i];
    if (c == '"' || c == '\\') out += '\\';
    if ((uint8_t)c >= 0x20) out += c;
  }
  return out;
}

void handleWebStatusJson() {
  char countBuf[12];
  snprintf(countBuf, sizeof(countBuf), "%0*lu", digitLength, (unsigned long)currentCount);

  String btBadge = btConnected ? "Switch：接続中"
                   : (btInitOk ? "Switch：ペアリング待機中" : "Switch：Bluetooth初期化中/失敗");
  String btColor = btConnected ? "#27ae60" : "#e67e22";
  String stateText;
  String stateColor;

  if (isCompleted) {
    stateText = "全工程完了";
    stateColor = "#1a73e8";
  } else if (btLostMidNumber) {
    stateText = "送信中に切断。一時停止中（再開で同じ番号を再送）";
    stateColor = "#c0392b";
  } else if (isWaitingStart) {
    unsigned long remainWait = (START_WAIT_MS > (millis() - bootTime))
                                   ? (START_WAIT_MS - (millis() - bootTime)) / 1000 : 0;
    stateText = "開始待ち（あと " + String(remainWait) + " 秒で前回値から開始）";
    stateColor = "#e67e22";
  } else if (!isRunning) {
    stateText = isResting ? "一時停止中（休憩の残り " +
                                String(restRemainingMs / 60000) + "分" +
                                String((restRemainingMs / 1000) % 60) + "秒）"
                          : "一時停止中";
    stateColor = "#c0392b";
  } else if (isResting) {
    unsigned long elapsed = millis() - restStartTime;
    unsigned long remainSec = (REST_DURATION_MS > elapsed)
                                  ? (REST_DURATION_MS - elapsed) / 1000 : 0;
    stateText = "休憩中（残り " + String(remainSec / 60) + "分 " +
                String(remainSec % 60) + "秒）";
    stateColor = "#2980b9";
  } else if (!btConnected) {
    stateText = "Switch接続待ち（カウント停止中）";
    stateColor = "#e67e22";
  } else {
    stateText = "自動カウント送信中";
    stateColor = "#27ae60";
  }

  String sysText = String("カメラ:") + (cameraAvailable ? "OK" : "NG") +
                   " SD:" + (sdAvailable ? "OK" : "NG") +
                   " Wi-Fi:" + (wifiOk ? "OK" : "NG");
  if (lastError.length() > 0) sysText += " / " + lastError;

  String json = "{";
  json += "\"btBadge\":\"" + jsonEscape(btBadge) + "\",";
  json += "\"btColor\":\"" + btColor + "\",";
  json += "\"digits\":" + String(digitLength) + ",";
  json += "\"count\":\"" + String(countBuf) + "\",";
  json += "\"stateText\":\"" + jsonEscape(stateText) + "\",";
  json += "\"stateColor\":\"" + stateColor + "\",";
  json += "\"batch\":" + String(batchCounter) + ",";
  json += "\"batchLimit\":" + String(BATCH_LIMIT) + ",";
  json += "\"sysText\":\"" + jsonEscape(sysText) + "\",";
  json += "\"photo\":\"" + jsonEscape(sdAvailable ? lastPhotoPath : String("")) + "\"";
  json += "}";

  server.send(200, "application/json; charset=utf-8", json);
}

bool ensureSD();  // 前方宣言

void handleWebDownloadPhoto() {
  if (!ensureSD() || lastPhotoPath == "") {
    server.send(404, "text/plain; charset=utf-8", "写真がありません");
    return;
  }
  File file = SD_MMC.open(lastPhotoPath, FILE_READ);
  if (!file) {
    server.send(404, "text/plain; charset=utf-8", "ファイルが見つかりません");
    return;
  }
  String filename = lastPhotoPath;
  if (filename.startsWith("/")) filename = filename.substring(1);
  server.sendHeader("Content-Disposition", "attachment; filename=\"" + filename + "\"");
  server.streamFile(file, "image/jpeg");
  file.close();
}

void handleWebDownloadLog() {
  char countBuf[12];
  snprintf(countBuf, sizeof(countBuf), "%0*lu", digitLength, (unsigned long)currentCount);

  String txt = "ESP32-Switch-Counter Status Report\r\n";
  txt += "====================================\r\n";
  txt += "Digit Mode    : " + String(digitLength) + " digits\r\n";
  txt += "Current Count : " + String(countBuf) + "\r\n";
  txt += "Batch Progress: " + String(batchCounter) + " / " + String(BATCH_LIMIT) + "\r\n";
  txt += "Completed     : " + String(isCompleted ? "Yes" : "No") + "\r\n";
  txt += "BT Connected  : " + String(btConnected ? "Yes" : "No") + "\r\n";
  txt += "Camera        : " + String(cameraAvailable ? "OK" : "NG") + "\r\n";
  txt += "SD Available  : " + String(sdAvailable ? "Yes" : "No") + "\r\n";
  txt += "Last Photo    : " + (lastPhotoPath != "" ? lastPhotoPath : "None") + "\r\n";
  txt += "Last Error    : " + (lastError != "" ? lastError : "None") + "\r\n";

  server.sendHeader("Content-Disposition", "attachment; filename=\"counter_status.txt\"");
  server.send(200, "text/plain; charset=utf-8", txt);
}

static const char INDEX_HTML[] = R"HTML(<!DOCTYPE html>
<html lang="ja"><head><meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Switch カウンター操作</title>
<style>
body{font-family:sans-serif;text-align:center;background:#f4f6f9;margin:0;padding:16px;}
.tabs{display:flex;max-width:420px;margin:0 auto 14px;background:#dfe4ea;border-radius:10px;padding:4px;}
.tab{flex:1;padding:10px;border:none;border-radius:8px;font-size:15px;font-weight:bold;cursor:pointer;background:transparent;color:#57606f;}
.tab.active{background:#fff;color:#1a73e8;box-shadow:0 2px 4px rgba(0,0,0,0.1);}
.card{background:#fff;border-radius:12px;padding:20px;max-width:420px;margin:0 auto 16px;box-shadow:0 2px 8px rgba(0,0,0,0.1);}
.num{font-size:44px;font-weight:bold;color:#1a73e8;letter-spacing:3px;margin:10px 0;word-break:break-all;}
.badge{display:inline-block;padding:6px 14px;border-radius:20px;color:#fff;font-weight:bold;font-size:14px;margin:4px;}
select,input{font-size:20px;padding:8px;text-align:center;border:2px solid #ccc;border-radius:8px;margin:4px;}
input{width:180px;}
button.action{font-size:18px;padding:10px 18px;border:none;border-radius:8px;color:#fff;cursor:pointer;margin:6px;}
.btn-set{background:#1a73e8;}.btn-start{background:#27ae60;}.btn-pause{background:#e74c3c;}.btn-dl{background:#8e44ad;width:90%;}
img{max-width:100%;border-radius:8px;margin-top:10px;border:1px solid #ddd;}
.sys{color:#666;font-size:13px;margin-top:8px;word-break:break-all;}
</style></head><body>
<div class="tabs">
<button type="button" id="tabBtnMain" class="tab active" onclick="switchTab('main')">操作・モニター</button>
<button type="button" id="tabBtnDl" class="tab" onclick="switchTab('dl')">ダウンロード</button>
</div>
<div id="viewMain">
<div class="card">
<div id="btBadge" class="badge" style="background:#e67e22;">読み込み中...</div>
<div style="color:#666;font-size:14px;margin-top:10px;">現在のカウント番号（<b id="digitLabel">-桁モード</b>）</div>
<div id="countNum" class="num">----</div>
<div id="stateBadge" class="badge" style="background:#666;">状態取得中...</div>
<p style="margin-top:14px;color:#333;">セット内進捗: <b id="batchText">- / - 回</b></p>
<div id="sysText" class="sys"></div>
</div>
<div class="card"><h3 style="margin-top:0;">桁数(4〜8桁)・開始番号の指定</h3>
<form action="/set" method="GET">
<div><label>桁数: </label><select name="digits" id="digitsSel">
<option value="4">4桁（標準）</option><option value="5">5桁</option>
<option value="6">6桁</option><option value="7">7桁</option><option value="8">8桁</option>
</select></div>
<div><input type="number" name="num" min="0" max="99999999" inputmode="numeric" placeholder="開始番号" required></div>
<button type="submit" class="action btn-set">セットして開始</button></form>
<hr style="border:none;border-top:1px solid #eee;margin:16px 0;">
<a href="/start"><button type="button" class="action btn-start">▶ 開始 / 再開</button></a>
<a href="/pause"><button type="button" class="action btn-pause">⏸ 一時停止</button></a>
</div>
<div class="card"><h3 style="margin-top:0;">Wi-Fiパスワード変更</h3>
<form action="/wifi-pass" method="POST">
<div><input type="password" name="cur" placeholder="現在のパスワード" required></div>
<div><input type="password" name="new" minlength="8" maxlength="63" placeholder="新しいパスワード(8〜63文字)" required></div>
<button type="submit" class="action btn-set">変更して再起動</button></form>
<p style="color:#666;font-size:13px;">変更後は本体が再起動します。新しいパスワードでWi-Fiに接続し直してください。</p>
</div>
<div id="photoCard" class="card" style="display:none;">
<h3 id="photoTitle" style="margin-top:0;">最新の撮影写真</h3>
<img id="photoImg" alt="最新写真">
</div>
</div>
<div id="viewDl" style="display:none;">
<div class="card">
<h3 style="margin-top:0;">データ・写真ダウンロード</h3>
<p style="color:#666;font-size:14px;">SDカード内の最新画像や現在のカウント状況テキストをスマホへ保存できます。</p>
<a href="/download/photo"><button type="button" class="action btn-dl">📷 最新写真を保存 (.jpg)</button></a>
<a href="/download/log"><button type="button" class="action btn-set" style="width:90%;">📄 カウント状況レポート保存 (.txt)</button></a>
</div>
</div>
<script>
function switchTab(t){
  document.getElementById('viewMain').style.display=(t==='main')?'block':'none';
  document.getElementById('viewDl').style.display=(t==='dl')?'block':'none';
  document.getElementById('tabBtnMain').className=(t==='main')?'tab active':'tab';
  document.getElementById('tabBtnDl').className=(t==='dl')?'tab active':'tab';
}
var lastPhoto='';
var digitsInit=false;
function updateStatus(){
  fetch('/status').then(function(r){return r.json();}).then(function(d){
    var bt=document.getElementById('btBadge');bt.textContent=d.btBadge;bt.style.background=d.btColor;
    document.getElementById('digitLabel').textContent=d.digits+'桁モード';
    if(!digitsInit){document.getElementById('digitsSel').value=String(d.digits);digitsInit=true;}
    document.getElementById('countNum').textContent=d.count;
    var st=document.getElementById('stateBadge');st.textContent=d.stateText;st.style.background=d.stateColor;
    document.getElementById('batchText').textContent=d.batch+' / '+d.batchLimit+' 回';
    document.getElementById('sysText').textContent=d.sysText;
    if(d.photo&&d.photo!==lastPhoto){
      lastPhoto=d.photo;
      document.getElementById('photoCard').style.display='block';
      document.getElementById('photoTitle').textContent='最新の撮影写真 ('+d.photo+')';
      document.getElementById('photoImg').src='/latest.jpg?t='+Date.now();
    }
  }).catch(function(){});
}
updateStatus();setInterval(updateStatus,2000);
</script></body></html>)HTML";

void handleWebRoot() {
  server.send(200, "text/html; charset=utf-8", INDEX_HTML);
}

bool parseUintStrict(const String& s, uint32_t& out) {
  if (s.length() == 0 || s.length() > 8) return false;
  uint32_t v = 0;
  for (size_t i = 0; i < s.length(); i++) {
    if (s[i] < '0' || s[i] > '9') return false;
    v = v * 10 + (s[i] - '0');
  }
  out = v;
  return true;
}

void redirectRoot() {
  server.sendHeader("Location", "/");
  server.send(303);
}

void handleWebSetNumber() {
  uint8_t digits = digitLength;
  uint32_t num = 0;
  bool hasNum = server.hasArg("num");

  if (server.hasArg("digits")) {
    uint32_t d;
    if (!parseUintStrict(server.arg("digits"), d) || d < 4 || d > 8) {
      server.send(400, "text/plain; charset=utf-8", "桁数は4〜8で指定してください");
      return;
    }
    digits = (uint8_t)d;
  }
  if (hasNum && !parseUintStrict(server.arg("num"), num)) {
    server.send(400, "text/plain; charset=utf-8", "開始番号は0〜99999999の数字で指定してください");
    return;
  }

  if (busyProcessing) {
    pendingAction = PENDING_SET;
    pendingDigits = digits;
    pendingNum = num;
    pendingHasNum = hasNum;
    Serial.println("[スマホ設定] 送信中のため、現在の番号が終わってから適用します");
  } else {
    applySet(digits, num, hasNum);
  }
  redirectRoot();
}

void handleWebStart() {
  if (busyProcessing) pendingAction = PENDING_START;
  else applyStart();
  redirectRoot();
}

void handleWebPause() {
  if (busyProcessing) pendingAction = PENDING_PAUSE;
  else applyPause();
  redirectRoot();
}

void handleWebWifiPass() {
  if (busyProcessing) {
    server.send(409, "text/plain; charset=utf-8",
                "番号送信中のため変更できません。送信が終わってから再度お試しください");
    return;
  }
  String cur = server.arg("cur");
  String nw = server.arg("new");
  if (cur != apPassword) {
    server.send(403, "text/plain; charset=utf-8", "現在のパスワードが違います");
    return;
  }
  if (nw.length() < 8 || nw.length() > 63) {
    server.send(400, "text/plain; charset=utf-8",
                "新しいパスワードは8〜63文字で指定してください");
    return;
  }
  for (size_t i = 0; i < nw.length(); i++) {
    if ((uint8_t)nw[i] < 0x21 || (uint8_t)nw[i] > 0x7e) {
      server.send(400, "text/plain; charset=utf-8",
                  "パスワードに使えるのは半角英数字と記号です");
      return;
    }
  }
  apPassword = nw;
  prefs.putString("apPass", apPassword);
  saveFullState();
  Serial.println("[Wi-Fi] パスワードを変更しました。再起動します");
  server.send(200, "text/html; charset=utf-8",
              "<!DOCTYPE html><html lang=\"ja\"><head><meta charset=\"UTF-8\">"
              "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1.0\">"
              "<title>パスワード変更</title></head>"
              "<body style=\"font-family:sans-serif;text-align:center;padding:32px;\">"
              "<h3>パスワードを変更しました</h3>"
              "<p>本体が再起動します。新しいパスワードでWi-Fi "
              "ESP32-Switch-Counter に接続し直してから、"
              "http://192.168.4.1 を開いてください。</p></body></html>");
  wifiRestartAt = millis() + 1500;
}

void handleWebLatestPhoto() {
  if (!ensureSD() || lastPhotoPath == "") {
    server.send(404, "text/plain; charset=utf-8", "写真がありません");
    return;
  }
  File file = SD_MMC.open(lastPhotoPath, FILE_READ);
  if (!file) {
    server.send(404, "text/plain; charset=utf-8", "ファイルが見つかりません");
    return;
  }
  server.streamFile(file, "image/jpeg");
  file.close();
}

// 8. カメラ・SDカード初期化＆撮影保存
bool initCamera() {
  camera_config_t config = {};
  config.ledc_channel = LEDC_CHANNEL_0;
  config.ledc_timer = LEDC_TIMER_0;
  config.pin_d0 = Y2_GPIO_NUM;
  config.pin_d1 = Y3_GPIO_NUM;
  config.pin_d2 = Y4_GPIO_NUM;
  config.pin_d3 = Y5_GPIO_NUM;
  config.pin_d4 = Y6_GPIO_NUM;
  config.pin_d5 = Y7_GPIO_NUM;
  config.pin_d6 = Y8_GPIO_NUM;
  config.pin_d7 = Y9_GPIO_NUM;
  config.pin_xclk = XCLK_GPIO_NUM;
  config.pin_pclk = PCLK_GPIO_NUM;
  config.pin_vsync = VSYNC_GPIO_NUM;
  config.pin_href = HREF_GPIO_NUM;
  config.pin_sccb_sda = SIOD_GPIO_NUM;
  config.pin_sccb_scl = SIOC_GPIO_NUM;
  config.pin_pwdn = PWDN_GPIO_NUM;
  config.pin_reset = RESET_GPIO_NUM;
  config.xclk_freq_hz = 20000000;
  config.pixel_format = PIXFORMAT_JPEG;
  config.frame_size = FRAMESIZE_VGA;  // 640x480（数字が読める範囲で小さく）
  config.jpeg_quality = 30;           // 数値が大きいほど低画質・小さいファイル
  config.fb_count = 1;
  config.fb_location = psramFound() ? CAMERA_FB_IN_PSRAM : CAMERA_FB_IN_DRAM;
  config.grab_mode = CAMERA_GRAB_WHEN_EMPTY;

  esp_err_t err = esp_camera_init(&config);
  if (err != ESP_OK) {
    setError("カメラ初期化に失敗: 0x" + String((int)err, HEX));
    return false;
  }
  sensor_t* s = esp_camera_sensor_get();
  if (s != nullptr) {
    s->set_ae_level(s, -1);
    s->set_contrast(s, 1);
    s->set_sharpness(s, 1);
  }
  return true;
}

bool initSDCard() {
  if (!SD_MMC.begin("/sdcard", true)) {  // 1ビットモード
    Serial.println("[警告] SDカードが認識できません");
    return false;
  }
  if (SD_MMC.cardType() == CARD_NONE) {
    SD_MMC.end();
    Serial.println("[警告] SDカードが入っていません");
    return false;
  }
  pinMode(FLASH_LED_GPIO, OUTPUT);
  digitalWrite(FLASH_LED_GPIO, LOW);
  return true;
}

bool ensureSD() {
  if (sdAvailable && SD_MMC.cardType() != CARD_NONE) return true;
  SD_MMC.end();
  sdAvailable = initSDCard();
  return sdAvailable;
}

bool captureAndSave(uint32_t targetCount) {
  if (!cameraAvailable) {
    setError("カメラが使えないため撮影できません");
    return false;
  }
  if (!ensureSD()) {
    setError("SDカードが使えないため撮影を保存できません");
    return false;
  }
  digitalWrite(FLASH_LED_GPIO, LOW);

  camera_fb_t* fb = esp_camera_fb_get();  // 古いフレームを捨てる
  if (fb) esp_camera_fb_return(fb);
  smartDelay(100);

  fb = esp_camera_fb_get();
  if (!fb) {
    setError("カメラ撮影に失敗しました");
    return false;
  }

  // 同名ファイルがあれば上書きせず _2, _3... を付ける
  char path[32];
  snprintf(path, sizeof(path), "/%0*lu.jpg", digitLength, (unsigned long)targetCount);
  for (int suffix = 2; SD_MMC.exists(path) && suffix < 100; suffix++) {
    snprintf(path, sizeof(path), "/%0*lu_%d.jpg",
             digitLength, (unsigned long)targetCount, suffix);
  }

  bool ok = false;
  File file = SD_MMC.open(path, FILE_WRITE);
  if (file) {
    size_t written = file.write(fb->buf, fb->len);
    file.close();
    if (written == fb->len) {
      ok = true;
      lastPhotoPath = String(path);
      lastError = "";
      prefs.putString("lastPhoto", lastPhotoPath);
      Serial.printf("[撮影保存] %s (%u bytes)\n", path, fb->len);
    } else {
      SD_MMC.remove(path);
      setError("SDカードへの書き込みが途中で失敗しました");
      sdAvailable = false;
    }
  } else {
    setError("SDカードにファイルを作れませんでした");
    sdAvailable = false;
  }
  esp_camera_fb_return(fb);
  return ok;
}

// 9. setup() ＆ loop() メイン制御処理
void setup() {
  Serial.begin(115200);
  delay(500);

  pinMode(FLASH_LED_GPIO, OUTPUT);
  digitalWrite(FLASH_LED_GPIO, LOW);

  prefs.begin("sw-oled-var", false);

  // パスワード初期化の判定:
  //  (1) GPIO13とGNDをショートした状態で起動
  //  (2) 起動後10秒以内に電源を切る操作を3回繰り返す
  //      （10秒以上電源が入ったままなら回数はリセットされる）
  pinMode(PASS_RESET_GPIO, INPUT_PULLUP);
  delay(10);
  bool pinShorted = (digitalRead(PASS_RESET_GPIO) == LOW);
  uint8_t bootStreak = prefs.getUChar("bootStreak", 0) + 1;
  if (pinShorted || bootStreak >= 3) {
    prefs.remove("apPass");
    prefs.putUChar("bootStreak", 0);
    Serial.printf("[Wi-Fi] %s。パスワードを初期値に戻しました\n",
                  pinShorted ? "GPIO13ショート検出" : "電源入れ直し3回検出");
  } else {
    prefs.putUChar("bootStreak", bootStreak);
  }
  apPassword = prefs.getString("apPass", AP_PASS_DEFAULT);
  if (apPassword.length() < 8 || apPassword.length() > 63) {
    apPassword = AP_PASS_DEFAULT;
  }
  digitLength = prefs.getUChar("digits", 4);
  if (digitLength < 4 || digitLength > 8) digitLength = 4;
  maxCount = calcMaxCount(digitLength);

  currentCount = prefs.getULong("count", 0);
  if (currentCount > maxCount) currentCount = 0;
  batchCounter = prefs.getUChar("batch", 0);
  if (batchCounter > BATCH_LIMIT) batchCounter = 0;
  isResting = prefs.getBool("resting", false);
  restRemainingMs = prefs.getULong("restRemain", (uint32_t)REST_DURATION_MS);
  if (restRemainingMs > REST_DURATION_MS) restRemainingMs = REST_DURATION_MS;
  isCompleted = prefs.getBool("completed", false);
  lastPhotoPath = prefs.getString("lastPhoto", "");

  cameraAvailable = initCamera();
  sdAvailable = initSDCard();
  initSwitchBluetooth();

  wifiOk = WiFi.softAP(AP_SSID, apPassword.c_str());
  if (!wifiOk) setError("Wi-Fiアクセスポイントの開始に失敗");

  server.on("/", handleWebRoot);
  server.on("/status", handleWebStatusJson);
  server.on("/set", handleWebSetNumber);
  server.on("/start", handleWebStart);
  server.on("/pause", handleWebPause);
  server.on("/wifi-pass", HTTP_POST, handleWebWifiPass);
  server.on("/latest.jpg", handleWebLatestPhoto);
  server.on("/download/photo", handleWebDownloadPhoto);
  server.on("/download/log", handleWebDownloadLog);
  server.begin();

  bootTime = millis();
  if (isCompleted) {
    isWaitingStart = false;
    isRunning = false;
  } else if (isResting || batchCounter >= BATCH_LIMIT) {
    // 休憩中に電源が切れていた場合は、残り時間から休憩を再開する
    isResting = true;
    batchCounter = BATCH_LIMIT;
    if (restRemainingMs == 0) restRemainingMs = REST_DURATION_MS;
    restStartTime = millis() - (REST_DURATION_MS - restRemainingMs);
    lastRestSave = millis();
    lastKeepAlive = millis();
    isWaitingStart = false;
    isRunning = true;
  } else {
    isWaitingStart = true;
    isRunning = false;
  }

  Serial.println("====================================================");
  Serial.println(" ESP32-CAM Switch 自動カウンター 修正版v2 起動");
  Serial.printf(" 保存設定: %d桁モード / 現在値: %0*lu / セット進捗: %d/%d%s%s\n",
                digitLength, digitLength, (unsigned long)currentCount,
                batchCounter, BATCH_LIMIT,
                isResting ? " / 休憩再開" : "",
                isCompleted ? " / 完了済み" : "");
  Serial.printf(" カメラ:%s SD:%s Wi-Fi:%s\n",
                cameraAvailable ? "OK" : "NG",
                sdAvailable ? "OK" : "NG",
                wifiOk ? "OK" : "NG");
  Serial.printf(" スマホWi-Fi: %s / URL: http://192.168.4.1\n", AP_SSID);
  Serial.println("====================================================");
}

void loop() {
  server.handleClient();

  // シリアルコマンド受付（115200bps、改行で確定）
  //   reset-pass : Wi-Fiパスワードを初期値に戻して再起動
  //   help       : コマンド一覧を表示
  while (Serial.available() > 0) {
    char c = (char)Serial.read();
    if (c == '\n' || c == '\r') {
      serialLine.trim();
      if (serialLine == "reset-pass") {
        prefs.remove("apPass");
        prefs.putUChar("bootStreak", 0);
        Serial.println("[Wi-Fi] シリアルコマンドでパスワードを初期値に戻しました。再起動します");
        delay(100);
        ESP.restart();
      } else if (serialLine == "help") {
        Serial.println("コマンド一覧:");
        Serial.println("  reset-pass  Wi-Fiパスワードを初期値(12345678)に戻して再起動");
        Serial.println("  help        この一覧を表示");
      } else if (serialLine.length() > 0) {
        Serial.println("不明なコマンドです。help で一覧を表示します");
      }
      serialLine = "";
    } else if (serialLine.length() < 64) {
      serialLine += c;
    }
  }

  // 起動後10秒間電源が入ったままなら、電源入れ直し回数をリセットする
  if (!bootStreakCleared && millis() - bootTime >= 10000) {
    bootStreakCleared = true;
    prefs.putUChar("bootStreak", 0);
  }

  if (wifiRestartAt != 0 && millis() >= wifiRestartAt) {
    Serial.println("[Wi-Fi] 新パスワード反映のため再起動します");
    delay(100);
    ESP.restart();
  }

  if (btConnected && (millis() - lastBtPoll >= 100)) {
    lastBtPoll = millis();
    sendProConReport();
  }

  if (!busyProcessing && pendingAction != PENDING_NONE) {
    applyPending();
  }

  // 状態A：電源投入後15秒間のスマホ入力待ち
  if (isWaitingStart) {
    if (millis() - bootTime >= START_WAIT_MS) {
      isWaitingStart = false;
      isRunning = true;
      lastTick = millis();
      Serial.printf("[自動開始] 15秒経過。%d桁モード・前回番号（%0*lu）から開始します（Switch接続後に送信）\n",
                    digitLength, digitLength, (unsigned long)currentCount);
    }
    delay(2);
    return;
  }

  if (!isRunning || isCompleted) {
    delay(2);
    return;
  }

  // 状態B：6回完了後の30分05秒休憩モード
  if (isResting) {
    if (btConnected && (millis() - lastKeepAlive >= 15000)) {
      lastKeepAlive = millis();
      portENTER_CRITICAL(&reportMux);
      btnLeft = 0x40;  // Lボタン
      portEXIT_CRITICAL(&reportMux);
      sendProConReport();
      smartDelay(50);
      clearInputs();
      sendProConReport();
    }

    unsigned long elapsed = millis() - restStartTime;
    if (elapsed >= REST_DURATION_MS) {
      isResting = false;
      batchCounter = 0;
      restRemainingMs = REST_DURATION_MS;
      lastTick = millis();
      saveFullState();
      Serial.println("[休憩終了] 次の6回を自動で再開します");
    } else if (millis() - lastRestSave >= REST_SAVE_INTERVAL_MS) {
      // 電源断に備えて休憩の残り時間を定期保存する
      lastRestSave = millis();
      restRemainingMs = REST_DURATION_MS - elapsed;
      prefs.putULong("restRemain", (uint32_t)restRemainingMs);
    }
    delay(2);
    return;
  }

  // Switch未接続の間はカウントを進めない
  if (!btConnected) {
    delay(2);
    return;
  }

  // 状態C：カウント送信・6回完了2秒後のカメラ撮影サイクル
  if (millis() - lastTick < INPUT_INTERVAL_MS) {
    delay(2);
    return;
  }

  busyProcessing = true;
  uint32_t sentNum = currentCount;
  bool sentOk = processCurrentNumber(sentNum);

  if (!sentOk) {
    // 送信途中で切断。番号は進めず、一時停止して人の確認を待つ
    busyProcessing = false;
    btLostMidNumber = true;
    isRunning = false;
    clearInputs();
    saveProgress();
    setError("送信中にBluetoothが切断されました。再開すると同じ番号を再送します");
    return;
  }

  // 送信中に受けたセット操作は、ここで適用して今回の進行を破棄する
  if (pendingAction == PENDING_SET) {
    busyProcessing = false;
    applyPending();
    return;
  }

  if (sentNum >= maxCount) {
    Serial.println("[撮影待機] 最後の入力完了。2秒後に撮影します...");
    smartDelay(PHOTO_DELAY_MS);
    captureAndSave(sentNum);
    batchCounter++;
    isCompleted = true;
    isRunning = false;
    busyProcessing = false;
    saveFullState();
    Serial.printf("[全工程完了] %0*lu まで完了しました！\n",
                  digitLength, (unsigned long)maxCount);
    return;
  }

  batchCounter++;
  currentCount = sentNum + 1;

  if (batchCounter >= BATCH_LIMIT) {
    Serial.printf("[撮影待機] 6回目(%0*lu)の入力完了。2秒後に撮影します...\n",
                  digitLength, (unsigned long)sentNum);
    smartDelay(PHOTO_DELAY_MS);
    captureAndSave(sentNum);

    isResting = true;
    restRemainingMs = REST_DURATION_MS;
    restStartTime = millis();
    lastKeepAlive = millis();
    lastRestSave = millis();
    busyProcessing = false;
    saveFullState();
    Serial.printf("[休憩開始] 30分05秒待機します（次は %0*lu から再開）\n",
                  digitLength, (unsigned long)currentCount);
  } else {
    busyProcessing = false;
    saveProgress();
  }
  lastTick = millis();
}
