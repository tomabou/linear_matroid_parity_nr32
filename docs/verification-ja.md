# 二つの主定理を検証する

[英語の検証手順](../VERIFICATION.md) · [定理 1.1](../UMP/UnitDeterministic.lean#L118) · [定理 1.2](../UMP/UnitDeterministic.lean#L135) · [論文](../paper/paper.pdf)

## 版の照合

論文第 11 節の SHA-256 値と `sha256sum PROOF-SHA256SUMS` の出力を比較してください。Lean のソース、二つの主定理の検査、依存先を固定するファイル、検証用スクリプトなど計 1,706 ファイルを特定できます。紙面と検証記録はハッシュを循環させないために対象から外しています。

Bash と Python がある環境で、リポジトリ直下から次のコマンドを実行すると、ハッシュと記録済みの監査一覧を照合します。このモードでは Lean の検査は走りません。

```sh
bash scripts/verify.sh --check-files
```

## ビルドとカーネル検査

Bash、Git、Python 3.10 以降、elan を使う場合は次のコマンドを実行します。初回は外部依存関係の取得にも時間とディスク容量が必要です。

```sh
bash scripts/verify.sh
```

Linux x86-64 でアーカイブ版を使う場合は、別の新しい作業ディレクトリで `bash scripts/verify.sh --archives` を実行します。この方式には Python 3.11 以降、Bash、curl、tar、zstd と C コンパイラが必要です。依存パッケージの版は Lean 4.34.1 と mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` に固定しています。

1. [例題検査](../tests/check_paper.py)で二元体の小例 4 件と幅の境界を確認します。
2. [検証用ドライバ](../scripts/verify.py)がリリース入力を照合してライブラリをビルドします。[宣言監査](../scripts/Audit.lean)では `UMP` と `OAI` の全モジュールを調べます。
3. [使用例](../tests/Examples.lean)と[回帰試験](../tests/Regressions.lean)を実行します。有理数体での交換、二元体で集約前後に選ばれるラベルの違いも検査します。
4. [主定理の検査](../scripts/Release.lean.in)で、入力条件・出力長・独立性・最大性・費用を展開し、同じプログラムと定数で全寸法を扱えることを確認します。実数への特殊化も対象です。
5. `leanchecker -v --fresh UMP` で証明をカーネルに再検査させます。
6. [別ファイルでの検査](../UnitCostReview.lean)を実行し、対応する実行のマスクと総費用、明細、二配列で実装した場合の条件付き保証を確認します。
7. [幅の例](../examples/Paper.lean)で、有理数体上の異なる 65 ペアと二元体上の重複する 65 ペアを処理し、出力の全ビットを照合します。

## 検証記録

Linux x86-64 で、固定した依存パッケージと mathlib のキャッシュを使い、プロジェクト側のビルドディレクトリが空の状態から検証しました。主定理の検査、カーネルでの再検査、別ファイルでの検査はすべて合格しました。監査範囲は **1,686 モジュール、44,289 宣言、うち定理 28,638 件**です。GitHub Actions とは別のローカル検証です。

[検証記録](replay-archives.txt)には各モジュールの宣言数・定理数、検査結果、公理依存を収録しています。二つの主定理、実数への特殊化、`checkCore` と `checkAll` の公理依存はいずれも `propext`、`Classical.choice`、`Quot.sound` のみです。この検査は形式化された定理を対象とします。自然言語の証明や浮動小数点演算の正当性は別途吟味が必要です。
