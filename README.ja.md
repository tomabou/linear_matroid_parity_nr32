# 任意の体上の線形マトロイド・パリティの Lean 形式化

**Kazuki Matoya** · [英語論文](paper/paper.pdf) · [単独で組版できる TeX](paper/paper.tex) · [主定理](UMP/UnitDeterministic.lean#L118) · [二つの主定理の証明解説](docs/two-bounds-ja.md) · [検証手順](docs/verification-ja.md) · [English](README.md)

論文 *Improved Deterministic Time Bounds for Linear Matroid Parity over Arbitrary Fields* の証明と、計算量を定めるプログラムを収録しています。

入力は $r>0$ 行、$M=2n$ 列の行フルランク行列です。列を指定された $n$ ペアに分け、両列を合わせて線形独立になるペアを最大個数選びます。出力は元のペア番号に対応する長さ $n$ の真偽値配列です。重複列や同一のペアがあっても構いません。

## 二つの主定理

体 $F$ の四則演算と等号判定を正確に行える単位コストモデルを使います。任意の実数 $\varepsilon>0$ に対して、行数・ペア数・行列の値より先にプログラムと定数を固定します。各定理は同じ実行の出力と総費用を同時に保証します。

| 適用範囲 | 決定的計算量 | Lean の定理 |
|---|---|---|
| 定理 1.1　任意の体 | $O_{F,\varepsilon}(Mr^{3/2+\varepsilon}+M\sqrt r\log_2 n)$ | [`UMP.any_field_core`](UMP/UnitDeterministic.lean#L118) |
| 定理 1.2　固定有限体 | $O_{F,\varepsilon}(Mr^{3/2+\varepsilon})$ | [`UMP.deterministic_unit_cost`](UMP/UnitDeterministic.lean#L135) |

定理 1.1 は有理数体と実数体にも適用できます。[実数への特殊化](UMP/UnitDeterministic.lean#L130)も形式化しました。任意の実数の等号判定には理想化された正確な演算を仮定します。浮動小数点演算での数値安定性や、有理数の分子・分母を扱うビット計算量は対象外です。

$0<\varepsilon<1/2$ かつ $\log n=o(r^{3/2})$ なら、定理 1.1 の上界は $r\to\infty$ で従来の $O(Mr^2)$ より漸近的に小さくなります。特に任意の整数 $b\ge 0$ に対して、$n\le 2^{br}$ のとき同一のプログラム・定数で $K(b+1)Mr^{3/2+\varepsilon}$ が上界です。

### 対数項が生じる箇所

探索ではラベルを整列し、名前の集合を併合します。短い増加路を処理する段では、解のサイズが何回分増えても探索を一度しか行いません。長い増加路の処理と合わせても探索回数は $O(\sqrt r)$ です。幅による費用をこの回数にだけ掛けると、主項と対数項を分離できます。

[共通のプログラム](UMP/UnitProgram.lean#L19)に渡すペアを $m$ 個とします。[一様な評価](UMP/UnitProgram.lean#L38)は、$32m\le 2^{(6+2h)r}$ を満たす任意の非負整数 $h$ について

$$
c_{\mathrm{core}}\le K(2m)\bigl(r^{3/2+\varepsilon}+hr\sqrt r\bigr)
$$

です。$h$ は証明のための変数です。プログラムがこれを計算する必要はありません。

- 任意の体では元の行列をそのまま使い、$m=n$ とします。[$h=\lfloor(\log_2 n)/r\rfloor$ を選ぶ](UMP/UnitWidth.lean#L15)と $hr\le\lfloor\log_2 n\rfloor$ です。
- 大きさ $s$ の固定有限体では、[同じ順序付き列ペアを一つにまとめる処理](UMP/UnitProgram.lean#L66)を加えます。代表数は $m\le s^{2r}$ なので、元の入力がどれだけ幅広くても $h=s$ を使えます。集約・複写と元のペア番号への復元も計算量に含みます。

例えば二元体上の $((e_0,e_1),(0,0),(e_0,e_1))$ では、集約しない場合は先頭のペア、集約した場合は最後のペアを選びます。いずれも最適解です。[Lean の回帰試験](tests/Regressions.lean)にはこの例と、有理数体での長さ 3、5 の交換を含めています。

## 検証

Bash、Git、Python 3.10 以降、[elan](https://lean-lang.org/install/manual/) がある環境で、プロジェクト直下から実行します。

```sh
bash scripts/verify.sh
```

初回は依存関係の取得とビルドに時間がかかります。`bash scripts/verify.sh --check-files` ではハッシュと記録済みの監査一覧だけを照合できます。[日本語の検証手順](docs/verification-ja.md)、[英語の詳しい手順](VERIFICATION.md)、[検証記録](docs/replay-archives.txt)を参照してください。

## 具体例の再実行

ビルド後、[実行用ファイル](examples/Paper.lean)を次のように使えます。アーカイブ版の場合は `lake env` を `.lake/lean/bin/lake --packages=.lake/overrides.json env` に置き換えます。

```sh
lake env lean --run examples/Paper.lean width
lake env lean --run examples/Paper.lean blocking
```

- `width` はランク 2、65 ペアの例です。有理数体上の $((j+1)e_0,e_1)$ はすべて異なり、二元体上の入力は同一のペアを 65 個並べたものです。前処理なしの出力はどちらもラベル 0 を選び、二元体で集約を使うとラベル 64 を選びます。
- `blocking` は論文の図 1 に対する明細を調べます。11 ペアから 13 ペアへの短い段で辞書復元が 1 回、最後に失敗する探索を含めて探索が計 2 回です。この追加例は Lean 上の評価に時間がかかるので通常の検証から外しています。

[実行例の明細](docs/trace.md)には、各処理の費用と、[有理数で $0$ と $\pm10^{-400}$ を区別する例](docs/trace.md#exact-zero-tests)を収録しています。計算には通常の行列積を表す小さな係数表を使います。表示される費用はこの表に対する評価値であり、実行時間や漸近的な計算量を達成する係数表の性能を表すものではありません。

## 論文と Lean の対応

| 論文の箇所 | 証明・解説 |
|---|---|
| 第 1～2 節　独立性、最大性、タイトな終点 | [Problem](UMP/Problem.lean)、[Growth](UMP/Growth.lean)、[HITightFace](UMP/HITightFace.lean) |
| 第 3 節　モデル、長方形行列積、有限体での集約 | [単位コストの解説](docs/unit-cost-ja.md)、[RectSeed](UMP/RectSeed.lean)、[UnitSplitCode](UMP/UnitSplitCode.lean) |
| 第 4 節　長さ 1 と 3 | [体の有限性を使わない貪欲法](UMP/UnitGreedy.lean)、[長さ 1 の実装](docs/length-one-ja.md)、[長さ 3 の更新](docs/three-indexed-ja.md) |
| 第 5～7 節　探索、殻、露出ベクトル | [UnitLaunch](UMP/UnitLaunch.lean)、[HIStaticShell](UMP/HIStaticShell.lean)、[UnitServe](UMP/UnitServe.lean) |
| 第 8～9 節　根の更新と辞書復元 | [UnitRootHit](UMP/UnitRootHit.lean)、[UnitRestoreExchange](UMP/UnitRestoreExchange.lean)、[探索の費用](docs/hi-audit-ja.md) |
| 第 10 節　対数項の分離と合計 | [width_bound](UMP/UnitLaterBound.lean#L45)、[UnitLaterUniform](UMP/UnitLaterUniform.lean)、[widthIndex_factor](UMP/UnitWidth.lean#L41) |
| 第 11 節　主定理と個別検査 | [UnitDeterministic](UMP/UnitDeterministic.lean)、[checkCore](UnitCostReview.lean#L59)、[checkAll](UnitCostReview.lean#L158) |

同梱の OAI ソースについては[出典](LICENSES/OAI-ORIGIN)と [Apache 2.0 ライセンス](LICENSES/OAI-Apache-2.0.txt)を参照してください。数学的議論、Lean 形式化、論文の起草・改訂、整合性確認には AI を利用しています。引用情報は [CITATION.cff](CITATION.cff) にあります。
