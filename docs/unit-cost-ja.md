# 単位コスト算術・比較モデルと一般定理

## 入力から出力まで

[`AnyFieldSpec`](../UMP/UnitWidth.lean#L58) と [`UnitCost.Target`](../UMP/UnitModel.lean#L304) のどちらも、体 $F$ と $\varepsilon>0$ を与え、プログラムと定数を選んでから、行数 $r$、ペア数 $n$、入力行列 $A$ を量化する。入力の条件は $r>0$ と $\operatorname{rank} A=r$ である。等号判定は両定理で仮定し、体の有限性は後者だけで仮定する。

[`Complete.core` と `Complete.program`](../UMP/UnitProgram.lean) は、それぞれ次のように定義される。

```lean
def core (R : Rect.Seed F q d) (hq : 2 ≤ q) : Program F :=
  Prefix.resume R hq (more R hq)

def program (L : Letters F m) (R : Rect.Seed F q d) (hq : 2 ≤ q) : Program F :=
  Split.wrap L (core R hq)
```

`R` は長方形積の固定係数テンソル、`L` は体の元を一度ずつ並べた固定ベクトルである。存在証明で選ぶテンソルの指数の余裕は $\delta=\varepsilon/2$ である。体の列挙 `L` を使うのは固定有限体版だけである。これらの選択は入力の前に済む。プログラム自体は乱数を使わない。

### 1. 幅と列ペアの扱い

共通部分に渡すペアを $m$ 個とする。探索の計算量を上から抑えるために $32m\le 2^{(6+2h)r}$ を満たす非負整数 $h$ を選ぶ。この値をプログラムに与える必要はない。

任意の体に対する定理 1.1 では $m=n$ とし、[`fits_widthIndex`](../UMP/UnitWidth.lean) により $h=\lfloor(\log_2 n)/r\rfloor$ を使う。体の元のリストを作らずに次の段階へ進む。

**固定有限体での集約**　定理 1.2 では `Split.wrap` が次の前処理と復元を行う。

体の大きさを $Q$、集約後のペア数を $m$ とする。[`Split.grouping_spec`](../UMP/UnitSplitRows.lean) では各行について、ペアの左右と $Q$ 個の体の元を順に調べる。各テストは一要素の読出し、減算、零判定を使う。直前の分類番号とテスト結果に従い、二つの作業配列に添字を書き込む。最後に同じ番号を得る条件は、左右の順序を保って両列の全成分が一致することと同値になる。

独立解が同じ列ペアの二つのコピーを同時に含むことはない。各クラスの代表を使えば、独立解の大きさを保存して集約前と集約後を行き来できる。`Split.directory` は代表位置と逆位置を作り、`Split.spread` は最後に元の $n$ 個のラベルに対応するマスクを返す。[`Split.overhead`](../UMP/UnitSplitCode.lean) は、集約、入力の複写、出力の復帰、外側の制御の合計を $(128+175Q)(2n)r$ 以下と評価する。

[`UnitAlphabet.reduced_limit`](../UMP/UnitCompress.lean) は

$$
m\le Q^{2r},\qquad 32m\le 2^{(6+2Q)r}
$$

を示す。これで整列の深さと小さいブロックの移動回数を $O_F(r)$ に抑えられる。指数の大きな値は不等式の証明だけに現れる。列全体を巨大な整数に符号化する処理や、$Q^{2r}$ 個の表を初期化する処理はない。

### 2. 長さ 1・3 と早期終了

[`Prefix.prepare`](../UMP/UnitPrefix.lean) が初期の二フェーズを一度ずつ実行し、選択マスク、生存単点マスク、二つの数値配列と位置表を作る。[`Prefix.uniform`](../UMP/UnitPrefixUniform.lean) はこれらの値と費用を保証する。詳細は[長さ 1](length-one-ja.md)と[長さ 3](three-indexed-ja.md)を参照。

現在の選択を $S$、生存単点数を $z$ とすると $r-z=2|S|$ である。$z<2$ なら新たなペアを一つも増やせない。$r-z<4$ なら $|S|\le1$ であり、二フェーズ後の不等式 $2|T|+|S\cap T|\le3|S|$ より任意の独立解 $T$ が $|T|\le|S|$ を満たす。いずれかが成立すると既存マスクを返す。残る場合には同じ四配列を引き渡す。

### 3. 長さ 5 以降

[`Complete.more`](../UMP/UnitContinuation.lean) は [`Boundary.rounds`](../UMP/UnitBoundary.lean) で短距離段数を決め、[`Phased.chain`](../UMP/UnitStepCode.lean) に入る。

- 短距離では `Code.fold` が段番号 2 から `HI.longLayer r` の直前まで一段ずつ処理する。ヒットした段では [`UnitRoot.solveHit`](../UMP/UnitRootHit.lean) が探索履歴、殻、根を処理し、選択と生存単点を更新する。
- 長距離では `Code.untilStop` が一度に一つの増加を処理する。失敗を返す回の費用も含める。ループ上限は $\lfloor r/2\rfloor+1$ である。
- 更新後の辞書は [`UnitRestore.exchange`](../UMP/UnitRestoreExchange.lean) が作る。各段の入口と出口で、実際に受け取った配列を復号し、更新した四配列を書き出す。既に終了した分岐の探索は実行しない。

[`UnitLater.loop_spec`](../UMP/UnitLaterLoop.lean) が増加列の仕様と段の費用をつなぐ。[`UnitLater.optimal`](../UMP/UnitLaterBound.lean) では既存の最短増加列の不足量評価と辞書復元費の評価を合わせる。[`Phased.exe_spec`](../UMP/UnitStepLoops.lean) は、実行する二ループが同じマスクを返し、配列の受渡しと制御を含む費用が `2 * (UnitLater.loop …).2 + 20` 以下になることを示す。解析用の再帰 `UnitLater.loop` をもう一度実行する必要はない。

[`UnitLater.width_bound`](../UMP/UnitLaterBound.lean#L45) は、幅に由来する加算項を交換数の費用と分けて数える。短距離の段数は $\lfloor\sqrt r\rfloor$ 以下、長距離の探索回数は最終の失敗を含めて $\lfloor\sqrt r\rfloor+1$ 以下なので、幅の寄与は二ループの変換前で $7000000hmr\sqrt r$ 以下である。

[`UnitLater.absorb`](../UMP/UnitLaterUniform.lean) で $\delta<\varepsilon$ を使って段間の対数因子を吸収する。[`Complete.core_uniform`](../UMP/UnitProgram.lean) は早期終了と後続の両方を覆う。共通の上界は

$$
K(2m)\bigl(r^{3/2+\varepsilon}+hr\sqrt r\bigr)
$$

である。定理 1.1 では [`widthIndex_factor`](../UMP/UnitWidth.lean#L41) による $hr\le\lfloor\log_2 n\rfloor$ を適用する。定理 1.2 では $h=Q$ を使い、[`distinct_spec`](../UMP/UnitDistinct.lean) が集約前の寸法に戻す。

## 評価規則

`Code.run` は出力と自然数の費用の組を返す。左右の値は同じ評価から得る。

| 操作 | 料金の定め方 |
|---|---|
| 体上の加減乗除、零判定、添字の比較 | 各操作に 1。入力の取得や結果の結合はそれぞれの規則で加算 |
| `plusTo`、`timesTo` | 上限で打ち切る加算・乗算に各 2 |
| `tab`、`edits`、`drive` | 各セルの初期化または初期コピー、個々の読書き、範囲検査、ループ制御 |
| `fold`、`find`、`untilStop` | 訪問した各反復、継続・停止判定、該当する最後のガード |
| `rect`、`firstPhase`、`secondPhase` | 既存の固定手続きの評価値と、その手続きが返す内部費用 |
| `nextPhase` | [`UnitIteration.run`](../UMP/UnitIteration.lean) による一段。復号、一回の探索段、符号化、制御の費用を加える |
| `onPairs` | 指定された $m$ ペアを複写して部分プログラムの入力を切り替える。複写費 $3+m(6+35r)$ と部分プログラムの費用に制御費 4 を加える |

`nextPhase` の定数引数は従来の二フェーズと同形式のテンソルと幅の証明である。`onPairs` の部分プログラムも `Code` である。欠けた添字や範囲外の添字は零列ペアを指定したものとして扱う。[`Reindex.copy_run`](../UMP/UnitReindex.lean) と [`copy_view`](../UMP/UnitCellProgram.lean) は、二重の `tab` とスカラー読出しによる複写の費用と結果を確認する。

配列やリストの接尾辞は参照で渡す。集計用の自然数、上界の式、証明のために構成した履歴は費用を測るための記録である。手続き内では固定長のレコードの操作を定数で上から抑える箇所がある。個々の料金規則はモデルの定義であり、全手続きを小さな命令だけに変換する汎用コンパイラは想定していない。Lean ランタイムのメモリ確保、参照カウント、多倍長整数のビット演算時間についての保証は含まれない。

## 同じ実行を点検する

[`Complete.core_certified`](../UMP/UnitDeterministic.lean#L64) と [`Complete.certified`](../UMP/UnitDeterministic.lean#L98) で次の対応を証明する。

1. `solves` は出力長、独立性、最大性、総費用上界を与える。共通部分には加法的な上界 `additive` もある。
2. `account` は [`Receipt.process` と `Receipt.bill`](../UMP/UnitReceiptProgram.lean) のそれぞれについて、返した出力と費用の合計が対応する `Code.run` の組に等しいことを示す。任意の費目集合とその補集合の小計を足すとその総額になる。
3. `buffers` は、HI の数値表を必要な容量の二配列に載せた [`ProbeCell.core`](../UMP/UnitCellCore.lean#L28) と [`ProbeCell.run`](../UMP/UnitCellProgram.lean) が、初期内容にかかわらず同じ出力を元の費用以内で返すことを示す。各配列の条件は [`Room`](../UMP/UnitSpaceRound.lean) にある。

[HI 探索と後続処理の監査](hi-audit-ja.md)は各費目の検査先を示す。両定理が上から抑える量は `Code.run` の総費用である。
