# HI 探索と後続処理の費用監査

[主定理の入口](../UMP/UnitDeterministic.lean)から[プログラムの構成](../UMP/UnitProgram.lean)をたどると、長さ 5 以降の一段は [`UnitIteration.run`](../UMP/UnitIteration.lean) に到達する。以下では、共通のプログラムに渡すペア数を $n$ と書く。論文の $m$ に当たる。行数を $r$、$32n\le 2^{(6+2h)r}$ を満たす解析用の非負整数を $h$ とする。任意の体では $h=\lfloor(\log_2 n)/r\rfloor$、固定有限体で集約を行った場合は $h=|F|$ が使える。[全体の組立て](unit-cost-ja.md)も参照。

## 1. 一回の探索

予約枠の引数は $N=2n+r$ である。実ペアの両端、単点、補助頂点を合わせて
$W=2n+r+2(N+1)$ 個の頂点名を扱う。[`UnitVertex`](../UMP/UnitVertex.lean) で物理添字との対応を定める。正の行数と行フルランクから $r\le2n$ が従う。

[`launch_spec`](../UMP/UnitLaunch.lean) は、正しい辞書、上記のサイズ条件、探索上限 $k\le r$ の下で、結果の対応と費用 $2250000(h+1)nr$ 以下を同時に与える。最終の不成功探索もこの評価に含まれる。探索中の対の検査回数、数値更新を行う行・列の総量、実際に通過した制御の費用を[探索の合計](../UMP/UnitSearchBill.lean)で合わせる。

| 実行時の処理 | どこで検査できるか |
|---|---|
| 所属、親、時刻、順位、経路の記録 | [`Direct.Data`](../UMP/UnitGroupData.lean) と [`Direct.run_eq`](../UMP/UnitGroupRounds.lean)。参照計算との一致には費用も含む |
| 集合の合併 | [`move_bill` と `fuse_good`](../UMP/UnitGroupLink.lean)。小さい側の要素を移す。移されるたびに所属先の大きさが少なくとも倍になる |
| 分岐の探索、印の再利用 | [`UnitPad`](../UMP/UnitPad.lean)、[`UnitPadTick`](../UMP/UnitPadTick.lean)、[`allowance`](../UMP/UnitPadBill.lean)。同じ添字に繰り返し書いても、通った箇所を消せば次の探索に使える |
| 高さ別キュー | [配列の拡張](../UMP/UnitQueueBuffer.lean)と[`launch_queue`](../UMP/UnitQueueLaunch.lean)。拡張時に新配列の全域を用意し、初期費、実際の追加・コピー費、残るポテンシャルの和は探索費の半分以下 |
| 所属表の保存とバケット分け | [`UnitGroupPage`](../UMP/UnitGroupPage.lean) と [`UnitBinDispatch`](../UMP/UnitBinDispatch.lean)。書込みの前に必要な所属を読み、保存されたラベルから直接振り分ける |

## 2. 数値表と履歴

[`ProbeCell.probe_spec`](../UMP/UnitCellIndex.lean) は数値表の一回の読出しを 78 以下で実装する。二つの頂点の物理添字を使って候補位置を取得する。その位置が今回の書込み範囲内にあり、逆向きに読んだキーも一致して初めてその値を採用する。失敗した場合は初期辞書を読む。このため、前回までの内容が残っていてもよい。

[`Room`](../UMP/UnitSpaceRound.lean) の条件は、アドレス側の配列長が $W^2$ 以上、記録側の配列長が
$(2250000(h+1)+600000)nr$ 以上である。記録側には短距離で成功したときの逆向き処理も含む。[`Room.core`](../UMP/UnitSpaceProgram.lean#L19) は共通部分、[`ProbeCell.uniform`](../UMP/UnitCellUniform.lean) は集約前の入力から最後の出力までを扱う。後者の場合は元の寸法を用いても容量が足りる。この条件の対象は HI の数値表だけであり、両主定理の仮定に作業領域の条件はない。

成功した段では [`Undo.run_eq`](../UMP/UnitUndoRun.lean) によって履歴を逆向きにたどる。[`atPrice`](../UMP/UnitDeadline.lean) は、価格の和から調べる時刻を特定し、二つのページの所属を比較する。各問合せで全履歴を調べ直す必要はない。殻の所属リストと順序は [`UnitAtlasOrder`](../UMP/UnitAtlasOrder.lean) の二段のバケット分けで得る。

## 3. 殻と疎な行列

[`UnitSlotCatalog`](../UMP/UnitSlotCatalog.lean) と [`UnitSlotPost`](../UMP/UnitSlotPost.lean) は、時刻と代表頂点の二つから定まる位置に情報を置く。子の処理を終えてから親の結果を格納する。ここから [`stock_spec`](../UMP/UnitPostCost.lean) に接続する。

一つの殻の処理 [`serveM`](../UMP/UnitServe.lean) は、[非零の係数とキーの表](../UMP/UnitValues.lean)を一度作る。処理する長さが 0 なら表の作成も省く。履歴と復元に同じ表を使う。次の補題は、既存の予算のうちどの部分が個々の作業を支払うかを示す。

- [`DirectIndex.directory`](../UMP/UnitIndexQuery.lean) は、キーが重複する場合にも、最初の出現位置と最後の出現を残す列を復元する。キーは固定個数の添字とフラグから構成する。[番地計算](../UMP/UnitIndexPair.lean)は配置先の長さで打ち切る。
- [`Panel.materialize_spec` と `probe_le`](../UMP/UnitPanelDirectory.lean) は、$s$ 件の記述子の数値表を $18+4900s$ 以下で構成し、全ての位置で [`matrix`](../UMP/UnitValues.lean) と同じ値を 686 以下で返す。ここでも[保存するキーを収容できる任意の二配列](../UMP/UnitPanelRoom.lean)を使える。[係数の算出](../UMP/UnitPanelRays.lean)には高々二項の二つのベクトルと [`Rays.product`](../UMP/UnitTinyCode.lean) を使う。
- [`Transfer.test_eq`](../UMP/UnitTransferTest.lean) は四つの読出しの枠と 2 行 2 列の小行列式のスカラー式を合わせる。[二回の候補走査と検査票](../UMP/UnitTransferBatch.lean)では、検査票あたり最大二行を調べ、成功した時点で停止する。[`history_spec`](../UMP/UnitTransferBook.lean) は全段を通じて復元されるページ列と費用記録が一致することを示す。
- [`Columns.schedule`](../UMP/UnitColumnSchedule.lean) は疎な列の構築、[小行列式の検査](../UMP/UnitColumnTest.lean)、[経路の復元](../UMP/UnitIndexForest.lean)と各行の選択を扱う。最初に候補が見つからない場合と、全体を走査しても復元できない場合を含む。
- [`Panel.schedule`](../UMP/UnitPanelSchedule.lean) では数値表の準備、履歴の**全予算**、各行の費用を同時に確保する。逆向きの候補検査の展開費は履歴の予算の 5 分の 1 以下であり、外側の合計に同じ検査を重ねて加えない。残りの配置・準備のため、基礎となる件数 `raw` の 94000 倍を残す。

## 4. 根の更新と辞書の復元

[`UnitRoot.machine`](../UMP/UnitRootMachine.lean) は、殻を処理して得た表から数値状態を組み立てる。各深さに保持する情報と復元の対応は [`layers_eq`](../UMP/UnitVectorLevels.lean) と [`execute_rewrap`](../UMP/UnitVectorRun.lean) で検査できる。失敗時も含めて次に使うラベルを配列に記録する。選ばれた経路の末端をマスクに反映する際の表の大きさと費用は [`flags_bill`](../UMP/UnitTokenBill.lean) にある。

短距離のヒット一回について [`solveHit_spec`](../UMP/UnitRootHit.lean) は、履歴の処理、殻、根、マスク更新の合計を $3100000000000nr$ と根の数値計算に対する項の和で抑える。[`turn_spec`](../UMP/UnitLaterStep.lean) が辞書の交換・復元を加える。長距離は [`UnitIteration.single`](../UMP/UnitIteration.lean) が一回の探索と更新を担当する。最後に [`UnitLater.optimal`](../UMP/UnitLaterBound.lean) と [`Phased.exe_spec`](../UMP/UnitStepLoops.lean) が最適性と両ループの費用をまとめる。

