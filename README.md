# Linear matroid parity over arbitrary fields in Lean

**Kazuki Matoya** · [English paper](paper/paper.pdf) · [Standalone TeX](paper/paper.tex) · [Abstract](paper/abstract.txt) · [Lean theorems](UMP/UnitDeterministic.lean#L118) · [Verification](VERIFICATION.md) · [日本語](README.ja.md) · [日本語の証明解説](docs/two-bounds-ja.md)

This repository accompanies *Improved Deterministic Time Bounds for Linear Matroid Parity over Arbitrary Fields*.

Given a matrix with $r>0$ independent rows and $M=2n$ columns grouped into ordered pairs, find a maximum number of pairs whose columns are jointly independent. Both algorithms return an array of $n$ bits in the original label order. They allow repeated columns and pairs.

## Results

Fix a field $F$ with decidable equality and a real $\varepsilon>0$. The program and the constant implicit in each bound are chosen before $r$, $n$ and the input matrix. The guarantees cover feasibility, optimality and the cost of the **same evaluation**.

| Field | Deterministic time | Paper and proof |
|---|---|---|
| Arbitrary | $O_{F,\varepsilon}(Mr^{3/2+\varepsilon}+M\sqrt r\log_2 n)$ | Theorem 1.1, [`UMP.any_field_core`](UMP/UnitDeterministic.lean#L118) |
| Fixed finite | $O_{F,\varepsilon}(Mr^{3/2+\varepsilon})$ | Theorem 1.2, [`UMP.deterministic_unit_cost`](UMP/UnitDeterministic.lean#L135) |

The first bound improves on $O(Mr^2)$ as $r$ grows whenever $0<\varepsilon<1/2$ and $\log n=o(r^{3/2})$. For instance, for every fixed integer $b\ge 0$ the same program takes at most $K(b+1)Mr^{3/2+\varepsilon}$ on $n\le 2^{br}$, with the same $K$ for all $b$. The [exact-real specialization](UMP/UnitDeterministic.lean#L130) is included.

The [evaluation rules](UMP/UnitModel.lean) count exact field operations and tests, index operations, array accesses and control flow. Some procedures have built-in definitions and charges. The results concern this arithmetic model. They give no bound on rational bit complexity, floating-point error, the time taken by Lean, or total workspace.

## Where the logarithm enters

A search orders labels and merges sets of names. The bound for this work on $m$ pairs is $O(m\log(2m))$. One short phase can account for many gains, yet it performs only one search. The short and long loops together use $O(\sqrt r)$ searches after the initial two sweeps. This explains why the logarithm adds to the main term.

The [common program](UMP/UnitProgram.lean#L19) takes all $m=n$ pairs. Its [uniform bound](UMP/UnitProgram.lean#L38) holds for any integer $h\ge 0$ with $32m\le 2^{(6+2h)r}$.

$$
c_{\mathrm{core}}\le K(2m)\bigl(r^{3/2+\varepsilon}+hr\sqrt r\bigr).
$$

The [width argument](UMP/UnitWidth.lean#L15) uses $h=\lfloor(\log_2 m)/r\rfloor$. This parameter occurs only in the proof. For a fixed finite field of size $s$, a [wrapper](UMP/UnitProgram.lean#L66) groups equal ordered pairs, retains one representative per class and lifts the answer. Then $m\le s^{2r}$ and one can use $h=s$ for every original width. Grouping, copying and lifting are all charged.

For example, over $\mathbb F_2$ consider $((e_0,e_1),(0,0),(e_0,e_1))$. The first program chooses the first pair. The wrapper retains the last copy, so its lifted mask chooses the third pair. Both are optimal. The [Lean regression tests](tests/Regressions.lean) evaluate these two programs and exercise length-three and length-five exchanges over $\mathbb Q$. A [separate enumerator](tests/check_paper.py) checks four small binary instances and width boundaries.

## Run the examples

After building the library, run the [executable examples](examples/Paper.lean) at the repository root. In archive mode replace `lake env` with `.lake/lean/bin/lake --packages=.lake/overrides.json env`.

```sh
lake env lean --run examples/Paper.lean width
lake env lean --run examples/Paper.lean blocking
```

- `width` checks all output bits on rank-two matrices with 65 pairs. Over $\mathbb Q$ the pairs $((j+1)e_0,e_1)$ are all distinct. Over $\mathbb F_2$ the pairs are identical. The uncompressed solver selects label 0 in both cases. The finite-field solver selects label 64 on the second input.
- `blocking` inspects the itemized evaluation for Figure 1. The program moves from 11 to 13 selected pairs in a single short phase and restores the dictionary once. The final long search returns a miss. Allow substantially more time for this optional example.

The [execution record](docs/trace.md) gives the observed charges, including the separate search and restoration costs. An [exact zero test](docs/trace.md#exact-zero-tests) illustrates the difference between zero and $\pm 10^{-400}$ over the rationals. The examples use a small tensor for ordinary multiplication, chosen for reproducibility. The printed charges describe these concrete evaluations. They do not measure elapsed time or use the asymptotic multiplication scheme from the existence theorem.

## Verify the proof

With Bash, Git, Python 3.10+ and [elan](https://lean-lang.org/install/manual/) installed, run this command at the project root.

```sh
bash scripts/verify.sh
```

The [script](scripts/verify.sh) checks the snapshot, fetches the mathlib cache, builds the library, audits all 1,686 project modules, runs regression tests, checks both theorem statements, replays the kernel checks and checks [UnitCostReview.lean](UnitCostReview.lean). The initial build needs network access, disk space and time. See the [verification guide](VERIFICATION.md) for the Linux archive procedure and individual checks. For hashes and the recorded inventory alone, use `bash scripts/verify.sh --check-files`.

To inspect both interfaces in a Lean file after building, use

```lean
import UMP

#print UMP.AnyFieldSpec
#print UMP.UnitCost.Target
#print UMP.UnitCost.Solves
#check UMP.real_core
#print axioms UMP.any_field_core
#print axioms UMP.deterministic_unit_cost
```

## From the paper to the formalization

| Paper | Question | Starting points |
|---|---|---|
| Sections 1–2 | Which independent selections are tight? | [Problem](UMP/Problem.lean), [Growth](UMP/Growth.lean), [HITightFace](UMP/HITightFace.lean) |
| Section 3 | Why does one multiplication scheme suffice? | [RectSeed](UMP/RectSeed.lean), [RootSweepPrice](UMP/RootSweepPrice.lean), [RectCost](UMP/RectCost.lean) |
| Section 3 | What does the finite-field reduction cost? | [UnitSplitCode](UMP/UnitSplitCode.lean), [UnitReindex](UMP/UnitReindex.lean), [UnitSplitLift](UMP/UnitSplitLift.lean) |
| Section 4 | How are lengths one and three handled over arbitrary fields? | [UnitGreedy](UMP/UnitGreedy.lean), [UnitOneRun](UMP/UnitOneRun.lean), [UnitSecondRun](UMP/UnitSecondRun.lean), [UnitPrefixUniform](UMP/UnitPrefixUniform.lean#L11) |
| Sections 5–6 | What survives a search hit? | [UnitLaunch](UMP/UnitLaunch.lean), [UnitUndoRun](UMP/UnitUndoRun.lean), [HIStaticShell](UMP/HIStaticShell.lean) |
| Section 7 | How are shell bases built and accessed? | [UnitServe](UMP/UnitServe.lean), [UnitPanelDirectory](UMP/UnitPanelDirectory.lean), [UnitPanelSchedule](UMP/UnitPanelSchedule.lean) |
| Sections 8–9 | How much does a short hit or basis change cost? | [UnitRootHit](UMP/UnitRootHit.lean), [UnitRestoreExchange](UMP/UnitRestoreExchange.lean), [UnitIteration](UMP/UnitIteration.lean) |
| Section 10 | How are searches counted separately from gains? | [UnitLaterSum](UMP/UnitLaterSum.lean), [width_bound](UMP/UnitLaterBound.lean#L45), [UnitLaterUniform](UMP/UnitLaterUniform.lean), [widthIndex_factor](UMP/UnitWidth.lean#L41) |
| Section 11 | How do the mask, cost and itemized bill agree? | [process_eq](UMP/UnitReceiptProgram.lean#L42), [bill_eq](UMP/UnitReceiptProgram.lean#L64), [checkCore](UnitCostReview.lean#L59), [checkAll](UnitCostReview.lean#L158) |

## Reproducibility and attribution

[Lean 4.34.1](lean-toolchain) and [mathlib](lake-manifest.json) are pinned. Compare the digest in Section 11 with `sha256sum PROOF-SHA256SUMS` and check the contents with `sha256sum -c PROOF-SHA256SUMS`. The [recorded audit](docs/replay-archives.txt) lists the declaration counts, replay result and axiom dependencies.

The rectangular multiplication bound uses the bundled [integer tensor witness](OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean) from [OpenAI's Lean development](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). See its [origin](LICENSES/OAI-ORIGIN) and [Apache 2.0 terms](LICENSES/OAI-Apache-2.0.txt). AI tools assisted with the mathematical arguments, Lean formalization, manuscript drafting and revision, and consistency checks. For citation metadata see [CITATION.cff](CITATION.cff). Please include the revision you checked.
