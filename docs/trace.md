# Reproducing the example runs

[Paper](../paper/paper.pdf) · [Lean driver](../examples/Paper.lean) · [Evaluation rules](../UMP/UnitModel.lean) · [Verification](../VERIFICATION.md)

These examples use the ordinary three-loop multiplication tensor with $q=2$. Each number below is a charge in the formal model for that concrete tensor. Interpreter time can be substantial. No performance inference about the asymptotic tensor is intended.

After the build, run the examples separately. In archive mode replace `lake env` with `.lake/lean/bin/lake --packages=.lake/overrides.json env`.

```sh
lake env lean --run examples/Paper.lean width
lake env lean --run examples/Paper.lean blocking
```

## The same width with and without repeated pairs

Here $r=2$ and $n=65$, so $h=\lfloor(\log_2 n)/r\rfloor=3$ before grouping. The labels are $0,\ldots,64$. In the first input, pair $j$ is $((j+1)e_0,e_1)$ over $\mathbb Q$. In the second, every pair is $(e_0,e_1)$ over $\mathbb F_2$. Each input has rank two and every individual pair is independent. The optimal cardinality is one.

| Input | Program | Pairs passed to core | Selected label | Charge |
|---|---|---:|---:|---:|
| 65 distinct pairs over $\mathbb Q$ | Core | 65 | 0 | 952,362 |
| 65 equal pairs over $\mathbb F_2$ | Core | 65 | 0 | 952,362 |
| Same binary input | With grouping and lifting | 1 | 64 | 101,281 |

[The driver](../examples/Paper.lean#L54) checks all 65 output bits in each case. The first algorithm accepts the first offered pair. In the finite-field program the last index written into the class is its representative. This explains the different output masks on the same binary input.

## Two length-five gains after one search

This is Example 3.3 and Figure 1. The labels of each path are ordered as $12,34,01,23,45$, using local vertex numbers. Seven isolated edges follow the two paths. There are 17 pairs on 26 vertices, and every vertex occurs in the input. The starting greedy matching has size $2+2+7=11$. Either path needs all five labels toggled to become perfect. The [exhaustive check](../tests/check_paper.py) verifies the starting size, the two distances, feasibility in either order and the unique optimum.

The [blocking example](../examples/Paper.lean#L83) uses the itemized execution [`Receipt.process`](../UMP/UnitReceiptProgram.lean#L35). Its [collapse theorem](../UMP/UnitReceiptProgram.lean#L42) identifies both the mask and total charge with `Complete.core`. The output selects labels $2,3,4,7,8,9,10,11,12,13,14,15,16$. One short search leads to one root sweep and one restoration. The other search is the final miss.

| Entries in the itemized execution | Charge |
|---|---:|
| First sweep | 80,281,566 |
| Second sweep | 45,006 |
| Short search | 284,091 |
| Freezing the search state | 2,335,193 |
| Shell computation | 547,000 |
| Root sweep | 79,575,397 |
| Dictionary restoration | 40,279,637 |
| Final search | 641,457 |
| Positions, boundary, decoding, emission and control | 5,030 |
| **Total** | **203,994,377** |

The driver checks the mask and counts the entries of each relevant kind. To print the individual entries as well, use this command from the root after building. The input file on disk stays unchanged.

```sh
sed '/let z := Receipt.collapse bill/a\  IO.println s!"{repr bill.2}"' examples/Paper.lean \
  | lake env lean --stdin --run - blocking
```

## Exact zero tests

Consider the two pairs of columns of

$$
 A_\alpha=\begin{pmatrix}
 1&1&0&0\\
 0&\alpha&1&0
 \end{pmatrix}.
$$

Columns 0 and 2 span the two-dimensional space for every $\alpha$. The second pair contains zero. The first pair is independent precisely when its determinant $\alpha$ is nonzero. Thus the optimum jumps from zero to one as soon as $\alpha$ leaves zero. A fixed positive tolerance can change the answer.

The following command uses exact rational arithmetic and the same small multiplication scheme. It keeps the definitions from the example file up to its command-line entry point and supplies a new entry point on standard input. Run it after building, with the archive substitution above if needed.

```sh
{
  sed '/^def main /,$d' examples/Paper.lean
  cat <<'LEAN'
open PaperExamples UMP UMP.UnitCost

def tiny (a : ℚ) : PairMatrix ℚ 2 2 :=
  Matrix.of fun i p =>
    if p.1 = 0 then
      if i = 0 then 1 else if p.2 then a else 0
    else if !p.2 && i = 1 then 1 else 0

def main : IO Unit := do
  let t := (10 : ℚ)^(-400 : ℤ)
  let p := Complete.core (directSeed ℚ 2) (by decide)
  for a in [0, t, -t, 1] do
    let z := p.run (tiny a) ()
    unless z.1 == #[decide (a ≠ 0), false] do
      throw <| IO.userError "Unexpected mask"
    IO.println s!"{z.1}  {z.2}"
LEAN
} | lake env lean --stdin --run -
```

For $\alpha=0$ the command prints `#[false, false]  16024`. For each of $10^{-400}$, $-10^{-400}$ and $1$ it prints `#[true, false]  30135`. The equal charges for these nonzero values illustrate the unit-cost assumption. Over the reals the [specialization](../UMP/UnitDeterministic.lean#L130) assumes the same exact tests.
