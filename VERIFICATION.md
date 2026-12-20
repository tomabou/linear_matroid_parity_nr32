# Verifying both linear matroid parity theorems

[Paper](paper/paper.pdf) · [Arbitrary fields](UMP/UnitDeterministic.lean#L118) · [Fixed finite fields](UMP/UnitDeterministic.lean#L135) · [Evaluation rules](UMP/UnitModel.lean) · [Review](UnitCostReview.lean) · [日本語](docs/verification-ja.md)

## Start with a clean checkout

The project pins **Lean 4.34.1** and **mathlib d13f23b723b8a846827a245b89c10fc7d3f11612**. Keep [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json) together. Do not update dependencies when reproducing this version. No uncommitted build outputs or precompiled project files are required.

Use one of the following commands at the repository root. The first build needs a network connection to fetch the toolchain, packages and relevant cached mathlib artifacts. Allow ample time for the 1,686 local modules and the separate kernel replay.

| Command | Effect |
|---|---|
| `bash scripts/verify.sh` | Standard checkout. Requires Bash, Git, Python 3.10+ and [elan](https://lean-lang.org/install/manual/). Downloads the mathlib cache for the imported modules. |
| `bash scripts/verify.sh --no-cache` | Same proof checks, skipping the explicit mathlib cache download. Lake may build missing dependencies from source. |
| `bash scripts/verify.sh --archives` | Linux x86-64, Bash, Python 3.11+, curl, tar, zstd and a working C toolchain. Fetches checksummed archives, installs the pinned local Lean toolchain and runs with Lake package overrides. |
| `bash scripts/verify.sh --check-files` | Checks hashes and the recorded module inventory locally. This mode needs Bash and Python only. It stops before building or checking a proof. |

Keep archive and Git builds in different fresh checkouts. Archive mode uses [checksums for the distributions](scripts/dist.sha256) and creates `.lake/overrides.json`. An existing dependency directory without the expected digest is deliberately left untouched. The [CI configuration](.github/workflows/verify.yml) uses archive mode. Set `LEAN_NUM_THREADS` to limit build parallelism on smaller machines.

## What the full command checks

1. The [snapshot checker](scripts/check_files.py) validates both manifests and reconciles the project modules with the recorded audit. A [small independent enumerator](tests/check_paper.py) checks four binary examples by exhaustive search, as well as the width estimate at powers of $2^r$ and their neighbors.
2. The [build and verification driver](scripts/verify.py) verifies the release input manifest and asks Lake to build [UMP](UMP.lean), including the bundled OAI sources.
3. The [declaration audit](scripts/Audit.lean) inspects every constant of every imported UMP and OAI module, including generated and private declarations. It rejects project axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The driver checks the exact set of audited modules. A separate dependency check follows definitions from selected entry points to guard against regression to reference implementations.
4. The [examples](tests/Examples.lean) and [regressions](tests/Regressions.lean) are evaluated with warnings treated as errors. The examples include two paths over the rationals and a repeated pair over the binary field. Their small multiplication scheme exercises the program without specifying the asymptotic tensor.
5. The [release check](scripts/Release.lean.in) verifies that `UMP.any_field_core`, `UMP.real_core` and `UMP.deterministic_unit_cost` are imported project theorems. It restates the problem and cost inequalities explicitly, including the additive width term, the order of quantifiers, and the reuse of one program and one constant for all width classes.
6. The driver runs `lake env leanchecker -v --fresh UMP` in the relevant package environment to replay kernel checking.
7. [UnitCostReview.lean](UnitCostReview.lean) is checked separately, with warnings treated as errors. [checkCore](UnitCostReview.lean#L59) and [checkAll](UnitCostReview.lean#L158) relate each mask and price to its itemized account and its conditional two-buffer implementation. The finite-field check also includes a lower bound for the copy of the representative matrix.
8. The [width example](examples/Paper.lean) runs the uncompressed solver on 65 distinct pairs over the rationals and both solvers on 65 equal pairs over the binary field. The longer blocking example is available separately.

The independent statements import the same library proof. Lean checks the formal conclusions. The natural-language exposition, the model's interpretation on a particular machine and compilation of the pseudocode require separate scrutiny.

## Identify the version in the paper

Section 11 prints the SHA-256 digest of [PROOF-SHA256SUMS](PROOF-SHA256SUMS).

```text
6fda4985399d9d887ea58df4b109d94c18dee051d7b639e0d4cddc7d64e1889b
```

On systems with GNU coreutils, run

```sh
sha256sum PROOF-SHA256SUMS
sha256sum sources.sha256
sha256sum --quiet -c PROOF-SHA256SUMS
```

[sources.sha256](sources.sha256) covers 1,700 release inputs. Its digest is `ac8d20daf500c4e5f8b40accea0f07c93cc2c833da99663f36507e5f60ef50c9`. The outer manifest includes these inputs plus the inner manifest, the separate review, the example enumerator, the snapshot checker, the verification wrapper and the executable examples. It covers 1,706 files. The paper, documentation, CI configuration and generated files are outside these two manifests. The printed digest is independent of ZIP metadata.

## Recorded check

The local Linux x86-64 run used the pinned archive dependencies, an existing mathlib cache and a new project build directory. The release check and the independent review both passed. The audit covered **1,686 modules, 44,289 declarations and 28,638 theorem declarations**. Of these modules, 1,496 are in `UMP/`, one is `UMP.lean` and 189 are in `OAI/`. This record describes a local execution, separate from GitHub Actions.

The [audit transcript](docs/replay-archives.txt) contains the counts for all modules, the axiom reports, the test output and the kernel replay result. Test files, the review, the audit script itself and external packages are outside the project module count. Both main theorems, the specialization to exact real numbers and the two review theorems report only `propext`, `Classical.choice` and `Quot.sound`.

## Read the statements

- [Admissible and Optimal](UMP/Problem.lean) require positive full row rank and characterize maximum cardinality among independent selections. Labels remain distinct when column values coincide.
- [AnyFieldSpec](UMP/UnitWidth.lean#L58) uses `Field` and `DecidableEq`. [Target](UMP/UnitModel.lean#L304) adds `Fintype`. The only finite alphabet in the two program definitions is the list in the [outer grouping step](UMP/UnitProgram.lean#L66).
- [CoreBound](UMP/UnitProgram.lean#L24) and [rankFactor](UMP/UnitLaterUniform.lean) give the additive upper bound used before specializing the width parameter. In the paper, $m$ denotes the number of pairs passed to the common program and $h$ the depth parameter. In `core_uniform` the corresponding local names are `n` and `m`. The bound applies to the cost returned by `Code.run`. It does not assert a practical crossover rank.
- The numerical buffers in [core_certified](UMP/UnitDeterministic.lean#L64) and [certified](UMP/UnitDeterministic.lean#L98) concern one search table. Neither main theorem has a buffer hypothesis or provides a space bound for the whole program. See the [section map](README.md#from-the-paper-to-the-formalization).

## Build the paper

Run `pdflatex -no-shell-escape -halt-on-error paper.tex` three times in [paper/](paper/). The standalone [source](paper/paper.tex) includes the TikZ figures and all references. It needs no network connection, shell escape, external bibliography processor or separate figure files. The [abstract](paper/abstract.txt) and [PDF](paper/paper.pdf) accompany the source.
