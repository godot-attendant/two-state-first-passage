# Reproducing the checks

[Proof map](proof-map.md) · [Axiom transcript](axioms.txt) · [Arithmetic transcript](examples.txt) · [Research note](../paper/main.pdf)

## Environment

- Lean 4.36.0, selected by [lean-toolchain](../lean-toolchain).
- Mathlib [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), locked in [lake-manifest.json](../lake-manifest.json).
- Python 3.10 or newer for the standard-library checks. The release checks used Python 3.14.3 on 64-bit Windows.
- Tectonic and plotting packages are needed only to [regenerate the paper or figures](../paper/README.md).

Start in a checkout of the release. Elan will select the Lean toolchain. The first command fetches Mathlib build artifacts.

```sh
lake exe cache get
python scripts/verify.py --replay
```

Omit `--replay` for a faster check. The release build used local caches for the pinned dependencies. Running `lake update` can change a lockfile. The checked-in manifest already specifies the versions used by this release.

## What runs

1. **Build.** `lake build` builds the umbrella module [Passage](../Passage.lean) and its 18 modules. The [project settings](../lakefile.toml) disable implicit variables and treat warnings as errors.
2. **Public theorem audit.** `lake env lean Audit.lean` prints the transitive axiom dependencies of 83 public theorems. The [wrapper](../scripts/verify.py) checks that the source index and audit list agree, compares the output with [the transcript](axioms.txt) and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also scans the proof sources for placeholders, added axioms and native proof shortcuts. The source scan is a consistency check. Lean verifies the declarations.
3. **Optional replay.** [Replay.lean](../scripts/Replay.lean) imports the pinned toolchain's `LeanChecker` and runs `replayFromImports`. The driver checks one module per process and includes the umbrella module. A single invocation of `leanchecker -v Passage` exited abnormally on the Windows build host. The isolated driver avoids that execution path and allows the last attempted module to be identified. Both routes use Lean's own kernel and trust the imported dependencies. This is not validation by a separate proof assistant.
4. **Independent arithmetic.** `python scripts/check_examples.py` reconstructs the coefficients through order four in the physical Laplace variable. It compares its output with the polynomial formulas and the two rational gains. The wrapper checks the printed [reference values](examples.txt).

## Arithmetic design

Let $M(s)=1+\sum_{i=1}^4 m_i s^i$ modulo $s^5$. Writing $a=u+v+w+z$, $D=uv-wz$ and $V=wz$, the physical quadratic gives

$$
D m_n=V\sum_{i=1}^{n-1}m_i m_{n-i}-a m_{n-1}-m_{n-2},\qquad m_{-1}=0.
$$

The script raises this series to the target power before taking its negative logarithm. It checks $k=1,2,7$ for all 288 positive-drift quadruples with rates in $\{1,2,3,4,5\}$. It tests uniform time rescaling and interchange of the two sites. It also inverts the resulting pair of ratios and checks the recovered relative variance. All of those calculations use fractions. The displayed transition approximations use high-precision decimal arithmetic.

A separate calculation accumulates first hits one jump at a time for the rates $(2,2,1,1)$. For $M=m^2$ the smaller-root equation can be solved for the argument as $s=m+2/m-3$. The choices $m=4/5,1,5/4$ test one positive, one zero and one negative Laplace argument. At each even budget, from zero through 64 pairs, the script checks the geometric remainder against the actual stopped weights. This calculation does not group the paths by pair increment.

## Limits

These tests exercise the analytic formulas and numerical examples. They cannot validate the modeling choices, the prior-work search or the use of a given threshold in an experiment. The paper gives the probability interpretation and discusses finite-level effects in §9.
