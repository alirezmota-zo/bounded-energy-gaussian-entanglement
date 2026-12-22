# Bounded energy does not make local spectra sufficient

Ali Reza Motavalli · Independent researcher · 22 December 2026 · Research draft

[Paper](growing.pdf) · [LaTeX](growing.tex) · [Existence theorem](lean/Existence.lean) · [Compilation](verification.txt) · [Kernel replay](kernel-replay.txt) · [Numerical checks](checks.txt)

## The results

**Energy alone.** At every positive site occupation limit E and every cutoff k ≥ 2, there are connected pure Gaussian pairs agreeing on all named marginal spectra up to k sites. Singleton spectra select a common half. Its two entropy gaps are each at least 3N/(20r) nats for any fixed even integer r ≥ max(2, 1000/E). This rules out equivalence by permutations and products of single-site unitaries. The bound holds as k grows along a sequence of very large systems. The example in Section 5 gives k of order √(log log N). The fastest possible growth is unknown.

**Spectral ceiling.** For the largest balanced-cut von Neumann gap per site with every squared mode at most a fixed L > 1, Section 6 gives O(k⁻²), and the folded cube in Section 7 gives Ω(k⁻⁵ᐟ²). This rules out the earlier ring exponent 3 as a universal upper bound. The optimal exponent for Gaussian states remains open. Section 8 proves that two nearby problems have different sharp exponents. Weighted additive sign examples attain order k⁻⁵ᐟ². The relaxed problem using power sums alone attains order k⁻².

The statements concern exact spectra of reduced density operators. Full two-site covariance data can distinguish the examples.

## Lean scope

The archive includes 42 Lean 4 modules. They were compiled against pinned Mathlib with a fresh project build directory, then replayed with LeanChecker. The principal declarations use only propositional extensionality, classical choice and the quotient axiom. The operator interpretation of the matrix formulas uses standard Gaussian theory, explained in the paper.

| Entry point | Checked content |
|---|---|
| [Existence](lean/Existence.lean) | SpectralGap.growing_cutoff proves an unconditional finite-matrix existence theorem for every natural k. The same pair has mean occupation ≤ 1321/4 at each site, equal small-set mode multisets, and both entropy gaps ≥ 3N/20 on the specified half. |
| [GroupGap](lean/GroupGap.lean) | The determinant sectors of O(m,11), fixed-vector counts, parity separation, and moment estimates. |
| [AdaptedBasis](lean/AdaptedBasis.lean) and [Representatives](lean/Representatives.lean) | The real orthonormal basis adapted to the finite-set filtration and the counting argument for retained tensor representatives. |
| [TensorRows](lean/TensorRows.lean), [Restriction](lean/Restriction.lean) and [Sector](lean/Sector.lean) | Tensor product matrix coefficients, simultaneous small-set equality, energy, sector compression and loss estimates. |
| [VonUpper](lean/VonUpper.lean) | GaussianLoops.Tilt.thermal_matched_bound includes vacuum modes. The theorem local_to_global_von specializes the resulting bound to real positive definite precision matrices. |
| [CubeBounds](lean/CubeBounds.lean) | SpectralGap.Cube.folded_witness proves symmetry, local agreement, the all-cut mode bound and the quantitative von Neumann lower bound in the shear model. |
| [Growing](lean/Growing.lean) | Imports all main results and supplies an alternate conditional estimate for a given positive-sector completion. |

The per-site occupation formula, the geometric-product interpretation of mode lists and the operator statements are analytic inputs. The connected extension to every E > 0, the size estimate, the obstruction to permutations and single-site unitaries, the conversion for general phase-space covariances, the sharper optional upper constant and both sharp restricted results of Section 8 are on paper. The Lean theorem giving the fixed-energy example imposes no connectivity requirement. The first 17 supporting modules are carried over from the [earlier preprint](https://doi.org/10.5281/zenodo.25517028).

## Reproduction

From the extracted directory, with elan, Git and access to the pinned dependencies, run

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean ../ProjectReplay.lean
```

The compiler report was made by invoking Lean in dependency order with Lean 4.34.1 and prebuilt Mathlib at revision d13f23b723b8a846827a245b89c10fc7d3f11612. The kernel replay checks project modules against their imports. Imported foundations are trusted. The Lake commands give a portable rebuild route. No third-party dependencies or compiled objects are bundled.

Run `python3 checks.py` from the extracted root with Python 3.9 or newer. The script checks 600 reflection products, small folded-cube reductions, the predicted asymptotic coefficient and finite Fejér weights. It does not construct the enormous finite-group matrices numerically. Run `tectonic growing.tex` for the manuscript. Use `shasum -a 256 -c SHA256SUMS` to check the extracted files.

OpenAI Codex assisted with the mathematics, writing, formalization and numerical checks. The manuscript is unrefereed. Priority has not been established.
