# JSP-000613 — Formal Proof of Erdős Problem #745 (Second-Largest Component of a Random Graph)

A complete, clean-room, zero-`sorry` Lean 4 formalization of **Erdős Problem #745** (`JSP-000613`; Komlós–Sulyok–Szemerédi 1980, Aldous 1997, Nachmias–Peres 2010 `arXiv:0706.3422`), proving **all three theorems** of `FormalConjectures/ErdosProblems/745.lean` unconditionally using **pure Mathlib4** (`leanprover/lean4:v4.36.0`, `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries, zero `native_decide`, zero `maxHeartbeats`).

## Main Theorems

In [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), and [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean) (exact verbatim parity with `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/745.lean` across all 9 definitions and 3 theorems):

1. **`Erdos745.erdos_745`** — Critical window ($p = 1/n$): for every $\varepsilon > 0$, there exist $0 < c < C$ and $N \in \mathbb{N}$ such that for all $n \ge N$,
   $$\mathbb{P}_{G(n, 1/n)}\!\left(c\,n^{2/3} \le L_2(G) \le C\,n^{2/3}\right) \ge 1 - \varepsilon.$$
2. **`Erdos745.erdos_745.variants.supercritical`** — Supercritical upper bound: for every fixed $\lambda > 1$ and $A > (\lambda - 1 - \log \lambda)^{-1}$,
   $$\mathbb{P}_{G(n, \lambda/n)}\!\left(L_2(G) \le A \log n\right) \to 1 \quad (n \to \infty).$$
3. **`Erdos745.erdos_745.variants.noncritical_asymptotic`** — Noncritical law of large numbers: for every fixed $\lambda > 0$ with $\lambda \neq 1$,
   $$\frac{L_2(G(n, \lambda/n))}{\log n} \xrightarrow{\mathbb{P}} \frac{1}{\lambda - 1 - \log \lambda} \quad (n \to \infty).$$

*(Note: `Solution.lean` uses a private `import JSP000613`, exposing only the exact `Challenge.lean` public interface; strict `Expr` equality passes 12/12 across all 9 definitions and 3 theorem signatures.)*

## Proof Architecture

| Module | Lines | Role |
|---|---:|---|
| `JSP000613/Model.lean` | 652 | Finite `G(n, p)` probability/expectation (`binomProb`, `binomExp`), Markov & Chebyshev bounds, independent sprinkling (`p = p₁ + p₂ - p₁p₂`), cylinder/union bounds, `secondLargestComponentOrder` helpers. |
| `JSP000613/TreeCount.lean` | 1,964 | Pitman double-counting proof of Cayley's formula (`card_labeled_trees_finset`), exact isolated-tree probabilities, second-moment lower bound (`prob_lt_two_trees_le`), and Stirling bounds on `treeMu`. |
| `JSP000613/CriticalLower.lean` | 290 | Critical lower bound: `c n^(2/3) ≤ L₂` with probability `≥ 1 - ε/2` via isolated trees of size `Θ(n^(2/3))`. |
| `JSP000613/CriticalUpper.lean` | 2,075 | Finite stopped-BFS martingale bounds (Nachmias–Peres 2010 `arXiv:0706.3422`), `bfs_exp_subcritical_upper`, `critical_surv1_le`, `critical_survT_exp_le`, and `critical_upper_combine` (`L₂ ≤ C n^(2/3)` with probability `≥ 1 - ε/2`). |
| `JSP000613/Noncritical.lean` | 1,411 | Rate function `rateI(λ) = λ - 1 - log λ`, spanning-tree no-mid-component bound (`tendsto_no_mid_comp_p`), quotient-graph spanning tree (`comp_ncard_le_of_sup`), `p₂ = n^(-3/2)` sprinkling (`supercritical_upper`), `subcritical_upper`, `noncritical_lower`, `supercritical`, and `noncritical_asymptotic`. |
| `JSP000613.lean` | 53 | Umbrella module assembling `JSP000613.erdos_745` and re-exporting `supercritical` and `noncritical_asymptotic`. |
| `verification/SemanticBridge.lean` | 36 | Re-exports `erdos_745_bridge`, `supercritical_bridge`, and `noncritical_asymptotic_bridge`. |
| `Challenge.lean` / `Solution.lean` | 88 / 89 | Exact Palomar comparator pair (`comparator.json`, `enable_nanoda: true`) targeting all 3 `Erdos745.*` theorems. |

Total: **6,658** lines of Lean 4 across 9 `module` files (largest file `2,075` lines).

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Dependencies**: pure 9-package `mathlib4` pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Immutable Proof Commit A**: `887307161fccde4ea637fcacf87e3031c484a2e2` (tree `5a96050f6ef13735f318ffc4fa98be59717a8256`; PR #1 server-signed merge `cbc604a6b25292fe86842600c4ebb099cdef3b41`, `verified: true`; born-immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000613-lean/releases/tag/v1.0.0-proof), `immutable: true`)
- **Reports**: [`verification/lean-verify-report.md`](verification/lean-verify-report.md) and [`verification/multi-kernel-report.md`](verification/multi-kernel-report.md)

```bash
lake build JSP000613 Challenge Solution verification.SemanticBridge
lake env lean --trust=0 -DwarningAsError=true JSP000613.lean Solution.lean verification/SemanticBridge.lean
```

*(Note: post-Commit-A updates on `main` modify only documentation, verification reports, the CI workflow, `formalization.yaml` metadata, and the Palomar `comparator.json` key update from `challenge_file`/`solution_file` to `challenge_module`/`solution_module` + `permitted_axioms` required by `PalomarSubmission/scripts/verify_submission.py`. Every `.lean` file, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` remains bit-for-bit identical to immutable Proof Commit A `887307161fccde4ea637fcacf87e3031c484a2e2`.)*

### Verification & Review Status

- **Automated checks (completed on Commit A `887307161fccde4ea637fcacf87e3031c484a2e2`):** GitHub Actions CI run [`51301510702`](https://github.com/haoruilee/jsp-000613-lean/actions/runs/51301510702) (`success`), `audit.py` (`standard_axioms_only`, `inputs_stable: true`), `8/8` `lake env lean --trust=0 -DwarningAsError=true`, `12/12` strict `Expr` equality, `6/6` target/bridge `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, `7/7` non-Challenge leaf `leanchecker` *(umbrella `JSP000613` hits container stack-limit SIGSEGV as documented in [`verification/lean-verify-report.md`](verification/lean-verify-report.md))*, `con-ron --verified --jobs=8` (`45,027` declarations, `10.84s`), and `nanoda_bin 0.4.17` (`46,998` declarations with no typechecker errors, `13.26s`).
- **Maintainer review (`@haoruilee`):** reviewed statement parity against `FormalConjectures/ErdosProblems/745.lean`, transitive axiom/hygiene outputs, and build/CI logs.
- **External review:** independent human/external maintainer review is pending.

## Attribution

- **Mathematical proofs**: J. Komlós, M. Sulyok, E. Szemerédi (1980), *Studia Sci. Math. Hungar.* 15, 391–395; D. Aldous (1997), *Ann. Probab.* 25, 812–854; A. Nachmias & Y. Peres (2010), *Israel J. Math.* 176, 29–41 (`arXiv:0706.3422`).
- **Problem origin**: Erdős Problem #745 (`https://www.erdosproblems.com/745`; `JSP-000613`).
- **Statement reference**: `FormalConjectures/ErdosProblems/745.lean` (Apache-2.0, The Formal Conjectures Authors).
- **Lean 4 formalization**: `@haoruilee` (clean-room pure-Mathlib formalization; no code read or copied from any existing Lean formalization).
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`THIRD_PARTY.md`](THIRD_PARTY.md)).
