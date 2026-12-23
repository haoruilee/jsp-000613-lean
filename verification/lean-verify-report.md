# Pre-Submission `lean-verify` Report — JSP-000613 (Erdős Problem #745)

## Verdict

**Verification passed.**

At immutable Proof Commit A **`887307161fccde4ea637fcacf87e3031c484a2e2`** (`https://github.com/haoruilee/jsp-000613-lean`, PR #1 server-signed merge `cbc604a6b25292fe86842600c4ebb099cdef3b41`, identical git tree `5a96050f6ef13735f318ffc4fa98be59717a8256`, born-immutable release tag `v1.0.0-proof`), the pure-Mathlib Lean 4 (`v4.36.0`) formalization completely and unconditionally proves **Erdős Problem #745** (`JSP-000613`):

1. **Exact Palomar comparator targets (`Challenge.lean` / `Solution.lean`)**:
   - `Erdos745.erdos_745`
   - `Erdos745.erdos_745.variants.supercritical`
   - `Erdos745.erdos_745.variants.noncritical_asymptotic`
2. **Semantic Bridge re-exports (`verification/SemanticBridge.lean`)**:
   - `JSP000613.SemanticBridge.erdos_745_bridge`
   - `JSP000613.SemanticBridge.supercritical_bridge`
   - `JSP000613.SemanticBridge.noncritical_asymptotic_bridge`

All targets build cleanly (`lake build JSP000613.Noncritical JSP000613 Challenge Solution verification.SemanticBridge`, `6,494` jobs; zero errors, only the 3 intended `Challenge.lean` `sorry` warnings and 1 non-fatal `info: ring_nf` hint at `CriticalUpper.lean:1900`), pass `lake env lean --trust=0 -DwarningAsError=true` across all 8 non-Challenge `.lean` files, pass strict `Expr` equality (`Challenge` vs `Solution`, **12/12** across 9 definitions and 3 theorem signatures), pass `leanchecker` on all **7/7** non-Challenge leaf modules (exit code `0`), pass `skills/lean-verify/scripts/audit.py` (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 6 declarations), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: commits on `main` after `cbc604a6b25292fe86842600c4ebb099cdef3b41` add only documentation, verification reports, the CI workflow, and the Palomar `comparator.json` key update required by `PalomarSubmission/scripts/verify_submission.py`. Every `.lean` file, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and `formalization.yaml` remains bit-for-bit identical to immutable Proof Commit A `887307161fccde4ea637fcacf87e3031c484a2e2`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.** `Challenge.lean` matches live `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/745.lean` verbatim on all 9 definitions and all 3 theorems (only the Apache header, `FormalConjecturesUtil` → 4 explicit Mathlib imports, and `plby` attributes are stripped).
2. **Did the specified commit actually pass verification?** **Yes.**
   - Exact proof tree checked: Commit A `887307161fccde4ea637fcacf87e3031c484a2e2` / server-signed PR #1 merge `cbc604a6b25292fe86842600c4ebb099cdef3b41` (identical tree `5a96050f6ef13735f318ffc4fa98be59717a8256`).
   - `lake env lean --trust=0 -DwarningAsError=true`: exit `0` on all 8 non-Challenge `.lean` files.
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: dc483a88a9f17236486c54cb5e05ac27a312abc063d53de9de52371e387545e1`): `preflight` `ready_for_target_checks: true` (`exit_code: 0`); `run` `mechanical_status: "standard_axioms_only"`, `inputs_stable: true` (`exit_code: 0`) for all 6 declarations.
   - `leanchecker`: exit `0` on all 7/7 non-Challenge leaf modules (`Model` `2.13s`, `TreeCount` `2.51s`, `CriticalLower` `2.18s`, `CriticalUpper` `2.53s`, `Noncritical` `2.35s`, `verification.SemanticBridge` `2.00s`, `Solution` `1.98s`). *(Running `leanchecker` directly on the umbrella module `JSP000613` exited with status `139` / SIGSEGV at `8–12 GiB` RSS in this container where `ulimit -s unlimited` is disallowed; `JSP000613.lean` passes `lake env lean --trust=0 -DwarningAsError=true`, and both downstream modules `Solution` and `verification.SemanticBridge` pass `leanchecker` cleanly.)*
   - Independent 3-kernel replay (`con-ron --verified --jobs=8` and `nanoda_bin 0.4.17`) also passed; see [`multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully prove the target theorems?** **Yes.** Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `maxHeartbeats`, `implemented_by`, `extern`, `unsafe`, or `partial` exist anywhere outside `Challenge.lean`.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## File Hashes at Commit A (`887307161fccde4ea637fcacf87e3031c484a2e2`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `cf338faaef87a0b9f8cc1ca5a0ad2338ad41e50efa8b038f2110818d36eaed99`
- `lake-manifest.json`: `ead677abd53fa0ee8766d0b2a7e12fb67ef7b550a135a2355dffc4f853f0d079`
- `JSP000613.lean`: `d27d993522f719c23b66eacf7677c0127d18e4ef1017dc910fce40766cefca8`
- `JSP000613/Model.lean`: `3beca51d4800deac8891587b82650ae092d50b4c01bd512ebce2fe4c6fae8f71`
- `JSP000613/TreeCount.lean`: `b8d220b906dc69033e17ec5b2fb8c402dc2204ffecc7e5e80e53a410fe45556a`
- `JSP000613/CriticalLower.lean`: `37781265b6d83205f4c6323781b917dfc6aba09d1b0f36f3ddcb0ae3be7dca55`
- `JSP000613/CriticalUpper.lean`: `ee5707e8be5defb5fb142b58e7dff357e55b20dbb6b298bab55530ce38776694`
- `JSP000613/Noncritical.lean`: `10f2b63650775b8c559483483003fbcb7f5212564b47697983413d74dd0a0775`
- `verification/SemanticBridge.lean`: `618d5e2600b10a87ea279775601339d789eab1eff00764d48c8b4be735862a9e`
- `Challenge.lean`: `0c20b3854cf4c7bdeda8a2a0a2e690cd5bc7553373b688244fb01320edeeb4b3`
- `Solution.lean`: `a0787c467eb89c45f7df4d3301b613422cfdbfa95a95fbfb049d0e5d1de202e8`
- `THIRD_PARTY.md`: `55848f65f0afac0bd60f618d5855c24cd0a6cadcd8b9cabf5a4bb1e2b0a4451f`
- `formalization.yaml`: `fea7c711f9aa4d85fdba2bd12c12ee65795abe1624fea4d0e4c0de87cd0ea841`
- `comparator.json` *(at Commit A; updated in post-Commit-A `main` to `challenge_module`/`solution_module` + `permitted_axioms`)*: `b39627dfce07242beb5acc0f412aaf0ef303fe3db6a8963fb7f53f1589d09506`

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `Erdos745.erdos_745` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos745.erdos_745.variants.supercritical` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos745.erdos_745.variants.noncritical_asymptotic` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000613.SemanticBridge.erdos_745_bridge` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000613.SemanticBridge.supercritical_bridge` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000613.SemanticBridge.noncritical_asymptotic_bridge` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
