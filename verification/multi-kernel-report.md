# Independent 3-Kernel Verification Report — JSP-000613 (Exact Commit `887307161fcc`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`887307161fccde4ea637fcacf87e3031c484a2e2`, identical tree `5a96050f6ef13735f318ffc4fa98be59717a8256` to server-signed PR #1 merge `cbc604a6b25292fe86842600c4ebb099cdef3b41`, born-immutable release `v1.0.0-proof`, Lean `v4.36.0`, `JSP-000613` / Erdős Problem #745).

- **Proof Commit A**: `887307161fccde4ea637fcacf87e3031c484a2e2`
- **Exporter**: `leanexport` (`lean4export` `3.1.0`) built on `leanprover/lean4:v4.36.0`
- **Export format**: `3.1.0` NDJSON (`Solution verification.SemanticBridge -- Erdos745.erdos_745 Erdos745.erdos_745.variants.supercritical Erdos745.erdos_745.variants.noncritical_asymptotic JSP000613.SemanticBridge.erdos_745_bridge JSP000613.SemanticBridge.supercritical_bridge JSP000613.SemanticBridge.noncritical_asymptotic_bridge`, **6/6** target declarations resolved)
- **Export artifact**: `306,006,720` bytes (`5,678,021` lines), deterministic SHA-256 `9d5356d968311276806331ec0a17bfa11db188712e17ca8f5f6aa4af9e4fdf40` (verified identical across repeated exports: `8.65s` / `3,641,852 KB` RSS and `9.24s` / `3,640,620 KB` RSS, plus name-table resolution check; temporary NDJSON deleted after verification)
- **All axioms in export**: `['Classical.choice', 'Quot.sound', 'propext']` (exactly 3 axiom declarations)
- **Kernel 1 (`Lean v4.36.0` + `leanchecker`)**: **PASS** — `lake env lean --trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all **8/8** non-Challenge `.lean` files; per-leaf `leanchecker` exit `0` on all **7/7** non-Challenge leaf modules:
  - `JSP000613.Model`: `2.13s`, `3,069,052 KB` RSS
  - `JSP000613.TreeCount`: `2.51s`, `3,139,824 KB` RSS
  - `JSP000613.CriticalLower`: `2.18s`, `3,131,900 KB` RSS
  - `JSP000613.CriticalUpper`: `2.53s`, `3,095,616 KB` RSS
  - `JSP000613.Noncritical`: `2.35s`, `3,140,764 KB` RSS
  - `verification.SemanticBridge`: `2.00s`, `3,115,512 KB` RSS
  - `Solution`: `1.98s`, `3,115,056 KB` RSS
  - *(Note: invoking `leanchecker` directly on the umbrella module `JSP000613` exited with status `139` / SIGSEGV at `8–12 GiB` RSS in this container where `ulimit -s unlimited` is disallowed; `JSP000613.lean` passes `lake env lean --trust=0 -DwarningAsError=true`, and both downstream modules `Solution` and `verification.SemanticBridge` pass `leanchecker` cleanly.)*
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, **`10.84s`**, peak RSS **`1,149,680 KB`**, **`con-ron: accepted 45027 declarations (--verified)`**.
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** — exit `0`, **`13.26s`**, peak RSS **`324,624 KB`** (`nat_extension: true`, `string_extension: true`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `print_success_message: true`; **`Checked 46998 declarations with no typechecker errors, 1 pretty printer errors: ["Unable to print axioms"]`**).

## Verified Declarations (6/6 Resolved in Export)

1. `Erdos745.erdos_745`
2. `Erdos745.erdos_745.variants.supercritical`
3. `Erdos745.erdos_745.variants.noncritical_asymptotic`
4. `JSP000613.SemanticBridge.erdos_745_bridge`
5. `JSP000613.SemanticBridge.supercritical_bridge`
6. `JSP000613.SemanticBridge.noncritical_asymptotic_bridge`

## Raw External Kernel Outputs

```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 45027 declarations (--verified)
CONRON time=10.84s rss=1149680KB
```

```text
Checked 46998 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
NANODA time=13.26s rss=324624KB
(exit code 0)
```
