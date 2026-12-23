module

public import JSP000613

@[expose] public section

open MeasureTheory
open scoped Topology unitInterval

namespace JSP000613.SemanticBridge

/-- Exact semantic identity check for `Erdos745.criticalProbability`. -/
theorem erdos_745_bridge :
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 - ε ≤ JSP000613.criticalProbability n (fun G ↦
          c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (JSP000613.secondLargestComponentOrder G : ℝ) ∧
          (JSP000613.secondLargestComponentOrder G : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ)) :=
  JSP000613.erdos_745

/-- Exact semantic identity check for `Erdos745.erdos_745.variants.supercritical`. -/
theorem supercritical_bridge (lam : ℝ) (hlam : 1 < lam) (A : ℝ)
    (hA : 1 / (lam - 1 - Real.log lam) < A) :
    Filter.Tendsto (fun n : ℕ ↦ JSP000613.probability lam n (fun G ↦
      (JSP000613.secondLargestComponentOrder G : ℝ) ≤ A * Real.log (n : ℝ)))
      Filter.atTop (𝓝 1) :=
  JSP000613.supercritical lam hlam A hA

/-- Exact semantic identity check for `Erdos745.erdos_745.variants.noncritical_asymptotic`. -/
theorem noncritical_asymptotic_bridge (lam : ℝ) (hlam : 0 < lam) (hne : lam ≠ 1) :
    ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n : ℕ ↦ JSP000613.probability lam n (fun G ↦
      |(JSP000613.secondLargestComponentOrder G : ℝ) / Real.log (n : ℝ) -
        1 / (lam - 1 - Real.log lam)| < ε)) Filter.atTop (𝓝 1) :=
  JSP000613.noncritical_asymptotic lam hlam hne

end JSP000613.SemanticBridge
