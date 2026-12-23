module

public import JSP000613.Model
public import JSP000613.TreeCount
public import JSP000613.CriticalUpper
public import JSP000613.CriticalLower
public import JSP000613.Noncritical

@[expose] public section

open Filter
open scoped Topology

namespace JSP000613

/-- Theorem 1 of `Erdos745`: in `G(n, 1/n)`, the second-largest component has order `n^(2/3)`
in probability. -/
theorem erdos_745 :
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 - ε ≤ criticalProbability n (fun G ↦
          c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (secondLargestComponentOrder G : ℝ) ∧
          (secondLargestComponentOrder G : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨c, hc, N₁, hN₁⟩ := critical_lower (ε / 2) hε2
  obtain ⟨C₀, hC₀, N₂, hN₂⟩ := critical_upper (ε / 2) hε2
  let C : ℝ := max C₀ (c + 1)
  have hcC : c < C := lt_of_lt_of_le (by linarith) (le_max_right ..)
  refine ⟨c, C, hc, hcC, max N₁ N₂, fun n hn => ?_⟩
  have hlo := hN₁ n (le_trans (le_max_left ..) hn)
  have hhi0 := hN₂ n (le_trans (le_max_right ..) hn)
  have hhi : 1 - ε / 2 ≤ criticalProbability n (fun G =>
      (secondLargestComponentOrder G : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ)) :=
    hhi0.trans (binomProb_mono fun G h => h.trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (Real.rpow_nonneg (Nat.cast_nonneg n) _)))
  let P1 : SimpleGraph (Fin n) → Prop := fun G =>
    c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (secondLargestComponentOrder G : ℝ)
  let P2 : SimpleGraph (Fin n) → Prop := fun G =>
    (secondLargestComponentOrder G : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ)
  have h1 := binomProb_compl n (criticalEdgeProbability n) P1
  have h2 := binomProb_compl n (criticalEdgeProbability n) P2
  have h12 := binomProb_compl n (criticalEdgeProbability n) (fun G => P1 G ∧ P2 G)
  have hu : binomProb n (criticalEdgeProbability n) (fun G => ¬ (P1 G ∧ P2 G)) ≤
      binomProb n (criticalEdgeProbability n) (fun G => ¬ P1 G) +
      binomProb n (criticalEdgeProbability n) (fun G => ¬ P2 G) :=
    (binomProb_mono fun G h => not_and_or.mp h).trans (binomProb_union_le ..)
  change 1 - ε / 2 ≤ binomProb n (criticalEdgeProbability n) P1 at hlo
  change 1 - ε / 2 ≤ binomProb n (criticalEdgeProbability n) P2 at hhi
  change 1 - ε ≤ binomProb n (criticalEdgeProbability n) (fun G => P1 G ∧ P2 G)
  linarith

end JSP000613
