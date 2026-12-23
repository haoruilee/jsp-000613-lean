module

public import JSP000613.TreeCount

@[expose] public section

open Finset Real
open scoped BigOperators

namespace JSP000613

/-- Exact binomial inequality `(n - s₁).choose s₂ ≤ n.choose s₂ * (1 - 1/n)^(s₁ * s₂)`
for `s₁ + s₂ ≤ n` and `n ≥ 1`, via Bernoulli's inequality `(1 - 1/n)^s₁ ≥ 1 - s₁/n`. -/
lemma choose_sub_le_choose_mul_one_sub_inv_pow {n s₁ s₂ : ℕ} (hn : 1 ≤ n) (hs : s₁ + s₂ ≤ n) :
    ((n - s₁).choose s₂ : ℝ) ≤ (n.choose s₂ : ℝ) * (1 - (1 : ℝ) / n) ^ (s₁ * s₂) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (s₂.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s₂)
  rw [← mul_le_mul_iff_left₀ hfac_pos]
  have hdesc1 : ((n - s₁).choose s₂ : ℝ) * (s₂.factorial : ℝ) =
      ∏ j ∈ Finset.range s₂, ((n - s₁ : ℕ) - (j : ℝ)) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (n - s₁) s₂
    have h2 := Nat.descFactorial_eq_prod_range (n - s₁) s₂
    have hnat : (n - s₁).choose s₂ * s₂.factorial = ∏ j ∈ Finset.range s₂, (n - s₁ - j) := by linarith
    rw [← Nat.cast_mul, hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact_mod_cast Nat.cast_sub (by omega : j ≤ n - s₁)
  have hdesc2 : (n.choose s₂ : ℝ) * (s₂.factorial : ℝ) =
      ∏ j ∈ Finset.range s₂, ((n : ℝ) - (j : ℝ)) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose n s₂
    have h2 := Nat.descFactorial_eq_prod_range n s₂
    have hnat : n.choose s₂ * s₂.factorial = ∏ j ∈ Finset.range s₂, (n - j) := by linarith
    rw [← Nat.cast_mul, hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact_mod_cast Nat.cast_sub (by omega : j ≤ n)
  rw [hdesc1, show (n.choose s₂ : ℝ) * (1 - (1 : ℝ) / n) ^ (s₁ * s₂) * (s₂.factorial : ℝ) =
      ((n.choose s₂ : ℝ) * (s₂.factorial : ℝ)) * (1 - (1 : ℝ) / n) ^ (s₁ * s₂) by ring, hdesc2]
  have hpow : (1 - (1 : ℝ) / n) ^ (s₁ * s₂) =
      ∏ _j ∈ Finset.range s₂, (1 - (1 : ℝ) / n) ^ s₁ := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [hpow, ← Finset.prod_mul_distrib]
  have hbern : 1 - (s₁ : ℝ) / n ≤ (1 - (1 : ℝ) / n) ^ s₁ := by
    have hx : -(2 : ℝ) ≤ -((1 : ℝ) / n) := by
      have : (1 : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (le_of_lt hn_pos)
      linarith
    have := one_add_mul_le_pow hx s₁
    have hmul_eq : (1 + -((1 : ℝ) / n)) = 1 - (1 : ℝ) / n := by ring
    have hmul_eq2 : (s₁ : ℝ) * -((1 : ℝ) / n) = -((s₁ : ℝ) / n) := by ring
    rw [hmul_eq, hmul_eq2] at this
    linarith
  have hind : ∀ S : Finset ℕ, S ⊆ Finset.range s₂ →
      ∏ j ∈ S, ((n - s₁ : ℕ) - (j : ℝ)) ≤
      ∏ j ∈ S, (((n : ℝ) - (j : ℝ)) * (1 - (1 : ℝ) / n) ^ s₁) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert j S hj ih =>
      intro hsub
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      have hjs : j ∈ Finset.range s₂ := hsub (Finset.mem_insert_self j S)
      have hSsub : S ⊆ Finset.range s₂ := (Finset.subset_insert j S).trans hsub
      rw [Finset.mem_range] at hjs
      have hnj_pos : (0 : ℝ) < (n : ℝ) - j := by
        have : (j : ℝ) < n := by exact_mod_cast (by omega : j < n)
        linarith
      have hnj_le : (n : ℝ) - j ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hstep : (n - s₁ : ℕ) - (j : ℝ) ≤ ((n : ℝ) - j) * (1 - (1 : ℝ) / n) ^ s₁ := by
        have hsub' : ((n - s₁ : ℕ) : ℝ) = (n : ℝ) - s₁ := by exact_mod_cast Nat.cast_sub (by omega : s₁ ≤ n)
        rw [hsub']
        have : (s₁ : ℝ) / n * ((n : ℝ) - j) ≤ s₁ := by
          calc (s₁ : ℝ) / n * ((n : ℝ) - j) ≤ (s₁ : ℝ) / n * n :=
                mul_le_mul_of_nonneg_left hnj_le (by positivity)
            _ = s₁ := by field_simp
        exact (by linarith : (n : ℝ) - s₁ - j ≤ ((n : ℝ) - j) * (1 - (s₁ : ℝ) / n)).trans
          (mul_le_mul_of_nonneg_left hbern (le_of_lt hnj_pos))
      have hprod_nn : 0 ≤ ∏ i ∈ S, ((n - s₁ : ℕ) - (i : ℝ)) :=
        Finset.prod_nonneg fun i hi => by
          have hi' := Finset.mem_range.mp (hSsub hi)
          have : (i : ℝ) ≤ (n - s₁ : ℕ) := by exact_mod_cast (by omega : i ≤ n - s₁)
          linarith
      have hrhs_nn : 0 ≤ ((n : ℝ) - j) * (1 - (1 : ℝ) / n) ^ s₁ := by
        have : 0 ≤ 1 - (1 : ℝ) / n := by
          have : (1 : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (le_of_lt hn_pos)
          linarith
        positivity
      exact mul_le_mul hstep (ih hSsub) hprod_nn hrhs_nn
  exact hind (Finset.range s₂) Finset.Subset.rfl

/-- Critical lower bound for `Erdos745`: for every `ε > 0`, there exist `c > 0` and `N`
such that for all `n ≥ N`, `P(L₂ ≥ c n^(2/3)) ≥ 1 - ε` in `G(n, 1/n)`. -/
lemma critical_lower :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      1 - ε ≤ criticalProbability n (fun G =>
        c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (secondLargestComponentOrder G : ℝ)) := by
  intro ε hε
  let M : ℝ := max 4 (4 / ε)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  let c : ℝ := min (1 / 4) ((1 / (16 * Real.exp 3 * M)) ^ (2 / 3 : ℝ))
  have hc_pos : 0 < c := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hc_le4 : c ≤ 1 / 4 := min_le_left ..
  have hc_pow : 16 * Real.exp 3 * M * c ^ (3 / 2 : ℝ) ≤ 1 := by
    have h1 : c ≤ (1 / (16 * Real.exp 3 * M)) ^ (2 / 3 : ℝ) := min_le_right ..
    have h2 : c ^ (3 / 2 : ℝ) ≤ ((1 / (16 * Real.exp 3 * M)) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hc_pos) h1 (by norm_num)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (16 * Real.exp 3 * M)),
      show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    calc 16 * Real.exp 3 * M * c ^ (3 / 2 : ℝ)
        ≤ 16 * Real.exp 3 * M * (1 / (16 * Real.exp 3 * M)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 := by field_simp
  -- Pick N large enough that c * n^(2/3) ≥ 1 and 4 * n^(2/3) ≤ n (i.e. n ≥ 64)
  let N : ℕ := max 64 ⌈(1 / c) ^ (3 / 2 : ℝ)⌉₊
  refine ⟨c, hc_pos, N, fun n hn => ?_⟩
  have hn64 : 64 ≤ n := le_trans (le_max_left ..) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcn_ge1 : 1 ≤ c * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hN2 : (1 / c) ^ (3 / 2 : ℝ) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right ..) hn)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hN2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / c),
      show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    rw [one_div, inv_le_iff_one_le_mul₀ hc_pos] at hpow; linarith
  have h4n23 : 4 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
    have hn13 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h64 : (64 : ℝ) ≤ n := by exact_mod_cast hn64
      have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64) h64 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have heq : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
        rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      linarith
    calc 4 * (n : ℝ) ^ (2 / 3 : ℝ)
        ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hn13 (Real.rpow_nonneg (le_of_lt hn_pos) _)
      _ = (n : ℝ) ^ ((1 / 3 : ℝ) + (2 / 3 : ℝ)) := (Real.rpow_add hn_pos ..).symm
      _ = n := by norm_num
  let k : ℕ := ⌈c * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊
  let l : ℕ := 2 * k
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.le_ceil (c * (n : ℝ) ^ (2 / 3 : ℝ)); simp [k, h0] at this; linarith)
  have hk_le : (k : ℝ) ≤ 2 * c * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ c * (n : ℝ) ^ (2 / 3 : ℝ) by positivity)
    linarith
  have hl_le_n23 : (l : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have : (l : ℝ) = 2 * (k : ℝ) := by push_cast [l]; ring
    nlinarith
  have h2l_le_n : 2 * l ≤ n := by
    have : (2 * l : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hln : l ≤ n := by omega
  have hp_val : (criticalEdgeProbability n : ℝ) = 1 / (n : ℝ) := by
    unfold criticalEdgeProbability; rw [dite_eq_right (by omega : n ≠ 0)]
  have hp_half : (criticalEdgeProbability n : ℝ) ≤ 1 / 2 := by
    rw [hp_val]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hp_lt1 : (criticalEdgeProbability n : ℝ) < 1 := lt_of_le_of_lt hp_half (by norm_num)
  have hp_pos : 0 < (criticalEdgeProbability n : ℝ) := by rw [hp_val]; positivity
  -- Lower bound μ = ∑_{s ∈ [k, 2k]} treeMu n s (1/n) ≥ M
  have hμ_ge : M ≤ ∑ s ∈ Finset.Icc k l, treeMu n s (criticalEdgeProbability n : ℝ) := by
    have hterm_ge : ∀ s ∈ Finset.Icc k l,
        (n : ℝ) / (Real.exp 3 * (l : ℝ) ^ (5 / 2 : ℝ)) ≤
          treeMu n s (criticalEdgeProbability n : ℝ) := by
      intro s hs
      have hs1 : 1 ≤ s := hk1.trans (Finset.mem_Icc.mp hs).1
      have hsl : s ≤ l := (Finset.mem_Icc.mp hs).2
      have h2sn : 2 * s ≤ n := by omega
      have hlb := treeMu_ge hs1 h2sn hp_pos hp_half
      rw [hp_val] at hlb
      rw [show (1 : ℝ) / n * n = 1 by field_simp, sub_self, Real.exp_zero,
        mul_one, one_pow, mul_one, one_mul] at hlb
      rw [hp_val]
      refine le_trans ?_ hlb
      have hsr : (s : ℝ) ≤ l := by exact_mod_cast hsl
      have hs_n23 : (s : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := hsr.trans hl_le_n23
      have hs3_le : (s : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        calc (s : ℝ) ^ 3 ≤ ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg s) hs_n23 3
          _ = (n : ℝ) ^ ((2 / 3 : ℝ) * 3) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (le_of_lt hn_pos)]
              norm_cast
          _ = (n : ℝ) ^ 2 := by norm_num
      have hsn_le1 : (s : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast (by omega : s ≤ n)
      have hexp_ge : Real.exp (-2) ≤
          Real.exp (-((s : ℝ) ^ 2 / (2 * n)) + 1 / n * (s : ℝ) ^ 2 / 2 -
            (s : ℝ) ^ 3 / n ^ 2 - (1 / n) ^ 2 * s * n) := by
        refine Real.exp_le_exp.mpr ?_
        have heq1 : -((s : ℝ) ^ 2 / (2 * n)) + 1 / n * (s : ℝ) ^ 2 / 2 = 0 := by field_simp; ring
        have heq2 : (1 / (n : ℝ)) ^ 2 * s * n = (s : ℝ) / n := by field_simp
        linarith
      have hsp_le : (s : ℝ) ^ (5 / 2 : ℝ) ≤ (l : ℝ) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg s) hsr (by norm_num)
      have hdiv_ge : (n : ℝ) / (Real.exp 1 * (l : ℝ) ^ (5 / 2 : ℝ)) ≤
          (n : ℝ) / (Real.exp 1 * (s : ℝ) ^ (5 / 2 : ℝ)) := by
        refine div_le_div_of_nonneg_left (le_of_lt hn_pos) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hsp_le (le_of_lt (Real.exp_pos 1))
      calc (n : ℝ) / (Real.exp 3 * (l : ℝ) ^ (5 / 2 : ℝ))
          = (n : ℝ) / (Real.exp 1 * (l : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-2) := by
            rw [show Real.exp 3 = Real.exp 1 * Real.exp 2 by rw [← Real.exp_add]; norm_num,
              Real.exp_neg]; field_simp
        _ ≤ (n : ℝ) / (Real.exp 1 * (s : ℝ) ^ (5 / 2 : ℝ)) *
            Real.exp (-((s : ℝ) ^ 2 / (2 * n)) + 1 / n * (s : ℝ) ^ 2 / 2 -
              (s : ℝ) ^ 3 / n ^ 2 - (1 / n) ^ 2 * s * n) :=
            mul_le_mul hdiv_ge hexp_ge (le_of_lt (Real.exp_pos _)) (by positivity)
    have hsum_lb : ((Finset.Icc k l).card : ℝ) * ((n : ℝ) / (Real.exp 3 * (l : ℝ) ^ (5 / 2 : ℝ))) ≤
        ∑ s ∈ Finset.Icc k l, treeMu n s (criticalEdgeProbability n : ℝ) := by
      calc _ = ∑ _s ∈ Finset.Icc k l, ((n : ℝ) / (Real.exp 3 * (l : ℝ) ^ (5 / 2 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm_ge
    refine le_trans ?_ hsum_lb
    have hcard_ge : (k : ℝ) ≤ ((Finset.Icc k l).card : ℝ) := by
      have : k ≤ (Finset.Icc k l).card := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hl_eq : (l : ℝ) = 2 * (k : ℝ) := by push_cast [l]; ring
    have hpow_l : (l : ℝ) ^ (5 / 2 : ℝ) = 2 ^ (5 / 2 : ℝ) * (k : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hl_eq, Real.mul_rpow (by norm_num) (le_of_lt hk_pos),
        show (k : ℝ) ^ (5 / 2 : ℝ) = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) by
          rw [← Real.rpow_add hk_pos]; norm_num, Real.rpow_one]
      ring
    have hk32_le : (k : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) * c ^ (3 / 2 : ℝ) * (n : ℝ) := by
      calc (k : ℝ) ^ (3 / 2 : ℝ)
          ≤ (2 * c * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (le_of_lt hk_pos) hk_le (by norm_num)
        _ = (2 * c) ^ (3 / 2 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hn_pos) _)
        _ = 2 ^ (3 / 2 : ℝ) * c ^ (3 / 2 : ℝ) * (n : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (le_of_lt hc_pos),
              ← Real.rpow_mul (le_of_lt hn_pos),
              show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have h2_4 : (2 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = 16 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hden_le : Real.exp 3 * 2 ^ (5 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) / M := by
      rw [le_div_iff₀ hM_pos]
      calc Real.exp 3 * 2 ^ (5 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) * M
          ≤ Real.exp 3 * 2 ^ (5 / 2 : ℝ) * (2 ^ (3 / 2 : ℝ) * c ^ (3 / 2 : ℝ) * n) * M := by
            gcongr
        _ = (16 * Real.exp 3 * M * c ^ (3 / 2 : ℝ)) * n := by
            rw [show Real.exp 3 * 2 ^ (5 / 2 : ℝ) * (2 ^ (3 / 2 : ℝ) * c ^ (3 / 2 : ℝ) * (n : ℝ)) * M =
              (2 ^ (5 / 2 : ℝ) * 2 ^ (3 / 2 : ℝ)) * (Real.exp 3 * M * c ^ (3 / 2 : ℝ) * (n : ℝ)) by ring, h2_4]
            ring
        _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hc_pow (le_of_lt hn_pos)
        _ = (n : ℝ) := one_mul _
    calc M ≤ (n : ℝ) / (Real.exp 3 * 2 ^ (5 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          exact (le_div_iff₀ hM_pos).mp hden_le |> fun h => by linarith
      _ = (k : ℝ) * ((n : ℝ) / (Real.exp 3 * (l : ℝ) ^ (5 / 2 : ℝ))) := by
          rw [hpow_l]; field_simp
      _ ≤ ((Finset.Icc k l).card : ℝ) * ((n : ℝ) / (Real.exp 3 * (l : ℝ) ^ (5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_ge (by positivity)
  have hM4 : 4 ≤ M := le_max_left ..
  have hμ_gt : 2 < ∑ s ∈ Finset.Icc k l, treeMu n s (criticalEdgeProbability n : ℝ) := by linarith
  have hcheb := prob_lt_two_trees_le hk1 hln (criticalEdgeProbability n) hp_lt1
    (ρ := 1) le_rfl
    (fun s₁ hs₁ s₂ hs₂ => by
      have hs12 : s₁ + s₂ ≤ n := by
        have := (Finset.mem_Icc.mp hs₁).2; have := (Finset.mem_Icc.mp hs₂).2; omega
      simpa [hp_val] using choose_sub_le_choose_mul_one_sub_inv_pow (by omega : 1 ≤ n) hs12)
    hμ_gt
  have hbad_le : binomProb n (criticalEdgeProbability n)
      (fun G => secondLargestComponentOrder G < k) ≤ ε := by
    refine hcheb.trans ?_
    set μ := ∑ s ∈ Finset.Icc k l, treeMu n s (criticalEdgeProbability n : ℝ)
    simp only [one_pow, sub_self, zero_mul, zero_add]
    have hμ4 : 4 ≤ μ := hM4.trans hμ_ge
    have hμe : 4 / ε ≤ μ := (le_max_right ..).trans hμ_ge
    have hgap : (μ / 2) ^ 2 ≤ (μ - 2) ^ 2 := by nlinarith
    have h1 : μ / (μ - 2) ^ 2 ≤ μ / (μ / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hgap
    have h2 : μ / (μ / 2) ^ 2 = 4 / μ := by field_simp; ring
    have h3 : 4 / μ ≤ ε := by
      rw [div_le_iff₀ (by linarith)]
      exact (div_le_iff₀ hε).mp hμe |> fun h => by linarith
    linarith
  have hcompl := binomProb_compl n (criticalEdgeProbability n)
    (fun G => (secondLargestComponentOrder G : ℝ) < c * (n : ℝ) ^ (2 / 3 : ℝ))
  have hsub : binomProb n (criticalEdgeProbability n)
      (fun G => (secondLargestComponentOrder G : ℝ) < c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ ε := by
    refine (binomProb_mono fun G hlt => ?_).trans hbad_le
    by_contra hge
    have hkc : c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have : (k : ℝ) ≤ (secondLargestComponentOrder G : ℝ) := by exact_mod_cast le_of_not_gt hge
    linarith
  have heq_ev : binomProb n (criticalEdgeProbability n)
      (fun G => ¬ (secondLargestComponentOrder G : ℝ) < c * (n : ℝ) ^ (2 / 3 : ℝ)) =
      criticalProbability n (fun G => c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (secondLargestComponentOrder G : ℝ)) := by
    change binomProb n (criticalEdgeProbability n) _ = binomProb n (criticalEdgeProbability n) _
    congr 1; ext G; exact not_lt
  linarith

end JSP000613
