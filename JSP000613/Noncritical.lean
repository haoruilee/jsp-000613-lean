module

public import JSP000613.CriticalUpper
public import JSP000613.TreeCount
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Filter Finset Real
open scoped Topology BigOperators

namespace JSP000613

/-! ### Helper: `I(λ) = λ - 1 - log λ > 0` and monotonicity for `λ > 1` -/

noncomputable def rateI (lam : ℝ) : ℝ := lam - 1 - Real.log lam

lemma rateI_pos {lam : ℝ} (hlam : 0 < lam) (hne : lam ≠ 1) : 0 < rateI lam := by
  unfold rateI
  have hlt := Real.log_lt_sub_one_of_pos hlam hne
  linarith

lemma rateI_mono_of_one_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : rateI x ≤ rateI y := by
  unfold rateI
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
  rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt hx_pos)] at hlog
  have hdiv : y / x - 1 ≤ y - x := by
    rw [show y / x - 1 = (y - x) / x by field_simp]
    exact div_le_self (by linarith) hx
  linarith

lemma mul_exp_one_sub_eq_exp_neg_rateI {lam : ℝ} (hlam : 0 < lam) :
    lam * Real.exp (1 - lam) = Real.exp (-rateI lam) := by
  unfold rateI
  calc lam * Real.exp (1 - lam)
      = Real.exp (Real.log lam) * Real.exp (1 - lam) := by rw [Real.exp_log hlam]
    _ = Real.exp (Real.log lam + (1 - lam)) := (Real.exp_add ..).symm
    _ = Real.exp (-(lam - 1 - Real.log lam)) := by congr 1; ring

/-- Elementary telescoping bound `∑_{s ∈ [k, l]} s^(-5/2) ≤ 2` for all `k ≥ 1`. -/
lemma sum_rpow_neg_five_halves_le_two {k l : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.Icc k l, (1 : ℝ) / (s : ℝ) ^ (5 / 2 : ℝ) ≤ 2 := by
  have htel : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ^ 2 ≤ 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
        rw [show (1 : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) =
            1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) by
          field_simp; push_cast; ring]
        exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
      linarith
  have hsub : ∑ s ∈ Finset.Icc k l, (1 : ℝ) / (s : ℝ) ^ (5 / 2 : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 (max l 1), (1 : ℝ) / (s : ℝ) ^ (5 / 2 : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun _ _ _ => by positivity)
    rw [Finset.mem_Icc] at hs ⊢
    exact ⟨hk.trans hs.1, hs.2.trans (le_max_left ..)⟩
  refine hsub.trans ?_
  set L := max l 1
  have hsplit : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]
    have : 1 ≤ L := le_max_right ..
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) = 1 := by simp
  rw [h1]
  have htail : ∑ s ∈ Finset.Icc 2 L, (1 : ℝ) / (s : ℝ) ^ (5 / 2 : ℝ) ≤
      ∑ j ∈ Finset.range (L - 1), (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ^ 2 := by
    have hbij : ∑ s ∈ Finset.Icc 2 L, (1 : ℝ) / (s : ℝ) ^ (5 / 2 : ℝ) =
        ∑ j ∈ Finset.range (L - 1), (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ^ (5 / 2 : ℝ) := by
      refine Finset.sum_bij (fun s _ => s - 2) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Icc] at hs₁ hs₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs; rw [Finset.mem_Icc] at hs; rw [show s - 2 + 2 = s by omega]
    rw [hbij]
    refine Finset.sum_le_sum fun j _ => ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hge1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 2)
    have := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (2 : ℝ) ≤ 5 / 2)
    simpa [Real.rpow_natCast] using this
  have h2 := htel (L - 1)
  have hpos : 0 ≤ (1 : ℝ) / ((L - 1 + 1 : ℕ) : ℝ) := by positivity
  linarith

/-! ### Spanning-tree union bound for components of size in `[k, l]` -/

/-- Exact probability of a spanning tree `T` on `S` with no edges leaving `S`. -/
lemma binomProb_spanningTree_isolated {n s : ℕ} (p : unitInterval) (S : Finset (Fin n))
    (hs : S.card = s) (hs1 : 1 ≤ s) (T : SimpleGraph S) (hT : T.IsTree) :
    binomProb n p (fun G => (∀ a b : S, T.Adj a b → G.Adj a.1 b.1) ∧
        (∀ a ∈ S, ∀ b, b ∉ S → ¬ G.Adj a b)) =
      (p : ℝ) ^ (s - 1) * (1 - (p : ℝ)) ^ (s * (n - s)) := by
  classical
  let E_T : Finset (Sym2 (Fin n)) :=
    (insidePairs S).filter fun e => ∃ a b : S, e = s(a.1, b.1) ∧ T.Adj a b
  have hET_card : E_T.card = s - 1 := by
    have hTe := hT.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at hTe
    have hc : E_T.card = T.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun e he =>
          let h := (Finset.mem_filter.mp he).2
          s(h.choose, h.choose_spec.choose))
        (fun e he => Set.mem_toFinset.mpr (Finset.mem_filter.mp he).2.choose_spec.choose_spec.2)
        (fun e₁ he₁ e₂ he₂ heq => by
          have h₁ := (Finset.mem_filter.mp he₁).2
          have h₂ := (Finset.mem_filter.mp he₂).2
          rw [h₁.choose_spec.choose_spec.1, h₂.choose_spec.choose_spec.1]
          exact congrArg (Sym2.map Subtype.val) heq)
        (fun e he => by
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : T.Adj a b := Set.mem_toFinset.mp he
            have hm : s(a.1, b.1) ∈ E_T := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨mem_allPairs.mpr (by
                simpa [Sym2.mk_isDiag_iff] using fun h => T.ne_of_adj hadj (Subtype.ext h)),
                fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact Subtype.coe_prop _⟩,
               ⟨a, b, rfl, hadj⟩⟩
            refine ⟨s(a.1, b.1), hm, ?_⟩
            have heq := (Finset.mem_filter.mp hm).2.choose_spec.choose_spec.1
            exact Sym2.map.injective Subtype.val_injective heq.symm)
    omega
  have hdisj : Disjoint E_T (cutPairs S) :=
    Finset.disjoint_left.mpr fun e ha hb => by
      obtain ⟨v, hv1, hv2⟩ := (Finset.mem_filter.mp hb).2.2
      exact hv2 ((Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 v hv1)
  have hev : ∀ G : SimpleGraph (Fin n),
      ((∀ a b : S, T.Adj a b → G.Adj a.1 b.1) ∧ (∀ a ∈ S, ∀ b, b ∉ S → ¬ G.Adj a b)) ↔
      (∀ e ∈ E_T, e ∈ G.edgeSet) ∧ (∀ e ∈ cutPairs S, e ∉ G.edgeSet) := by
    intro G; constructor
    · rintro ⟨hin, hcut⟩
      refine ⟨fun e he => ?_, fun e he hm => ?_⟩
      · obtain ⟨a, b, rfl, hadj⟩ := (Finset.mem_filter.mp he).2
        exact hin a b hadj
      · induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨x, hx, hxS⟩ := (Finset.mem_filter.mp he).2.1
          obtain ⟨y, hy, hyS⟩ := (Finset.mem_filter.mp he).2.2
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
          · exact hyS hxS
          · exact hcut _ hxS _ hyS hm
          · exact hcut _ hxS _ hyS hm.symm
          · exact hyS hxS
    · rintro ⟨hin, hout⟩
      refine ⟨fun a b hadj => hin s(a.1, b.1) (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨mem_allPairs.mpr (by
            simpa [Sym2.mk_isDiag_iff] using fun h => T.ne_of_adj hadj (Subtype.ext h)),
            fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact Subtype.coe_prop _⟩,
           ⟨a, b, rfl, hadj⟩⟩),
        fun a ha b hb hadj => hout s(a, b) (Finset.mem_filter.mpr
          ⟨mem_allPairs.mpr (by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj hadj),
           ⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩⟩) hadj⟩
  have hc := binomProb_cylinder n p E_T (cutPairs S)
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    (Finset.filter_subset _ _) hdisj
  rw [hET_card, card_cutPairs, hs] at hc
  convert hc using 2; ext G; exact hev G

/-- Union bound: probability that `G(n, p)` has a connected component of size in `[k, l]`. -/
lemma binomProb_exists_comp_between_le {n k l : ℕ} (hk : 1 ≤ k) (p : unitInterval) :
    binomProb n p (fun G => ∃ C : G.ConnectedComponent, k ≤ C.supp.ncard ∧ C.supp.ncard ≤ l) ≤
      ∑ s ∈ Finset.Icc k l,
        (n.choose s : ℝ) * (s : ℝ) ^ (s - 2) * (p : ℝ) ^ (s - 1) *
          (1 - (p : ℝ)) ^ (s * (n - s)) := by
  classical
  have hsub : ∀ G : SimpleGraph (Fin n),
      (∃ C : G.ConnectedComponent, k ≤ C.supp.ncard ∧ C.supp.ncard ≤ l) →
      ∃ s ∈ Finset.Icc k l, ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∃ T ∈ (Finset.univ.filter fun T : SimpleGraph S => T.IsTree),
          (∀ a b : S, T.Adj a b → G.Adj a.1 b.1) ∧ (∀ a ∈ S, ∀ b, b ∉ S → ¬ G.Adj a b) := by
    rintro G ⟨C, hkl, hcu⟩
    let S : Finset (Fin n) := C.supp.toFinset
    have hSc : S.card = C.supp.ncard := (Set.ncard_eq_toFinset_card' C.supp).symm
    have hconn : (G.induce (S : Set (Fin n))).Connected := by
      have : Nonempty S := (Finset.card_pos.mp (by omega : 0 < S.card)).to_subtype
      refine SimpleGraph.Connected.mk fun a b => ?_
      have ha : C = G.connectedComponentMk a.1 :=
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C a.1).mp (Set.mem_toFinset.mp a.2)).symm
      have hb : C = G.connectedComponentMk b.1 :=
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C b.1).mp (Set.mem_toFinset.mp b.2)).symm
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (ha.symm.trans hb)
      have hmem_all : ∀ {x y : Fin n} (q : G.Walk x y), x ∈ S → ∀ z ∈ q.support, z ∈ S := by
        intro x y q; induction q with
        | nil => intro hx z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
        | @cons x₁ x₂ _ hadj _ ih =>
          intro hx z hz
          have hx₂ : x₂ ∈ S := Set.mem_toFinset.mpr
            (by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
                have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C x₁).mp (Set.mem_toFinset.mp hx)
                exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans h1)
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact hx
          · exact ih hx₂ z hzr
      exact ⟨w.induce (S : Set (Fin n)) (fun z hz => hmem_all w a.2 z hz)⟩
    obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
    refine ⟨S.card, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTtree⟩,
      fun a b hab => hTle hab,
      fun a ha b hb hadj => hb (Set.mem_toFinset.mpr (by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp (Set.mem_toFinset.mp ha)
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans h1))⟩
  calc binomProb n p (fun G => ∃ C : G.ConnectedComponent, k ≤ C.supp.ncard ∧ C.supp.ncard ≤ l)
      ≤ binomProb n p (fun G => ∃ s ∈ Finset.Icc k l, ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∃ T ∈ (Finset.univ.filter fun T : SimpleGraph S => T.IsTree),
            (∀ a b : S, T.Adj a b → G.Adj a.1 b.1) ∧ (∀ a ∈ S, ∀ b, b ∉ S → ¬ G.Adj a b)) :=
        binomProb_mono hsub
    _ ≤ ∑ s ∈ Finset.Icc k l, binomProb n p (fun G => ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∃ T ∈ (Finset.univ.filter fun T : SimpleGraph S => T.IsTree),
            (∀ a b : S, T.Adj a b → G.Adj a.1 b.1) ∧ (∀ a ∈ S, ∀ b, b ∉ S → ¬ G.Adj a b)) :=
        binomProb_exists_le ..
    _ ≤ ∑ s ∈ Finset.Icc k l, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ T ∈ (Finset.univ.filter fun T : SimpleGraph S => T.IsTree),
            binomProb n p (fun G => (∀ a b : S, T.Adj a b → G.Adj a.1 b.1) ∧
              (∀ a ∈ S, ∀ b, b ∉ S → ¬ G.Adj a b)) := by
        refine Finset.sum_le_sum fun s _ => (binomProb_exists_le ..).trans ?_
        exact Finset.sum_le_sum fun S _ => binomProb_exists_le ..
    _ = _ := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs1 : 1 ≤ s := hk.trans (Finset.mem_Icc.mp hs).1
        have hS_val : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ∑ T ∈ (Finset.univ.filter fun T : SimpleGraph S => T.IsTree),
              binomProb n p (fun G => (∀ a b : S, T.Adj a b → G.Adj a.1 b.1) ∧
                (∀ a ∈ S, ∀ b, b ∉ S → ¬ G.Adj a b)) =
            (s : ℝ) ^ (s - 2) * (p : ℝ) ^ (s - 1) * (1 - (p : ℝ)) ^ (s * (n - s)) := by
          intro S hS
          have hSc := (Finset.mem_powersetCard.mp hS).2
          rw [Finset.sum_congr rfl fun T hT =>
            binomProb_spanningTree_isolated p S hSc hs1 T (Finset.mem_filter.mp hT).2]
          rw [Finset.sum_const, nsmul_eq_mul, card_labeled_trees_finset S hSc hs1]
          push_cast; ring
        rw [Finset.sum_congr rfl hS_val, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        ring

/-- Single-term Stirling upper bound on spanning-tree union bound term. -/
lemma spanningTree_term_le {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (n.choose s : ℝ) * (s : ℝ) ^ (s - 2) * p ^ (s - 1) * (1 - p) ^ (s * (n - s)) ≤
      (n : ℝ) / (p * (n : ℝ) * Real.sqrt (2 * Real.pi) * (s : ℝ) ^ (5 / 2 : ℝ)) *
        Real.exp (-(rateI (p * (n : ℝ)) - p * (s : ℝ)) * (s : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hs.trans hsn)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hch_le : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos s))]
    have := Nat.descFactorial_eq_factorial_mul_choose n s
    have hdesc := Nat.descFactorial_le_pow n s
    exact_mod_cast (by linarith [this, hdesc] : n.choose s * s.factorial ≤ n ^ s)
  have hst := Stirling.le_factorial_stirling s
  have hfac_lb : 0 < Real.sqrt (2 * Real.pi * s) * ((s : ℝ) / Real.exp 1) ^ s := by positivity
  have hch_st := hch_le.trans (div_le_div_of_nonneg_left (by positivity) hfac_lb hst)
  have hexp_le : (1 - p) ^ (s * (n - s)) ≤ Real.exp (-(p * (n : ℝ)) * s + p * (s : ℝ) ^ 2) := by
    calc (1 - p) ^ (s * (n - s))
        ≤ (Real.exp (-p)) ^ (s * (n - s)) :=
          pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = Real.exp (-p * ((s * (n - s) : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (-(p * (n : ℝ)) * s + p * (s : ℝ) ^ 2) := by
          congr 1; rw [Nat.cast_mul, Nat.cast_sub hsn]; ring
  have hcomb := mul_le_mul
    (mul_le_mul_of_nonneg_right hch_st (show 0 ≤ (s : ℝ) ^ (s - 2) * p ^ (s - 1) by positivity))
    hexp_le (pow_nonneg (sub_nonneg.mpr hp1) _) (by positivity)
  have hlhs : (n.choose s : ℝ) * (s : ℝ) ^ (s - 2) * p ^ (s - 1) * (1 - p) ^ (s * (n - s)) ≤
      ((n : ℝ) ^ s / (Real.sqrt (2 * Real.pi * s) * ((s : ℝ) / Real.exp 1) ^ s)) *
        (s : ℝ) ^ (s - 2) * p ^ (s - 1) *
        Real.exp (-(p * (n : ℝ)) * s + p * (s : ℝ) ^ 2) := by linarith
  refine hlhs.trans_eq ?_
  have hsq : Real.sqrt (2 * Real.pi * s) = Real.sqrt (2 * Real.pi) * Real.sqrt s :=
    Real.sqrt_mul (by positivity) (s : ℝ)
  have hrpow : (s : ℝ) ^ (5 / 2 : ℝ) = (s : ℝ) ^ 2 * Real.sqrt s := by
    rw [Real.sqrt_eq_rpow, show (s : ℝ) ^ 2 = (s : ℝ) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_add hs_pos]; norm_num
  have hp_pow : p ^ (s - 1) = p ^ s / p := by
    have heq : s = (s - 1) + 1 := by omega
    calc p ^ (s - 1) = p ^ (s - 1) * p / p := by field_simp
      _ = p ^ ((s - 1) + 1) / p := by rw [← pow_succ]
      _ = p ^ s / p := by rw [← heq]
  have hlam_pos : 0 < p * (n : ℝ) := mul_pos hp0 hn_pos
  have hexp_eq : Real.exp (-(rateI (p * (n : ℝ)) - p * (s : ℝ)) * (s : ℝ)) =
      (p * (n : ℝ) * Real.exp (1 - p * (n : ℝ))) ^ s * Real.exp (p * (s : ℝ) ^ 2) := by
    rw [mul_exp_one_sub_eq_exp_neg_rateI hlam_pos, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hexp_s : Real.exp (-(p * (n : ℝ)) * s + p * (s : ℝ) ^ 2) * (Real.exp 1) ^ s =
      (Real.exp (1 - p * (n : ℝ))) ^ s * Real.exp (p * (s : ℝ) ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hsq, hrpow, hp_pow, hexp_eq, mul_pow, mul_pow]
  by_cases hs1 : s = 1
  · subst hs1
    simp only [Nat.cast_one, Nat.reduceSub, pow_zero, one_pow, pow_one, Real.sqrt_one, mul_one]
    have hmul1 : Real.exp (-(p * n) * 1 + p * 1 ^ 2) * Real.exp 1 =
        Real.exp (1 - p * n) * Real.exp (p * 1 ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    field_simp
    calc Real.exp 1 * Real.exp (p * (-n + 1))
        = Real.exp (-(p * n) * 1 + p * 1 ^ 2) * Real.exp 1 := by ring_nf
      _ = Real.exp (1 - p * n) * Real.exp (p * 1 ^ 2) := hmul1
      _ = Real.exp (1 - n * p) * Real.exp p := by congr 2 <;> ring
  · have hsp : (s : ℝ) ^ s = (s : ℝ) ^ (s - 2) * (s : ℝ) ^ 2 := by
      have heq : s = (s - 2) + 2 := by omega
      calc (s : ℝ) ^ s = (s : ℝ) ^ ((s - 2) + 2) := by rw [← heq]
        _ = (s : ℝ) ^ (s - 2) * (s : ℝ) ^ 2 := pow_add ..
    rw [div_pow, hsp]
    have : (s : ℝ) ^ (s - 2) ≠ 0 := by positivity
    have : (Real.exp 1) ^ s ≠ 0 := by positivity
    field_simp
    calc (Real.exp 1) ^ s * Real.exp ((s : ℝ) * p * (-n + s))
        = Real.exp (-(p * n) * s + p * (s : ℝ) ^ 2) * (Real.exp 1) ^ s := by
          rw [mul_comm]; congr 2; ring
      _ = (Real.exp (1 - p * n)) ^ s * Real.exp (p * (s : ℝ) ^ 2) := hexp_s
      _ = (Real.exp (1 - p * n)) ^ s * Real.exp ((s : ℝ) ^ 2 * p) := by congr 2; ring

/-- Generalized no-mid-component lemma for any edge probability sequence `p n` with
`lam_lo / n ≤ p n ≤ lam_hi / n` eventually (`1 < lam_lo ≤ lam_hi` and `A > 1 / I(lam_lo)`). -/
lemma tendsto_no_mid_comp_p {p : ℕ → unitInterval} {lam_lo lam_hi A : ℝ}
    (hlo : 1 < lam_lo) (hhi : lam_lo ≤ lam_hi) (hA : 1 / rateI lam_lo < A)
    (hp_ev : ∀ᶠ n : ℕ in atTop, lam_lo / (n : ℝ) ≤ (p n : ℝ) ∧ (p n : ℝ) ≤ lam_hi / (n : ℝ)) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      Tendsto (fun n : ℕ =>
        binomProb n (p n) (fun G =>
          ∃ C : G.ConnectedComponent,
            A * Real.log n < (C.supp.ncard : ℝ) ∧ (C.supp.ncard : ℝ) ≤ η * n))
        atTop (𝓝 0) := by
  have hI : 0 < rateI lam_lo := rateI_pos (by linarith) (ne_of_gt hlo)
  have hAI : 1 < A * rateI lam_lo := by rwa [div_lt_iff₀ hI] at hA
  have hA_pos : 0 < A := lt_trans (by positivity : 0 < 1 / rateI lam_lo) hA
  let η : ℝ := min (1 / 4) ((A * rateI lam_lo - 1) / (2 * A * lam_hi))
  have hη_pos : 0 < η := lt_min (by norm_num) (by
    have : 0 < lam_hi := by linarith
    positivity)
  have hη_lt : η < 1 / 2 := (min_le_left ..).trans_lt (by norm_num)
  have hgap : 1 < A * (rateI lam_lo - lam_hi * η) := by
    have hη_le : η ≤ (A * rateI lam_lo - 1) / (2 * A * lam_hi) := min_le_right ..
    have hlamhi_pos : 0 < lam_hi := by linarith
    have : A * (lam_hi * η) ≤ (A * rateI lam_lo - 1) / 2 := by
      calc A * (lam_hi * η) ≤ A * (lam_hi * ((A * rateI lam_lo - 1) / (2 * A * lam_hi))) := by
            gcongr
        _ = (A * rateI lam_lo - 1) / 2 := by field_simp
    linarith
  have hrate_pos : 0 < rateI lam_lo - lam_hi * η := by nlinarith
  refine ⟨η, hη_pos, hη_lt, ?_⟩
  let α : ℝ := A * (rateI lam_lo - lam_hi * η) - 1
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hlim : Tendsto (fun n : ℕ => (2 / (lam_lo * Real.sqrt (2 * Real.pi))) * (n : ℝ) ^ (-α))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-α)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hα_pos
    simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (2 / (lam_lo * Real.sqrt (2 * Real.pi)))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hp_ev, Filter.eventually_ge_atTop (max 3 ⌈2 * lam_hi⌉₊)] with n ⟨hpn_lo, hpn_hi⟩ hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp_pos : 0 < (p n : ℝ) := lt_of_lt_of_le (by positivity) hpn_lo
  have hp_le1 : (p n : ℝ) ≤ 1 := (p n).2.2
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let k : ℕ := ⌊A * Real.log n⌋₊ + 1
  let l : ℕ := ⌊η * n⌋₊
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hln : l ≤ n := Nat.floor_le_of_le (by nlinarith)
  rw [Real.norm_of_nonneg (binomProb_nonneg n (p n) _)]
  calc binomProb n (p n) (fun G =>
          ∃ C : G.ConnectedComponent, A * Real.log n < (C.supp.ncard : ℝ) ∧ (C.supp.ncard : ℝ) ≤ η * n)
      ≤ binomProb n (p n) (fun G => ∃ C : G.ConnectedComponent, k ≤ C.supp.ncard ∧ C.supp.ncard ≤ l) :=
        binomProb_mono fun G ⟨C, h1, h2⟩ => ⟨C,
          Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr h1), Nat.le_floor h2⟩
    _ ≤ ∑ s ∈ Finset.Icc k l, (n.choose s : ℝ) * (s : ℝ) ^ (s - 2) *
          (p n : ℝ) ^ (s - 1) * (1 - (p n : ℝ)) ^ (s * (n - s)) :=
        binomProb_exists_comp_between_le hk1 _
    _ ≤ ∑ s ∈ Finset.Icc k l,
          ((n : ℝ) / (lam_lo * Real.sqrt (2 * Real.pi)) *
            Real.exp (-(rateI lam_lo - lam_hi * η) * (A * Real.log n))) *
          ((1 : ℝ) / (s : ℝ) ^ (5 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs1 : 1 ≤ s := hk1.trans (Finset.mem_Icc.mp hs).1
        have hsn : s ≤ n := (Finset.mem_Icc.mp hs).2.trans hln
        have hterm := spanningTree_term_le hs1 hsn hp_pos hp_le1
        have hpn_ge : lam_lo ≤ (p n : ℝ) * n := by rwa [div_le_iff₀ hn_pos] at hpn_lo
        have hI_ge : rateI lam_lo ≤ rateI ((p n : ℝ) * n) := rateI_mono_of_one_le (by linarith) hpn_ge
        have hps_le : (p n : ℝ) * s ≤ lam_hi * η := by
          have hsr : (s : ℝ) ≤ η * n := (by exact_mod_cast (Finset.mem_Icc.mp hs).2 : (s : ℝ) ≤ l).trans
            (Nat.floor_le (by positivity))
          calc (p n : ℝ) * s ≤ (lam_hi / n) * (η * n) :=
                mul_le_mul hpn_hi hsr (Nat.cast_nonneg s) (div_nonneg (by linarith) (le_of_lt hn_pos))
            _ = lam_hi * η := by field_simp
        have hs_ge_A : A * Real.log n ≤ (s : ℝ) :=
          (le_of_lt (Nat.lt_floor_add_one (A * Real.log n))).trans
            (by exact_mod_cast (Finset.mem_Icc.mp hs).1)
        refine hterm.trans ?_
        have hdiv : (n : ℝ) / ((p n : ℝ) * n * Real.sqrt (2 * Real.pi) * (s : ℝ) ^ (5 / 2 : ℝ)) ≤
            ((n : ℝ) / (lam_lo * Real.sqrt (2 * Real.pi))) * ((1 : ℝ) / (s : ℝ) ^ (5 / 2 : ℝ)) := by
          have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
          rw [mul_one_div, div_div]
          refine div_le_div_of_nonneg_left (le_of_lt hn_pos) (by positivity) ?_
          gcongr
        have hexp : Real.exp (-(rateI ((p n : ℝ) * n) - (p n : ℝ) * s) * s) ≤
            Real.exp (-(rateI lam_lo - lam_hi * η) * (A * Real.log n)) := by
          refine Real.exp_le_exp.mpr ?_
          have : rateI lam_lo - lam_hi * η ≤ rateI ((p n : ℝ) * n) - (p n : ℝ) * s := by linarith
          nlinarith
        have := mul_le_mul hdiv hexp (le_of_lt (Real.exp_pos _)) (by positivity)
        linarith
    _ = ((n : ℝ) / (lam_lo * Real.sqrt (2 * Real.pi)) *
          Real.exp (-(rateI lam_lo - lam_hi * η) * (A * Real.log n))) *
          ∑ s ∈ Finset.Icc k l, (1 : ℝ) / (s : ℝ) ^ (5 / 2 : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ ((n : ℝ) / (lam_lo * Real.sqrt (2 * Real.pi)) *
          Real.exp (-(rateI lam_lo - lam_hi * η) * (A * Real.log n))) * 2 :=
        mul_le_mul_of_nonneg_left (sum_rpow_neg_five_halves_le_two hk1) (by positivity)
    _ = (2 / (lam_lo * Real.sqrt (2 * Real.pi))) * (n : ℝ) ^ (-α) := by
        rw [Real.rpow_def_of_pos hn_pos]
        calc (n : ℝ) / (lam_lo * Real.sqrt (2 * Real.pi)) *
              Real.exp (-(rateI lam_lo - lam_hi * η) * (A * Real.log n)) * 2
            = (2 / (lam_lo * Real.sqrt (2 * Real.pi))) *
              ((n : ℝ) * Real.exp (-(rateI lam_lo - lam_hi * η) * (A * Real.log n))) := by ring
          _ = (2 / (lam_lo * Real.sqrt (2 * Real.pi))) *
              (Real.exp (Real.log n) * Real.exp (-(rateI lam_lo - lam_hi * η) * (A * Real.log n))) := by
              rw [Real.exp_log hn_pos]
          _ = (2 / (lam_lo * Real.sqrt (2 * Real.pi))) * Real.exp (Real.log n * (-α)) := by
              rw [← Real.exp_add]; congr 2; dsimp [α]; ring

/-! ### Sprinkling helper lemmas -/

/-- Expected number of edges in `G(n, p)` is `n.choose 2 * p`. -/
lemma binomProb_edges_ge_le {n : ℕ} (p : unitInterval) {t : ℝ} (ht : 0 < t) :
    binomProb n p (fun G => t ≤ (G.edgeSet.ncard : ℝ)) ≤
      (n.choose 2 : ℝ) * (p : ℝ) / t := by
  refine (markov_binom ht (fun _ => Nat.cast_nonneg _)).trans_eq ?_
  congr 1
  unfold binomExp
  dsimp only
  have heq_sum := (graphEquivSubsets n).symm.sum_comp
    (fun G : SimpleGraph (Fin n) => graphWeight n p G * (G.edgeSet.ncard : ℝ))
  rw [← heq_sum]
  have hterm : ∀ s : (allPairs n).powerset,
      graphWeight n p ((graphEquivSubsets n).symm s) * (((graphEquivSubsets n).symm s).edgeSet.ncard : ℝ) =
      (p : ℝ) ^ s.1.card * (1 - (p : ℝ)) ^ (n.choose 2 - s.1.card) * (s.1.card : ℝ) := by
    intro s
    have hsub : s.1 ⊆ allPairs n := Finset.mem_powerset.mp s.2
    have hcard : ((graphEquivSubsets n).symm s).edgeSet.ncard = s.1.card := by
      rw [← card_edgesFinset]; exact congrArg Finset.card (edgesFinset_fromEdgeSet s.1 hsub)
    simp [graphWeight, hcard]
  rw [Finset.sum_congr rfl fun s _ => hterm s]
  have hsum : ∑ s : (allPairs n).powerset,
        (p : ℝ) ^ s.1.card * (1 - (p : ℝ)) ^ (n.choose 2 - s.1.card) * (s.1.card : ℝ) =
      ∑ s ∈ (allPairs n).powerset,
        (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (n.choose 2 - s.card) * (s.card : ℝ) :=
    Finset.sum_coe_sort (allPairs n).powerset
      (fun s => (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (n.choose 2 - s.card) * (s.card : ℝ))
  rw [hsum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range ((allPairs n).card + 1))
    (fun s hs => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hs))))]
  have hca : (allPairs n).card = n.choose 2 := card_allPairs n
  rw [← hca]
  have hbin : ∑ j ∈ Finset.range ((allPairs n).card + 1),
        ∑ s ∈ (allPairs n).powerset.filter (fun s => s.card = j),
          (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ ((allPairs n).card - s.card) * (s.card : ℝ) =
      binomMoment (allPairs n).card (p : ℝ) (fun j => (j : ℝ)) := by
    unfold binomMoment
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
      Finset.sum_const, nsmul_eq_mul, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    ring
  rw [hbin, binomMoment_id]

/-- Probability of no edge between two disjoint sets `S₁, S₂` in `G(n, p)` is `(1 - p)^(|S₁| |S₂|)`. -/
lemma binomProb_no_edge_between {n : ℕ} (p : unitInterval) {S₁ S₂ : Finset (Fin n)}
    (hd : Disjoint S₁ S₂) :
    binomProb n p (fun G => ∀ a ∈ S₁, ∀ b ∈ S₂, ¬ G.Adj a b) =
      (1 - (p : ℝ)) ^ (S₁.card * S₂.card) := by
  classical
  have hc := binomProb_cylinder n p ∅ (betweenPairs S₁ S₂)
    (Finset.empty_subset _) (Finset.filter_subset _ _) (Finset.disjoint_empty_left _)
  rw [Finset.card_empty, pow_zero, one_mul, card_betweenPairs hd] at hc
  convert hc using 2; ext G; constructor
  · intro h; refine ⟨fun _ hx => (Finset.notMem_empty _ hx).elim, fun e he hm => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨x, hx, hx₁⟩ := (Finset.mem_filter.mp he).2.1
      obtain ⟨y, hy, hy₂⟩ := (Finset.mem_filter.mp he).2.2
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact Finset.disjoint_left.mp hd hx₁ hy₂
      · exact h _ hx₁ _ hy₂ hm
      · exact h _ hx₁ _ hy₂ hm.symm
      · exact Finset.disjoint_left.mp hd hx₁ hy₂
  · rintro ⟨_, hout⟩ a ha b hb hadj
    exact hout s(a, b) (Finset.mem_filter.mpr
      ⟨mem_allPairs.mpr (by simpa [Sym2.mk_isDiag_iff] using fun heq =>
        Finset.disjoint_left.mp hd ha (by rwa [heq])),
       ⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩⟩) hadj

/-- Component size bound after adding `G₂` to `G₁`: if every `G₁`-component meeting `C`
has size `≤ K`, then `|C| ≤ (|E(G₂)| + 1) * K`. -/
lemma comp_ncard_le_of_sup {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (C : (G₁ ⊔ G₂).ConnectedComponent)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hsmall : ∀ v, v ∈ C.supp → ((G₁.connectedComponentMk v).supp.ncard : ℝ) ≤ K) :
    (C.supp.ncard : ℝ) ≤ ((G₂.edgeSet.ncard : ℝ) + 1) * K := by
  classical
  let S : Finset (Fin n) := C.supp.toFinset
  let comps : Finset G₁.ConnectedComponent := S.image (fun v => G₁.connectedComponentMk v)
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    exact ⟨v, Set.mem_toFinset.mpr hv⟩
  have hcomps_ne : comps.Nonempty := hS_ne.image _
  -- Quotient graph on `comps`: adjacent iff connected by an edge of `G₂`
  let H : SimpleGraph comps :=
    { Adj := fun D₁ D₂ => D₁ ≠ D₂ ∧ ∃ a b : Fin n,
        G₁.connectedComponentMk a = D₁.1 ∧ G₁.connectedComponentMk b = D₂.1 ∧ G₂.Adj a b
      symm := ⟨fun _ _ ⟨hne, a, b, ha, hb, hab⟩ => ⟨hne.symm, b, a, hb, ha, hab.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  have hmem_S_of_G1 : ∀ {a b : Fin n}, G₁.Reachable a b → a ∈ S → b ∈ S := fun {a b} h ha => by
    have h1 : (G₁ ⊔ G₂).Reachable a b := h.mono le_sup_left
    exact Set.mem_toFinset.mpr (by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact (SimpleGraph.ConnectedComponent.eq.mpr h1.symm).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp (Set.mem_toFinset.mp ha)))
  have hH_conn : H.Connected := by
    have : Nonempty comps := hcomps_ne.to_subtype
    refine SimpleGraph.Connected.mk fun D₁ D₂ => ?_
    obtain ⟨v₁, hv₁S, hv₁D⟩ := Finset.mem_image.mp D₁.2
    obtain ⟨v₂, hv₂S, hv₂D⟩ := Finset.mem_image.mp D₂.2
    have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C v₁).mp (Set.mem_toFinset.mp hv₁S)
    have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C v₂).mp (Set.mem_toFinset.mp hv₂S)
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)
    have hwalk : ∀ {a b : Fin n} (q : (G₁ ⊔ G₂).Walk a b) (ha : a ∈ S),
        H.Reachable ⟨G₁.connectedComponentMk a, Finset.mem_image_of_mem _ ha⟩
          ⟨G₁.connectedComponentMk b, Finset.mem_image_of_mem _ (hmem_S_of_G1 (SimpleGraph.Reachable.refl _)
            (Set.mem_toFinset.mpr (by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
              exact (SimpleGraph.ConnectedComponent.eq.mpr ⟨q.reverse⟩).trans
                ((SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp (Set.mem_toFinset.mp ha)))))⟩ := by
      intro a b q; induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj rest ih =>
        intro hx
        have hy : y ∈ S := Set.mem_toFinset.mpr (by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
            ((SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp (Set.mem_toFinset.mp hx)))
        have hstep : H.Reachable ⟨G₁.connectedComponentMk x, Finset.mem_image_of_mem _ hx⟩
            ⟨G₁.connectedComponentMk y, Finset.mem_image_of_mem _ hy⟩ := by
          rcases hadj with h1' | h2'
          · have heq : G₁.connectedComponentMk x = G₁.connectedComponentMk y :=
              SimpleGraph.ConnectedComponent.eq.mpr h1'.reachable
            have : (⟨G₁.connectedComponentMk x, Finset.mem_image_of_mem _ hx⟩ : comps) =
                ⟨G₁.connectedComponentMk y, Finset.mem_image_of_mem _ hy⟩ := Subtype.ext heq
            rw [this]
          · by_cases heq : G₁.connectedComponentMk x = G₁.connectedComponentMk y
            · have : (⟨G₁.connectedComponentMk x, Finset.mem_image_of_mem _ hx⟩ : comps) =
                  ⟨G₁.connectedComponentMk y, Finset.mem_image_of_mem _ hy⟩ := Subtype.ext heq
              rw [this]
            · exact SimpleGraph.Adj.reachable ⟨fun h => heq (congrArg Subtype.val h), x, y, rfl, rfl, h2'⟩
        exact hstep.trans (ih hy)
    have hreach := hwalk w hv₁S
    convert hreach using 1
    · exact Subtype.ext hv₁D.symm
    · exact Subtype.ext hv₂D.symm
  obtain ⟨T_H, hTle, hTtree⟩ := hH_conn.exists_isTree_le
  have hTe := hTtree.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hTe
  -- Inject T_H.edgeSet into G₂.edgeSet
  have hedge_le : T_H.edgeSet.ncard ≤ G₂.edgeSet.ncard := by
    have hpick : ∀ e : T_H.edgeSet, ∃ g : G₂.edgeSet,
        Sym2.map (fun x : Fin n => G₁.connectedComponentMk x) g.1 = Sym2.map Subtype.val e.1 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ D₁ D₂ =>
        have hadj : H.Adj D₁ D₂ := hTle he
        obtain ⟨_, a, b, ha, hb, hab⟩ := hadj
        exact ⟨⟨s(a, b), hab⟩, by simp [ha, hb]⟩
    let f : T_H.edgeSet → G₂.edgeSet := fun e => (hpick e).choose
    have hf_inj : Function.Injective f := fun e₁ e₂ h => by
      apply Subtype.ext
      have h1 := (hpick e₁).choose_spec
      have h2 := (hpick e₂).choose_spec
      have hval : (hpick e₁).choose = (hpick e₂).choose := h
      rw [hval] at h1
      exact Sym2.map.injective Subtype.val_injective (h1.symm.trans h2)
    have hcard_le := Nat.card_le_card_of_injective f hf_inj
    simpa only [Nat.card_coe_set_eq] using hcard_le
  have hcomps_le : (comps.card : ℝ) ≤ (G₂.edgeSet.ncard : ℝ) + 1 := by
    exact_mod_cast (by omega : comps.card ≤ G₂.edgeSet.ncard + 1)
  have hS_sum : S.card = ∑ D ∈ comps, (S.filter (fun v => G₁.connectedComponentMk v = D)).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := fun v => G₁.connectedComponentMk v)
      (fun v hv => Finset.mem_image_of_mem _ hv)
  calc (C.supp.ncard : ℝ)
      = (S.card : ℝ) := by rw [Set.ncard_eq_toFinset_card']
    _ = ∑ D ∈ comps, ((S.filter (fun v => G₁.connectedComponentMk v = D)).card : ℝ) := by
        rw [hS_sum, Nat.cast_sum]
    _ ≤ ∑ _D ∈ comps, K := by
        refine Finset.sum_le_sum fun D hD => ?_
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hD
        have hsub : ((S.filter (fun w => G₁.connectedComponentMk w = G₁.connectedComponentMk v)) : Set (Fin n)) ⊆
            (G₁.connectedComponentMk v).supp := by
          intro w hw
          exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ w).mpr (Finset.mem_filter.mp hw).2
        have hle : (S.filter (fun w => G₁.connectedComponentMk w = G₁.connectedComponentMk v)).card ≤
            (G₁.connectedComponentMk v).supp.ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        exact (by exact_mod_cast hle : _ ≤ ((G₁.connectedComponentMk v).supp.ncard : ℝ)).trans
          (hsmall v (Set.mem_toFinset.mp hvS))
    _ = (comps.card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((G₂.edgeSet.ncard : ℝ) + 1) * K := mul_le_mul_of_nonneg_right hcomps_le hK_nn

/-! ### Main noncritical theorems -/

/-- Subcritical upper bound: for `0 < λ < 1` and `A > 1 / I(λ)`, `P(L₂ ≤ A log n) → 1`. -/
lemma subcritical_upper {lam A : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hA : 1 / rateI lam < A) :
    Tendsto (fun n : ℕ => probability lam n (fun G =>
      (secondLargestComponentOrder G : ℝ) ≤ A * Real.log n)) atTop (𝓝 1) := by
  have hI : 0 < rateI lam := rateI_pos hlam0 (ne_of_lt hlam1)
  have hAI : 1 < A * rateI lam := by rwa [div_lt_iff₀ hI] at hA
  have hA_pos : 0 < A := lt_trans (by positivity : 0 < 1 / rateI lam) hA
  have hbad : Tendsto (fun n : ℕ => binomProb n (edgeProbability lam n) (fun G =>
      A * Real.log n < (secondLargestComponentOrder G : ℝ))) atTop (𝓝 0) := by
    let α : ℝ := A * rateI lam - 1
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hlim : Tendsto (fun n : ℕ => Real.exp (rateI lam) * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα_pos |>.comp tendsto_natCast_atTop_atTop).const_mul (Real.exp (rateI lam))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop (max 3 ⌈lam⌉₊)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpn_eq : (edgeProbability lam n : ℝ) = lam / n := by
      dsimp only [edgeProbability]
      have hle1 : lam / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact (Nat.le_ceil lam).trans (by exact_mod_cast le_trans (le_max_right ..) hn)
      rw [min_eq_right hle1, max_eq_right (by positivity)]
    have hpn : (edgeProbability lam n : ℝ) * n ≤ lam := by rw [hpn_eq]; field_simp; exact le_rfl
    let k : ℕ := ⌊A * Real.log n⌋₊
    rw [Real.norm_of_nonneg (binomProb_nonneg n _ _)]
    have hsub : ∀ G : SimpleGraph (Fin n),
        A * Real.log n < (secondLargestComponentOrder G : ℝ) →
        ∃ v ∈ (Finset.univ : Finset (Fin n)), k < (G.connectedComponentMk v).supp.ncard := by
      intro G hgt
      have hklt : k < secondLargestComponentOrder G := by
        have h1 : (k : ℝ) ≤ A * Real.log n := Nat.floor_le (by positivity)
        have : (k : ℝ) < (secondLargestComponentOrder G : ℝ) := lt_of_le_of_lt h1 hgt
        exact_mod_cast this
      obtain ⟨C₁, _, _, hC₁, _⟩ := exists_two_gt_of_lt_secondLargest G k hklt
      obtain ⟨v, hv⟩ := C₁.nonempty_supp
      exact ⟨v, Finset.mem_univ v, ((SimpleGraph.ConnectedComponent.mem_supp_iff C₁ v).mp hv) ▸ hC₁⟩
    calc binomProb n (edgeProbability lam n) (fun G => A * Real.log n < (secondLargestComponentOrder G : ℝ))
        ≤ binomProb n (edgeProbability lam n) (fun G => ∃ v ∈ (Finset.univ : Finset (Fin n)),
            k < (G.connectedComponentMk v).supp.ncard) := binomProb_mono hsub
      _ ≤ ∑ v : Fin n, binomProb n (edgeProbability lam n)
            (fun G => k < (G.connectedComponentMk v).supp.ncard) := binomProb_exists_le ..
      _ ≤ ∑ _v : Fin n, (lam * Real.exp (1 - lam)) ^ k :=
          Finset.sum_le_sum fun v _ => bfs_exp_subcritical_upper hlam0 hlam1 hpn v
      _ = (n : ℝ) * Real.exp (-(k : ℝ) * rateI lam) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_exp_one_sub_eq_exp_neg_rateI hlam0, ← Real.exp_nat_mul]
          congr 2; ring
      _ ≤ (n : ℝ) * Real.exp (rateI lam - A * Real.log n * rateI lam) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hn_pos)
          have : A * Real.log n - 1 ≤ (k : ℝ) := by linarith [Nat.lt_floor_add_one (A * Real.log n)]
          nlinarith
      _ = Real.exp (rateI lam) * (n : ℝ) ^ (-α) := by
          rw [Real.rpow_def_of_pos hn_pos]
          calc (n : ℝ) * Real.exp (rateI lam - A * Real.log n * rateI lam)
              = Real.exp (Real.log n) * Real.exp (rateI lam - A * Real.log n * rateI lam) := by
                rw [Real.exp_log hn_pos]
            _ = Real.exp (rateI lam) * Real.exp (Real.log n * (-α)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [α]; ring
  have heq : (fun n : ℕ => probability lam n (fun G => (secondLargestComponentOrder G : ℝ) ≤ A * Real.log n)) =
      fun n : ℕ => 1 - binomProb n (edgeProbability lam n) (fun G => A * Real.log n < (secondLargestComponentOrder G : ℝ)) := by
    funext n
    have hc := binomProb_compl n (edgeProbability lam n) (fun G => A * Real.log n < (secondLargestComponentOrder G : ℝ))
    have h1 : binomProb n (edgeProbability lam n) (fun G => ¬ A * Real.log n < (secondLargestComponentOrder G : ℝ)) =
        probability lam n (fun G => (secondLargestComponentOrder G : ℝ) ≤ A * Real.log n) := by
      change binomProb n (edgeProbability lam n) _ = binomProb n (edgeProbability lam n) _
      congr 1; ext G; exact not_lt
    linarith
  rw [heq]; simpa using tendsto_const_nhds.sub hbad

/-- Supercritical upper bound: for `λ > 1` and `A > 1 / I(λ)`, `P(L₂ ≤ A log n) → 1`. -/
lemma supercritical_upper {lam A : ℝ} (hlam : 1 < lam) (hA : 1 / rateI lam < A) :
    Tendsto (fun n : ℕ => probability lam n (fun G =>
      (secondLargestComponentOrder G : ℝ) ≤ A * Real.log n)) atTop (𝓝 1) := by
  have hI : 0 < rateI lam := rateI_pos (by linarith) (ne_of_gt hlam)
  let lam_lo : ℝ := (1 + lam) / 2
  have hlo1 : 1 < lam_lo := by dsimp [lam_lo]; linarith
  have hlohi : lam_lo ≤ lam := by dsimp [lam_lo]; linarith
  have hIlo : 0 < rateI lam_lo := rateI_pos (by linarith) (ne_of_gt hlo1)
  let A₁ : ℝ := 2 / rateI lam_lo
  have hA₁ : 1 / rateI lam_lo < A₁ := by
    rw [show A₁ = 1 / rateI lam_lo + 1 / rateI lam_lo by dsimp [A₁]; ring]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1) hIlo]
  have hA₁_pos : 0 < A₁ := by positivity
  -- Mid-component bound for G ~ G(n, λ/n)
  obtain ⟨η, hη_pos, _, hnomid_G⟩ := tendsto_no_mid_comp_p (p := edgeProbability lam)
    (lam_lo := lam) (lam_hi := lam) hlam le_rfl hA (by
      filter_upwards [Filter.eventually_ge_atTop ⌈lam⌉₊] with n hn
      have hpos : (0 : ℝ) < n := by
        have : (1 : ℝ) < n := lt_of_lt_of_le hlam ((Nat.le_ceil lam).trans (by exact_mod_cast hn))
        linarith
      have hle1 : lam / (n : ℝ) ≤ 1 := by
        rw [div_le_one hpos]; exact (Nat.le_ceil lam).trans (by exact_mod_cast hn)
      change lam / (n : ℝ) ≤ max 0 (min 1 (lam / (n : ℝ))) ∧ max 0 (min 1 (lam / (n : ℝ))) ≤ lam / (n : ℝ)
      rw [min_eq_right hle1, max_eq_right (div_nonneg (by linarith) (le_of_lt hpos))]
      exact ⟨le_rfl, le_rfl⟩)
  -- Define sprinkling probabilities p₂(n) = n^(-3/2), p₁(n) = (p(n) - p₂(n)) / (1 - p₂(n))
  let p₂ : ℕ → unitInterval := fun n =>
    if hn : 2 ≤ n then
      ⟨(n : ℝ) ^ (-3 / 2 : ℝ), Real.rpow_nonneg (Nat.cast_nonneg n) _, by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        exact Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)⟩
    else 0
  let p₁ : ℕ → unitInterval := fun n =>
    ⟨max 0 (min 1 (((edgeProbability lam n : ℝ) - (p₂ n : ℝ)) / (1 - (p₂ n : ℝ)))),
      le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hp₁_ev : ∀ᶠ n : ℕ in atTop, lam_lo / (n : ℝ) ≤ (p₁ n : ℝ) ∧ (p₁ n : ℝ) ≤ lam / (n : ℝ) := by
    let N0 : ℕ := max 4 (max ⌈lam⌉₊ ⌈(2 / (lam - 1)) ^ 2⌉₊)
    filter_upwards [Filter.eventually_ge_atTop N0] with n hn
    have hn4 : 4 ≤ n := le_trans (le_max_left ..) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp_val : (edgeProbability lam n : ℝ) = lam / n := by
      dsimp only [edgeProbability]
      have hle1 : lam / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact (Nat.le_ceil lam).trans (by exact_mod_cast le_trans (le_max_left ..) (le_trans (le_max_right ..) hn))
      rw [min_eq_right hle1, max_eq_right (by positivity)]
    have hp₂_val : (p₂ n : ℝ) = (n : ℝ) ^ (-3 / 2 : ℝ) := by
      dsimp only [p₂]; rw [dite_eq_left (by omega : 2 ≤ n)]
    have hnsqrt : 2 / (lam - 1) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (2 / (lam - 1)) ^ 2 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right ..) (le_trans (le_max_right ..) hn))
      have hp := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heq : ((2 / (lam - 1)) ^ 2) ^ (1 / 2 : ℝ) = 2 / (lam - 1) := by
        rw [← Real.rpow_natCast (2 / (lam - 1)) 2, ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    have hp₂_mul_n : (p₂ n : ℝ) * n ≤ (lam - 1) / 2 := by
      rw [hp₂_val, show (n : ℝ) ^ (-3 / 2 : ℝ) * n = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ by
        rw [show (n : ℝ) ^ (-3 / 2 : ℝ) * (n : ℝ) = (n : ℝ) ^ (-3 / 2 : ℝ) * (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hn_pos, show (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hn_pos)]]
      rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hn_pos _)]
      have hpos : 0 < lam - 1 := by linarith
      calc (1 : ℝ) = (2 / (lam - 1)) * ((lam - 1) / 2) := by field_simp
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * ((lam - 1) / 2) := mul_le_mul_of_nonneg_right hnsqrt (by linarith)
        _ = ((lam - 1) / 2) * (n : ℝ) ^ (1 / 2 : ℝ) := mul_comm ..
    have hp₂_lt1 : (p₂ n : ℝ) < 1 := by
      rw [hp₂_val]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
    have hlo_div : lam_lo / (n : ℝ) ≤ ((edgeProbability lam n : ℝ) - (p₂ n : ℝ)) / (1 - (p₂ n : ℝ)) := by
      have h1 : lam_lo / (n : ℝ) ≤ lam / n - (p₂ n : ℝ) := by
        rw [show lam / n - (p₂ n : ℝ) = (lam - (p₂ n : ℝ) * n) / n by field_simp]
        exact div_le_div_of_nonneg_right (by dsimp [lam_lo]; linarith) (le_of_lt hn_pos)
      rw [hp_val]
      refine h1.trans ?_
      have hnum_nn : 0 ≤ lam / n - (p₂ n : ℝ) := by linarith [div_pos (by linarith : 0 < lam_lo) hn_pos]
      exact le_div_self hnum_nn (by linarith) (by have := (p₂ n).2.1; linarith)
    have hhi_div : ((edgeProbability lam n : ℝ) - (p₂ n : ℝ)) / (1 - (p₂ n : ℝ)) ≤ lam / n := by
      rw [hp_val, div_le_iff₀ (by linarith)]
      have hle1 : lam / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact (Nat.le_ceil lam).trans (by exact_mod_cast le_trans (le_max_left ..) (le_trans (le_max_right ..) hn))
      have := (p₂ n).2.1
      nlinarith
    have hmin_eq : min 1 (((edgeProbability lam n : ℝ) - (p₂ n : ℝ)) / (1 - (p₂ n : ℝ))) =
        ((edgeProbability lam n : ℝ) - (p₂ n : ℝ)) / (1 - (p₂ n : ℝ)) :=
      min_eq_right (hhi_div.trans (by
        rw [div_le_one hn_pos]
        exact (Nat.le_ceil lam).trans (by exact_mod_cast le_trans (le_max_left ..) (le_trans (le_max_right ..) hn))))
    have hmax_eq : max 0 (((edgeProbability lam n : ℝ) - (p₂ n : ℝ)) / (1 - (p₂ n : ℝ))) =
        ((edgeProbability lam n : ℝ) - (p₂ n : ℝ)) / (1 - (p₂ n : ℝ)) :=
      max_eq_right (le_trans (by positivity) hlo_div)
    show lam_lo / n ≤ max 0 (min 1 _) ∧ max 0 (min 1 _) ≤ lam / n
    rw [hmin_eq, hmax_eq]; exact ⟨hlo_div, hhi_div⟩
  obtain ⟨η₁, hη₁_pos, _, hnomid_G1⟩ := tendsto_no_mid_comp_p hlo1 hlohi hA₁ hp₁_ev
  -- Edge bound for G₂: P(|E(G₂)| ≥ n^(3/4)) ≤ n^(-1/4) → 0
  have hG2_edges : Tendsto (fun n : ℕ => binomProb n (p₂ n) (fun G => (n : ℝ) ^ (3 / 4 : ℝ) ≤ (G.edgeSet.ncard : ℝ)))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (binomProb_nonneg n _ _)]
    refine (binomProb_edges_ge_le (p₂ n) (Real.rpow_pos_of_pos hn_pos _)).trans ?_
    have hp₂_val : (p₂ n : ℝ) = (n : ℝ) ^ (-3 / 2 : ℝ) := by dsimp [p₂]; simp [hn]
    have hch : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [Nat.choose_two_right]
      have : n * (n - 1) / 2 ≤ n ^ 2 := by
        calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
          _ ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = n ^ 2 := (sq n).symm
      exact_mod_cast this
    rw [hp₂_val]
    calc (n.choose 2 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ)
        ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-3 / 2 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) := by gcongr
      _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
          norm_num
  -- Merge bound: (1 / η₁^2) * exp(-η₁^2 * n^(1/2)) → 0
  have hmerge_lim : Tendsto (fun n : ℕ => (1 / η₁ ^ 2) * Real.exp (-(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (1 / η₁ ^ 2)
  -- Size threshold: ((n)^(3/4) + 1) * A₁ * log n ≤ η * n eventually
  have hsize_ev : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ (3 / 4 : ℝ) + 1) * (A₁ * Real.log n) ≤ η * n := by
    have hlo : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 2,
      hlo.eventually (gt_mem_nhds (by positivity : 0 < η / (2 * A₁)))] with n hn hlt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 : (n : ℝ) ^ (3 / 4 : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      linarith
    have h2 : 2 * A₁ * Real.log n ≤ η * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)] at hlt
      have := (lt_div_iff₀ (by positivity : 0 < 2 * A₁)).mp (by
        calc Real.log n < (η / (2 * A₁)) * (n : ℝ) ^ (1 / 4 : ℝ) := hlt
          _ = η * (n : ℝ) ^ (1 / 4 : ℝ) / (2 * A₁) := by ring)
      linarith
    calc ((n : ℝ) ^ (3 / 4 : ℝ) + 1) * (A₁ * Real.log n)
        ≤ (2 * (n : ℝ) ^ (3 / 4 : ℝ)) * (A₁ * Real.log n) := by gcongr
      _ = (n : ℝ) ^ (3 / 4 : ℝ) * (2 * A₁ * Real.log n) := by ring
      _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (η * (n : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = η * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = η * n := by
          rw [← Real.rpow_add hn_pos]; norm_num
  have hbad_sum : Tendsto (fun n : ℕ =>
      binomProb n (p₁ n) (fun G₁ => ∃ C : G₁.ConnectedComponent,
        A₁ * Real.log n < (C.supp.ncard : ℝ) ∧ (C.supp.ncard : ℝ) ≤ η₁ * n) +
      binomProb n (p₂ n) (fun G₂ => (n : ℝ) ^ (3 / 4 : ℝ) ≤ (G₂.edgeSet.ncard : ℝ)) +
      (1 / η₁ ^ 2) * Real.exp (-(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) +
      binomProb n (edgeProbability lam n) (fun G => ∃ C : G.ConnectedComponent,
        A * Real.log n < (C.supp.ncard : ℝ) ∧ (C.supp.ncard : ℝ) ≤ η * n)) atTop (𝓝 0) := by
    simpa using ((hnomid_G1.add hG2_edges).add hmerge_lim).add hnomid_G
  have hbad : Tendsto (fun n : ℕ => binomProb n (edgeProbability lam n) (fun G =>
      A * Real.log n < (secondLargestComponentOrder G : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbad_sum
    filter_upwards [hp₁_ev, hsize_ev, Filter.eventually_ge_atTop (max 4 ⌈lam⌉₊)] with n ⟨hlo_p1, hhi_p1⟩ hsize hn
    have hn4 : 4 ≤ n := le_trans (le_max_left ..) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp_val : (edgeProbability lam n : ℝ) = lam / n := by
      dsimp only [edgeProbability]
      have hle1 : lam / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact (Nat.le_ceil lam).trans (by exact_mod_cast le_trans (le_max_right ..) hn)
      rw [min_eq_right hle1, max_eq_right (by positivity)]
    have hp₂_val : (p₂ n : ℝ) = (n : ℝ) ^ (-3 / 2 : ℝ) := by dsimp [p₂]; simp [show 2 ≤ n by omega]
    have hp_eq : (edgeProbability lam n : ℝ) = (p₁ n : ℝ) + (p₂ n : ℝ) - (p₁ n : ℝ) * (p₂ n : ℝ) := by
      have hp₂_lt1 : (p₂ n : ℝ) < 1 := by
        rw [hp₂_val]; exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
      have hnum_nn : 0 ≤ (edgeProbability lam n : ℝ) - (p₂ n : ℝ) := by
        have hle : (p₂ n : ℝ) ≤ lam / n := by
          have hrew : (n : ℝ) ^ (-3 / 2 : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) / (n : ℝ) := by
            conv_rhs => arg 2; rw [show (n : ℝ) = (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
            rw [← Real.rpow_sub hn_pos]
            congr 1; norm_num
          rw [hp₂_val, hrew, Real.rpow_neg (le_of_lt hn_pos)]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
          have : ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
          linarith
        linarith
      have hdiv_le1 : ((edgeProbability lam n : ℝ) - (p₂ n : ℝ)) / (1 - (p₂ n : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith [(edgeProbability lam n).2.2]
      have hp1_eq : (p₁ n : ℝ) = ((edgeProbability lam n : ℝ) - (p₂ n : ℝ)) / (1 - (p₂ n : ℝ)) := by
        change max 0 (min 1 _) = _; rw [min_eq_right hdiv_le1, max_eq_right (div_nonneg hnum_nn (by linarith))]
      rw [hp1_eq]; field_simp; ring
    let Bad1 : SimpleGraph (Fin n) → Prop := fun G₁ =>
      ∃ C : G₁.ConnectedComponent, A₁ * Real.log n < (C.supp.ncard : ℝ) ∧ (C.supp.ncard : ℝ) ≤ η₁ * n
    let Bad2 : SimpleGraph (Fin n) → Prop := fun G₂ => (n : ℝ) ^ (3 / 4 : ℝ) ≤ (G₂.edgeSet.ncard : ℝ)
    let BadM : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop := fun G₁ G₂ =>
      ∃ D₁ : G₁.ConnectedComponent, ∃ D₂ : G₁.ConnectedComponent,
        D₁ ≠ D₂ ∧ η₁ * n < (D₁.supp.ncard : ℝ) ∧ η₁ * n < (D₂.supp.ncard : ℝ) ∧
        ∀ a ∈ D₁.supp, ∀ b ∈ D₂.supp, ¬ G₂.Adj a b
    let BadG : SimpleGraph (Fin n) → Prop := fun G =>
      ∃ C : G.ConnectedComponent, A * Real.log n < (C.supp.ncard : ℝ) ∧ (C.supp.ncard : ℝ) ≤ η * n
    have hdet : ∀ G₁ G₂ : SimpleGraph (Fin n),
        A * Real.log n < (secondLargestComponentOrder (G₁ ⊔ G₂) : ℝ) →
        Bad1 G₁ ∨ Bad2 G₂ ∨ BadM G₁ G₂ ∨ BadG (G₁ ⊔ G₂) := by
      intro G₁ G₂ hgt
      by_contra hnone
      dsimp only [Bad1, Bad2, BadM, BadG] at hnone
      push Not at hnone
      obtain ⟨hn1, hn2, hnM, hnG⟩ := hnone
      -- All G₁-components of size > η₁ n merge into a single (G₁ ⊔ G₂)-component!
      have hgiant_uniq : ∀ C₁ C₂ : (G₁ ⊔ G₂).ConnectedComponent,
          (∃ v ∈ C₁.supp, η₁ * n < ((G₁.connectedComponentMk v).supp.ncard : ℝ)) →
          (∃ w ∈ C₂.supp, η₁ * n < ((G₁.connectedComponentMk w).supp.ncard : ℝ)) →
          C₁ = C₂ := by
        rintro C₁ C₂ ⟨v, hv, hvb⟩ ⟨w, hw, hwb⟩
        have hreach : (G₁ ⊔ G₂).Reachable v w := by
          by_cases hD : G₁.connectedComponentMk v = G₁.connectedComponentMk w
          · exact (SimpleGraph.ConnectedComponent.exact hD).mono le_sup_left
          · obtain ⟨a, ha, b, hb, hab⟩ := hnM _ _ hD hvb hwb
            have h1 : (G₁ ⊔ G₂).Reachable v a :=
              (SimpleGraph.ConnectedComponent.exact
                ((SimpleGraph.ConnectedComponent.mem_supp_iff _ a).mp ha).symm).mono le_sup_left
            have h2 : (G₁ ⊔ G₂).Reachable b w :=
              (SimpleGraph.ConnectedComponent.exact
                ((SimpleGraph.ConnectedComponent.mem_supp_iff _ b).mp hb)).mono le_sup_left
            exact h1.trans (hab.reachable.mono le_sup_right |>.trans h2)
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ v).mp hv
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ w).mp hw
        exact h1.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans h2)
      -- Therefore at most one (G₁ ⊔ G₂)-component exceeds A * log n!
      let k : ℕ := ⌊A * Real.log n⌋₊
      have hklt : k < secondLargestComponentOrder (G₁ ⊔ G₂) := by
        have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have h1 : (k : ℝ) ≤ A * Real.log n := Nat.floor_le (by
          have : 0 < A := lt_trans (by positivity : 0 < 1 / rateI lam) hA
          positivity)
        exact_mod_cast lt_of_le_of_lt h1 hgt
      obtain ⟨C₁, C₂, hCne, hC₁, hC₂⟩ := exists_two_gt_of_lt_secondLargest (G₁ ⊔ G₂) k hklt
      have hC_gt : ∀ C : (G₁ ⊔ G₂).ConnectedComponent, k < C.supp.ncard → A * Real.log n < (C.supp.ncard : ℝ) := by
        intro C hC
        have : (k + 1 : ℕ) ≤ C.supp.ncard := hC
        have : (k : ℝ) + 1 ≤ (C.supp.ncard : ℝ) := by exact_mod_cast this
        linarith [Nat.lt_floor_add_one (A * Real.log n)]
      have hbig_of_gt : ∀ C : (G₁ ⊔ G₂).ConnectedComponent, A * Real.log n < (C.supp.ncard : ℝ) →
          ∃ v ∈ C.supp, η₁ * n < ((G₁.connectedComponentMk v).supp.ncard : ℝ) := by
        intro C hCA
        by_contra hsmall_all
        push Not at hsmall_all
        have hle_A1 : ∀ v ∈ C.supp, ((G₁.connectedComponentMk v).supp.ncard : ℝ) ≤ A₁ * Real.log n := by
          intro v hv
          by_contra hgt1
          exact not_lt_of_ge (hsmall_all v hv) (hn1 (G₁.connectedComponentMk v) (lt_of_not_ge hgt1))
        have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hsz := comp_ncard_le_of_sup G₁ G₂ C (by positivity : 0 ≤ A₁ * Real.log n) hle_A1
        have hle_ηn : (C.supp.ncard : ℝ) ≤ η * n := by
          calc (C.supp.ncard : ℝ) ≤ ((G₂.edgeSet.ncard : ℝ) + 1) * (A₁ * Real.log n) := hsz
            _ ≤ ((n : ℝ) ^ (3 / 4 : ℝ) + 1) * (A₁ * Real.log n) := by
                have := le_of_lt hn2; gcongr
            _ ≤ η * n := hsize
        exact not_le_of_gt (hnG C hCA) hle_ηn
      exact hCne (hgiant_uniq C₁ C₂ (hbig_of_gt C₁ (hC_gt C₁ hC₁)) (hbig_of_gt C₂ (hC_gt C₂ hC₂)))
    have hmerge_G1 : ∀ G₁ : SimpleGraph (Fin n),
        binomProb n (p₂ n) (fun G₂ => BadM G₁ G₂) ≤
          (1 / η₁ ^ 2) * Real.exp (-(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) := fun G₁ => by
      classical
      let big := (Finset.univ : Finset G₁.ConnectedComponent).filter fun D => η₁ * n < (D.supp.ncard : ℝ)
      have hbig_card : (big.card : ℝ) ≤ 1 / η₁ := by
        have hsum : ∑ D : G₁.ConnectedComponent, D.supp.ncard = n := by
          simpa using sum_component_ncard G₁
        have hlb : (big.card : ℝ) * (η₁ * n) ≤ (n : ℝ) := by
          calc (big.card : ℝ) * (η₁ * n)
              = ∑ _D ∈ big, (η₁ * n) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ D ∈ big, (D.supp.ncard : ℝ) := Finset.sum_le_sum fun D hD =>
                le_of_lt (Finset.mem_filter.mp hD).2
            _ ≤ ∑ D : G₁.ConnectedComponent, (D.supp.ncard : ℝ) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
            _ = n := by exact_mod_cast hsum
        rw [le_div_iff₀ hη₁_pos]; nlinarith
      calc binomProb n (p₂ n) (fun G₂ => BadM G₁ G₂)
          ≤ binomProb n (p₂ n) (fun G₂ => ∃ D₁ ∈ big, ∃ D₂ ∈ big.erase D₁,
              ∀ a ∈ D₁.supp.toFinset, ∀ b ∈ D₂.supp.toFinset, ¬ G₂.Adj a b) :=
            binomProb_mono fun G₂ ⟨D₁, D₂, hne, hb₁, hb₂, hna⟩ =>
              ⟨D₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁⟩,
               D₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₂⟩⟩,
               fun a ha b hb => hna a (Set.mem_toFinset.mp ha) b (Set.mem_toFinset.mp hb)⟩
        _ ≤ ∑ D₁ ∈ big, ∑ D₂ ∈ big.erase D₁,
              binomProb n (p₂ n) (fun G₂ => ∀ a ∈ D₁.supp.toFinset, ∀ b ∈ D₂.supp.toFinset, ¬ G₂.Adj a b) :=
            (binomProb_exists_le ..).trans (Finset.sum_le_sum fun D₁ _ => binomProb_exists_le ..)
        _ ≤ ∑ D₁ ∈ big, ∑ _D₂ ∈ big.erase D₁, Real.exp (-(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) := by
            refine Finset.sum_le_sum fun D₁ hD₁ => Finset.sum_le_sum fun D₂ hD₂e => ?_
            have hne : D₁ ≠ D₂ := (Finset.mem_erase.mp hD₂e).1.symm
            have hD₂ : D₂ ∈ big := (Finset.mem_erase.mp hD₂e).2
            have hdisj : Disjoint D₁.supp.toFinset D₂.supp.toFinset :=
              Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
                hne (((SimpleGraph.ConnectedComponent.mem_supp_iff D₁ v).mp (Set.mem_toFinset.mp hv₁)).symm.trans
                  ((SimpleGraph.ConnectedComponent.mem_supp_iff D₂ v).mp (Set.mem_toFinset.mp hv₂)))
            rw [binomProb_no_edge_between (p₂ n) hdisj, hp₂_val]
            have hc1 : η₁ * n ≤ (D₁.supp.toFinset.card : ℝ) := by
              rw [← Set.ncard_eq_toFinset_card']; exact le_of_lt (Finset.mem_filter.mp hD₁).2
            have hc2 : η₁ * n ≤ (D₂.supp.toFinset.card : ℝ) := by
              rw [← Set.ncard_eq_toFinset_card']; exact le_of_lt (Finset.mem_filter.mp hD₂).2
            calc (1 - (n : ℝ) ^ (-3 / 2 : ℝ)) ^ (D₁.supp.toFinset.card * D₂.supp.toFinset.card)
                ≤ (Real.exp (-((n : ℝ) ^ (-3 / 2 : ℝ)))) ^ (D₁.supp.toFinset.card * D₂.supp.toFinset.card) :=
                  pow_le_pow_left₀ (by have := (p₂ n).2.2; rw [hp₂_val] at this; linarith)
                    (by linarith [Real.add_one_le_exp (-((n : ℝ) ^ (-3 / 2 : ℝ)))]) _
              _ = Real.exp (-((n : ℝ) ^ (-3 / 2 : ℝ) * (D₁.supp.toFinset.card * D₂.supp.toFinset.card))) := by
                  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
              _ ≤ Real.exp (-(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hmul : η₁ ^ 2 * (n : ℝ) ^ 2 ≤
                      (D₁.supp.toFinset.card : ℝ) * (D₂.supp.toFinset.card : ℝ) := by
                    calc η₁ ^ 2 * (n : ℝ) ^ 2 = (η₁ * n) * (η₁ * n) := by ring
                      _ ≤ (D₁.supp.toFinset.card : ℝ) * (D₂.supp.toFinset.card : ℝ) :=
                          mul_le_mul hc1 hc2 (by positivity) (Nat.cast_nonneg _)
                  have hprod : (n : ℝ) ^ (-3 / 2 : ℝ) * (η₁ ^ 2 * (n : ℝ) ^ 2) =
                      η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
                    rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast,
                      show (n : ℝ) ^ (-3 / 2 : ℝ) * (η₁ ^ 2 * (n : ℝ) ^ (2 : ℝ)) =
                        η₁ ^ 2 * ((n : ℝ) ^ (-3 / 2 : ℝ) * (n : ℝ) ^ (2 : ℝ)) by ring,
                      ← Real.rpow_add hn_pos]; norm_num
                  nlinarith [Real.rpow_pos_of_pos hn_pos (-3 / 2 : ℝ)]
        _ ≤ ∑ _D₁ ∈ big, ∑ _D₂ ∈ big, Real.exp (-(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) :=
            Finset.sum_le_sum fun D₁ _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset D₁ big)
                (fun _ _ _ => le_of_lt (Real.exp_pos _))
        _ = (big.card : ℝ) ^ 2 * Real.exp (-(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (1 / η₁ ^ 2) * Real.exp (-(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
            calc (big.card : ℝ) ^ 2 ≤ (1 / η₁) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbig_card 2
              _ = 1 / η₁ ^ 2 := by ring
    rw [Real.norm_of_nonneg (binomProb_nonneg n _ _)]
    have hsp := binomProb_sprinkle n (p₁ n) (p₂ n) (edgeProbability lam n) hp_eq
      (fun G => A * Real.log n < (secondLargestComponentOrder G : ℝ))
    rw [hsp]
    have hbd : ∀ G₁ : SimpleGraph (Fin n),
        binomProb n (p₂ n) (fun G₂ => A * Real.log n < (secondLargestComponentOrder (G₁ ⊔ G₂) : ℝ)) ≤
        (if Bad1 G₁ then (1 : ℝ) else 0) +
        binomProb n (p₂ n) (fun G₂ => Bad2 G₂) +
        (1 / η₁ ^ 2) * Real.exp (-(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) +
        binomProb n (p₂ n) (fun G₂ => BadG (G₁ ⊔ G₂)) := fun G₁ => by
      calc _ ≤ binomProb n (p₂ n) (fun G₂ => Bad1 G₁ ∨ Bad2 G₂ ∨ BadM G₁ G₂ ∨ BadG (G₁ ⊔ G₂)) :=
            binomProb_mono (hdet G₁)
        _ ≤ binomProb n (p₂ n) (fun _ => Bad1 G₁) +
            binomProb n (p₂ n) (fun G₂ => Bad2 G₂) +
            binomProb n (p₂ n) (fun G₂ => BadM G₁ G₂) +
            binomProb n (p₂ n) (fun G₂ => BadG (G₁ ⊔ G₂)) := by
            have h1 := binomProb_union_le n (p₂ n) (fun _ => Bad1 G₁) (fun G₂ => Bad2 G₂ ∨ BadM G₁ G₂ ∨ BadG (G₁ ⊔ G₂))
            have h2 := binomProb_union_le n (p₂ n) (fun G₂ => Bad2 G₂) (fun G₂ => BadM G₁ G₂ ∨ BadG (G₁ ⊔ G₂))
            have h3 := binomProb_union_le n (p₂ n) (fun G₂ => BadM G₁ G₂) (fun G₂ => BadG (G₁ ⊔ G₂))
            linarith
        _ ≤ _ := by
            have hb1 : binomProb n (p₂ n) (fun _ => Bad1 G₁) ≤ if Bad1 G₁ then (1 : ℝ) else 0 := by
              split_ifs with h
              · exact binomProb_le_one ..
              · rw [binomProb_eq_sum]; simp [h]
            linarith [hmerge_G1 G₁]
    calc ∑ G₁ : SimpleGraph (Fin n), graphWeight n (p₁ n) G₁ *
            binomProb n (p₂ n) (fun G₂ => A * Real.log n < (secondLargestComponentOrder (G₁ ⊔ G₂) : ℝ))
        ≤ ∑ G₁ : SimpleGraph (Fin n), graphWeight n (p₁ n) G₁ *
            ((if Bad1 G₁ then (1 : ℝ) else 0) + binomProb n (p₂ n) Bad2 +
              (1 / η₁ ^ 2) * Real.exp (-(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) +
              binomProb n (p₂ n) (fun G₂ => BadG (G₁ ⊔ G₂))) :=
          Finset.sum_le_sum fun G₁ _ => mul_le_mul_of_nonneg_left (hbd G₁) (graphWeight_nonneg n (p₁ n) G₁)
      _ = binomProb n (p₁ n) Bad1 + binomProb n (p₂ n) Bad2 +
            (1 / η₁ ^ 2) * Real.exp (-(η₁ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) +
            binomProb n (edgeProbability lam n) BadG := by
          have hG1_eq : ∑ G₁ : SimpleGraph (Fin n), graphWeight n (p₁ n) G₁ *
              (if Bad1 G₁ then (1 : ℝ) else 0) = binomProb n (p₁ n) Bad1 := by
            rw [binomProb_eq_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun G _ => by split_ifs <;> ring
          have hG_eq : ∑ G₁ : SimpleGraph (Fin n), graphWeight n (p₁ n) G₁ *
              binomProb n (p₂ n) (fun G₂ => BadG (G₁ ⊔ G₂)) =
              binomProb n (edgeProbability lam n) BadG :=
            (binomProb_sprinkle n (p₁ n) (p₂ n) (edgeProbability lam n) hp_eq BadG).symm
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_graphWeight_eq_one, one_mul]
          rw [hG1_eq, hG_eq]
  have heq : (fun n : ℕ => probability lam n (fun G => (secondLargestComponentOrder G : ℝ) ≤ A * Real.log n)) =
      fun n : ℕ => 1 - binomProb n (edgeProbability lam n) (fun G => A * Real.log n < (secondLargestComponentOrder G : ℝ)) := by
    funext n
    have hc := binomProb_compl n (edgeProbability lam n) (fun G => A * Real.log n < (secondLargestComponentOrder G : ℝ))
    have h1 : binomProb n (edgeProbability lam n) (fun G => ¬ A * Real.log n < (secondLargestComponentOrder G : ℝ)) =
        probability lam n (fun G => (secondLargestComponentOrder G : ℝ) ≤ A * Real.log n) := by
      change binomProb n (edgeProbability lam n) _ = binomProb n (edgeProbability lam n) _
      congr 1; ext G; exact not_lt
    linarith
  rw [heq]; simpa using tendsto_const_nhds.sub hbad

/-- Noncritical lower bound when `1 / I(λ) - ε > 0`. -/
lemma noncritical_lower_pos {lam ε : ℝ} (hlam : 0 < lam) (hne : lam ≠ 1) (hε : 0 < ε)
    (hpos : 0 < 1 / rateI lam - ε) :
    Tendsto (fun n : ℕ => probability lam n (fun G =>
      (1 / rateI lam - ε) * Real.log n < (secondLargestComponentOrder G : ℝ))) atTop (𝓝 1) := by
  have hI : 0 < rateI lam := rateI_pos hlam hne
  have hneg := hpos
  let B : ℝ := 1 / rateI lam - ε / 2
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hBI_lt : B * rateI lam < 1 := by
    dsimp [B]; have : 1 / rateI lam * rateI lam = 1 := by field_simp
    nlinarith
  let δ : ℝ := 1 - B * rateI lam
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let s_of : ℕ → ℕ := fun n => ⌈B * Real.log n⌉₊
  have hs_log : Tendsto (fun n : ℕ => (s_of n : ℝ) ^ 2 / n) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    have hsq : Tendsto (fun n : ℕ => (B + 1) ^ 2 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2)
        atTop (𝓝 0) := by
      simpa using (hlog_div.pow 2).const_mul ((B + 1) ^ 2)
    refine squeeze_zero_norm' ?_ hsq
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge1 : 1 ≤ Real.log n := by
      rw [← Real.exp_le_exp, Real.exp_log hn_pos]
      exact ((le_of_lt Real.exp_one_lt_d9).trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
        (by exact_mod_cast (by omega : 3 ≤ n))
    rw [Real.norm_of_nonneg (by positivity)]
    have hs_ub : (s_of n : ℝ) ≤ (B + 1) * Real.log n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ B * Real.log n by positivity)
      linarith
    calc (s_of n : ℝ) ^ 2 / n
        ≤ ((B + 1) * Real.log n) ^ 2 / n := by gcongr
      _ = (B + 1) ^ 2 * (Real.log n / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [mul_pow, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2,
            ← Real.rpow_mul (le_of_lt hn_pos)]
          norm_num; ring
  have hμ_inv : Tendsto (fun n : ℕ =>
      (lam * Real.exp (1 + rateI lam) * Real.exp 1) *
        ((B + 1) * Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / (n : ℝ) ^ δ) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (δ * (2 / 5 : ℝ))) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by positivity : 0 < δ * (2 / 5 : ℝ))).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    have hpow := (hlog_div.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 5 / 2))).const_mul
      ((lam * Real.exp (1 + rateI lam) * Real.exp 1) * (B + 1) ^ (5 / 2 : ℝ))
    simp only [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0), mul_zero] at hpow
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.div_rpow hlog_nn (Real.rpow_nonneg (le_of_lt hn_pos) _),
      ← Real.rpow_mul (le_of_lt hn_pos),
      show δ * (2 / 5 : ℝ) * (5 / 2 : ℝ) = δ by ring,
      Real.mul_rpow (by positivity) hlog_nn]
    ring
  have hρ_lim : Tendsto (fun n : ℕ => Real.exp (2 * lam * ((s_of n : ℝ) ^ 2 / n)) - 1) atTop (𝓝 0) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp (by simpa using hs_log.const_mul (2 * lam))
    simpa only [Function.comp_def, Real.exp_zero, sub_self] using h1.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hbad : Tendsto (fun n : ℕ => binomProb n (edgeProbability lam n) (fun G =>
      (secondLargestComponentOrder G : ℝ) ≤ (1 / rateI lam - ε) * Real.log n)) atTop (𝓝 0) := by
    let g_ub : ℕ → ℝ := fun n =>
      4 * (Real.exp (2 * lam * ((s_of n : ℝ) ^ 2 / n)) - 1) +
      4 * ((lam * Real.exp (1 + rateI lam) * Real.exp 1) *
        ((B + 1) * Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / (n : ℝ) ^ δ)
    have hg_lim : Tendsto g_ub atTop (𝓝 0) := by
      simpa [g_ub] using (hρ_lim.const_mul 4).add (hμ_inv.const_mul 4)
    refine squeeze_zero_norm' ?_ hg_lim
    have hsmall_n : ∀ᶠ n : ℕ in atTop,
        (lam * Real.exp (1 + rateI lam) * Real.exp 1) *
          ((B + 1) * Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / (n : ℝ) ^ δ ≤ 1 / 4 :=
      hμ_inv.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have hsmall_s2 : ∀ᶠ n : ℕ in atTop, (s_of n : ℝ) ^ 2 / n ≤ 1 / 4 :=
      hs_log.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have hs_over_n : Tendsto (fun n : ℕ => (s_of n : ℝ) / n) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hs_log
      filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      have hs1 : 1 ≤ (s_of n : ℝ) := by
        have hlog1 : 1 ≤ Real.log n := by
          rw [← Real.exp_le_exp, Real.exp_log (by exact_mod_cast (by omega : 0 < n))]
          exact ((le_of_lt Real.exp_one_lt_d9).trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
            (by exact_mod_cast (by omega : 3 ≤ n))
        exact_mod_cast Nat.ceil_pos.mpr (by positivity : 0 < B * Real.log n)
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n)
    filter_upwards [hsmall_n, hsmall_s2,
      hs_over_n.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hs_over_n.eventually (ge_mem_nhds (by positivity : 0 < 1 / (8 * lam ^ 2))),
      Filter.eventually_ge_atTop (max 3 ⌈max (2 * lam) (4 * lam ^ 2)⌉₊)] with n hμ_ub hs2_ub hsn_ub hlam_sn_ub hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge1 : 1 ≤ Real.log n := by
      rw [← Real.exp_le_exp, Real.exp_log hn_pos]
      exact ((le_of_lt Real.exp_one_lt_d9).trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
        (by exact_mod_cast (by omega : 3 ≤ n))
    have hp_val : (edgeProbability lam n : ℝ) = lam / n := by
      dsimp only [edgeProbability]
      have h2lam : 2 * lam ≤ (n : ℝ) :=
        (le_max_left ..).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right ..) hn))
      have hle1 : lam / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
      rw [min_eq_right hle1, max_eq_right (by positivity)]
    have hp_half : (edgeProbability lam n : ℝ) ≤ 1 / 2 := by
      rw [hp_val, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      have h2lam : 2 * lam ≤ (n : ℝ) :=
        (le_max_left ..).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right ..) hn))
      linarith
    have hs1 : 1 ≤ s_of n := Nat.ceil_pos.mpr (by positivity)
    have h2sn : 2 * s_of n ≤ n := by
      have : 2 * (s_of n : ℝ) ≤ n := by rw [div_le_iff₀ hn_pos] at hsn_ub; linarith
      exact_mod_cast this
    have hsn_le : s_of n ≤ n := by omega
    have hs_ub : (s_of n : ℝ) ≤ (B + 1) * Real.log n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ B * Real.log n by positivity)
      linarith
    -- Lower bound μ = treeMu n (s_of n) (λ / n)
    have hμ_lb : ((n : ℝ) ^ δ) / ((lam * Real.exp (1 + rateI lam) * Real.exp 1) *
        ((B + 1) * Real.log n) ^ (5 / 2 : ℝ)) ≤ treeMu n (s_of n) (edgeProbability lam n : ℝ) := by
      have hlb := treeMu_ge hs1 h2sn (by rw [hp_val]; positivity) hp_half
      rw [hp_val] at hlb ⊢
      rw [show lam / (n : ℝ) * n = lam by field_simp, mul_exp_one_sub_eq_exp_neg_rateI hlam,
        ← Real.exp_nat_mul] at hlb
      refine le_trans ?_ hlb
      have herr_ge : Real.exp (-1) ≤
          Real.exp (-((s_of n : ℝ) ^ 2 / (2 * n)) + lam / n * (s_of n : ℝ) ^ 2 / 2 -
            (s_of n : ℝ) ^ 3 / n ^ 2 - (lam / n) ^ 2 * (s_of n : ℝ) * n) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (s_of n : ℝ) ^ 2 / (2 * n) ≤ 1 / 8 := by
          rw [show (s_of n : ℝ) ^ 2 / (2 * n) = ((s_of n : ℝ) ^ 2 / n) / 2 by ring]; linarith
        have h2 : (s_of n : ℝ) ^ 3 / n ^ 2 ≤ 1 / 8 := by
          rw [show (s_of n : ℝ) ^ 3 / n ^ 2 = ((s_of n : ℝ) ^ 2 / n) * ((s_of n : ℝ) / n) by ring]
          calc ((s_of n : ℝ) ^ 2 / n) * ((s_of n : ℝ) / n) ≤ (1 / 4) * (1 / 2) :=
                mul_le_mul hs2_ub hsn_ub (by positivity) (by norm_num)
            _ = 1 / 8 := by norm_num
        have h3 : (lam / (n : ℝ)) ^ 2 * (s_of n : ℝ) * n ≤ 1 / 8 := by
          have heq : (lam / (n : ℝ)) ^ 2 * (s_of n : ℝ) * n = lam ^ 2 * ((s_of n : ℝ) / n) := by field_simp
          rw [heq]
          have := mul_le_mul_of_nonneg_left hlam_sn_ub (sq_nonneg lam)
          have hcanc : lam ^ 2 * (1 / (8 * lam ^ 2)) = 1 / 8 := by field_simp
          linarith
        have hpos_t : 0 ≤ lam / (n : ℝ) * (s_of n : ℝ) ^ 2 / 2 := by positivity
        linarith
      have hsp : (s_of n : ℝ) ^ (5 / 2 : ℝ) ≤ ((B + 1) * Real.log n) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hs_ub (by norm_num)
      have hmain_exp : (n : ℝ) ^ δ * Real.exp (-rateI lam) ≤ (n : ℝ) * Real.exp ((s_of n : ℝ) * -rateI lam) := by
        calc (n : ℝ) ^ δ * Real.exp (-rateI lam)
            = Real.exp (Real.log n * δ + (-rateI lam)) := by
              rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
          _ ≤ Real.exp (Real.log n + (s_of n : ℝ) * -rateI lam) := by
              refine Real.exp_le_exp.mpr ?_
              have hsc : (s_of n : ℝ) < B * Real.log n + 1 := Nat.ceil_lt_add_one (show 0 ≤ B * Real.log n by positivity)
              dsimp [δ]; nlinarith
          _ = (n : ℝ) * Real.exp ((s_of n : ℝ) * -rateI lam) := by
              rw [Real.exp_add, Real.exp_log hn_pos]
      have he1 : Real.exp (1 + rateI lam) = Real.exp 1 * Real.exp (rateI lam) := Real.exp_add ..
      calc (n : ℝ) ^ δ / ((lam * Real.exp (1 + rateI lam) * Real.exp 1) * ((B + 1) * Real.log n) ^ (5 / 2 : ℝ))
          = ((n : ℝ) ^ δ * Real.exp (-rateI lam)) / (lam * Real.exp 1 * ((B + 1) * Real.log n) ^ (5 / 2 : ℝ)) *
              Real.exp (-1) := by
            rw [he1, Real.exp_neg, Real.exp_neg]; field_simp
        _ ≤ ((n : ℝ) * Real.exp ((s_of n : ℝ) * -rateI lam)) / (lam * Real.exp 1 * (s_of n : ℝ) ^ (5 / 2 : ℝ)) *
              Real.exp (-((s_of n : ℝ) ^ 2 / (2 * n)) + lam / n * (s_of n : ℝ) ^ 2 / 2 -
                (s_of n : ℝ) ^ 3 / n ^ 2 - (lam / n) ^ 2 * (s_of n : ℝ) * n) := by
            refine mul_le_mul ?_ herr_ge (le_of_lt (Real.exp_pos _)) (by positivity)
            exact div_le_div₀ (by positivity) hmain_exp (by positivity) (by gcongr)
        _ = (n : ℝ) / (lam * Real.exp 1 * (s_of n : ℝ) ^ (5 / 2 : ℝ)) *
              Real.exp ((s_of n : ℝ) * -rateI lam) *
              Real.exp (-((s_of n : ℝ) ^ 2 / (2 * n)) + lam / n * (s_of n : ℝ) ^ 2 / 2 -
                (s_of n : ℝ) ^ 3 / n ^ 2 - (lam / n) ^ 2 * (s_of n : ℝ) * n) := by ring
    set μ := treeMu n (s_of n) (edgeProbability lam n : ℝ)
    have hμ_ge4 : 4 ≤ μ := by
      refine le_trans ?_ hμ_lb
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)] at hμ_ub
      linarith
    have hcheb := prob_lt_two_trees_le (n := n) (k := s_of n) (l := s_of n) hs1 hsn_le
      (edgeProbability lam n) (lt_of_le_of_lt hp_half (by norm_num))
      (ρ := Real.exp (2 * lam * (s_of n : ℝ) / n)) (Real.one_le_exp (by positivity))
      (fun s₁ hs₁ s₂ hs₂ => by
        have e1 : s₁ = s_of n := by rw [Finset.mem_Icc] at hs₁; omega
        have e2 : s₂ = s_of n := by rw [Finset.mem_Icc] at hs₂; omega
        subst e1 e2
        have hch : ((n - s_of n).choose (s_of n) : ℝ) ≤ (n.choose (s_of n) : ℝ) := by
          exact_mod_cast Nat.choose_le_choose (s_of n) (Nat.sub_le n (s_of n))
        have hfac_ge1 : 1 ≤ (Real.exp (2 * lam * (s_of n : ℝ) / n)) ^ s_of n *
            (1 - (edgeProbability lam n : ℝ)) ^ (s_of n * s_of n) := by
          rw [hp_val]
          have h1 := exp_neg_sub_sq_le_one_sub (by positivity : 0 ≤ lam / n) (by rwa [hp_val] at hp_half)
          calc (1 : ℝ) ≤ Real.exp (2 * lam * (s_of n : ℝ) ^ 2 / n +
                (-(lam / n) - (lam / n) ^ 2) * (s_of n : ℝ) ^ 2) := by
                refine Real.one_le_exp ?_
                have hlam_n : lam / (n : ℝ) ≤ 1 := by linarith [hp_half, hp_val]
                have heq : 2 * lam * (s_of n : ℝ) ^ 2 / n + (-(lam / n) - (lam / n) ^ 2) * (s_of n : ℝ) ^ 2 =
                    (lam / n) * (1 - lam / n) * (s_of n : ℝ) ^ 2 := by ring
                rw [heq]; have : 0 ≤ 1 - lam / n := by linarith
                positivity
            _ = Real.exp (2 * lam * (s_of n : ℝ) ^ 2 / n) *
                Real.exp ((-(lam / n) - (lam / n) ^ 2) * ((s_of n * s_of n : ℕ) : ℝ)) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
            _ = (Real.exp (2 * lam * (s_of n : ℝ) / n)) ^ s_of n *
                (Real.exp (-(lam / n) - (lam / n) ^ 2)) ^ (s_of n * s_of n) := by
                rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1
                · congr 1; ring
                · congr 1; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 _) (by positivity)
        calc ((n - s_of n).choose (s_of n) : ℝ)
            ≤ (n.choose (s_of n) : ℝ) * 1 := by linarith
          _ ≤ (n.choose (s_of n) : ℝ) * ((Real.exp (2 * lam * (s_of n : ℝ) / n)) ^ s_of n *
                (1 - (edgeProbability lam n : ℝ)) ^ (s_of n * s_of n)) :=
              mul_le_mul_of_nonneg_left hfac_ge1 (Nat.cast_nonneg _)
          _ = _ := by ring)
      (by simpa [Finset.Icc_self] using (by linarith : 2 < μ))
    simp only [Finset.Icc_self, Finset.sum_singleton] at hcheb
    rw [Real.norm_of_nonneg (binomProb_nonneg n _ _)]
    have hsub_ev : binomProb n (edgeProbability lam n) (fun G =>
          (secondLargestComponentOrder G : ℝ) ≤ (1 / rateI lam - ε) * Real.log n) ≤
        binomProb n (edgeProbability lam n) (fun G => secondLargestComponentOrder G < s_of n) :=
      binomProb_mono fun G hle => by
        have h1 : B * Real.log n ≤ (s_of n : ℝ) := Nat.le_ceil _
        have : (secondLargestComponentOrder G : ℝ) < (s_of n : ℝ) := by dsimp [B] at h1; nlinarith
        exact_mod_cast this
    refine (hsub_ev.trans hcheb).trans ?_
    have hρ_pow : (Real.exp (2 * lam * (s_of n : ℝ) / n)) ^ s_of n =
        Real.exp (2 * lam * ((s_of n : ℝ) ^ 2 / n)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hρ_pow]
    have hgap_sq : (μ / 2) ^ 2 ≤ (μ - 2) ^ 2 := by nlinarith
    have hρ_nn : 0 ≤ Real.exp (2 * lam * ((s_of n : ℝ) ^ 2 / n)) - 1 := by
      linarith [Real.one_le_exp (show 0 ≤ 2 * lam * ((s_of n : ℝ) ^ 2 / n) by positivity)]
    have h1 : ((Real.exp (2 * lam * ((s_of n : ℝ) ^ 2 / n)) - 1) * μ ^ 2 + μ) / (μ - 2) ^ 2 ≤
        4 * (Real.exp (2 * lam * ((s_of n : ℝ) ^ 2 / n)) - 1) + 4 / μ := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hgap_sq).trans_eq ?_
      field_simp; ring
    refine h1.trans (add_le_add le_rfl ?_)
    have hinv_le : 1 / μ ≤ (lam * Real.exp (1 + rateI lam) * Real.exp 1) *
        ((B + 1) * Real.log n) ^ (5 / 2 : ℝ) / (n : ℝ) ^ δ := by
      rw [one_div_le (by linarith) (by positivity)]
      rw [one_div_div]; exact hμ_lb
    have h4 : 4 / μ ≤ 4 * ((lam * Real.exp (1 + rateI lam) * Real.exp 1) *
        ((B + 1) * Real.log n) ^ (5 / 2 : ℝ) / (n : ℝ) ^ δ) := by
      calc 4 / μ = 4 * (1 / μ) := by ring
        _ ≤ 4 * ((lam * Real.exp (1 + rateI lam) * Real.exp 1) *
            ((B + 1) * Real.log n) ^ (5 / 2 : ℝ) / (n : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 4)
    exact h4
  have heq : (fun n : ℕ => probability lam n (fun G =>
        (1 / rateI lam - ε) * Real.log n < (secondLargestComponentOrder G : ℝ))) =
      fun n : ℕ => 1 - binomProb n (edgeProbability lam n) (fun G =>
        (secondLargestComponentOrder G : ℝ) ≤ (1 / rateI lam - ε) * Real.log n) := by
    funext n
    have hc := binomProb_compl n (edgeProbability lam n) (fun G =>
      (secondLargestComponentOrder G : ℝ) ≤ (1 / rateI lam - ε) * Real.log n)
    have h1 : binomProb n (edgeProbability lam n) (fun G =>
          ¬ (secondLargestComponentOrder G : ℝ) ≤ (1 / rateI lam - ε) * Real.log n) =
        probability lam n (fun G =>
          (1 / rateI lam - ε) * Real.log n < (secondLargestComponentOrder G : ℝ)) := by
      change binomProb n (edgeProbability lam n) _ = binomProb n (edgeProbability lam n) _
      congr 1; ext G; exact not_le
    linarith
  rw [heq]; simpa using tendsto_const_nhds.sub hbad

/-- Noncritical lower bound for all `ε > 0`. -/
lemma noncritical_lower {lam ε : ℝ} (hlam : 0 < lam) (hne : lam ≠ 1) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => probability lam n (fun G =>
      (1 / rateI lam - ε) * Real.log n < (secondLargestComponentOrder G : ℝ))) atTop (𝓝 1) := by
  have hI : 0 < rateI lam := rateI_pos hlam hne
  by_cases hpos : 0 < 1 / rateI lam - ε
  · exact noncritical_lower_pos hlam hne hε hpos
  · let ε' : ℝ := 1 / (2 * rateI lam)
    have hε'_pos : 0 < ε' := by positivity
    have hpos' : 0 < 1 / rateI lam - ε' := by
      rw [show 1 / rateI lam - ε' = 1 / (2 * rateI lam) by dsimp [ε']; ring]
      positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (noncritical_lower_pos hlam hne hε'_pos hpos')
      tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact binomProb_mono fun G h => by nlinarith
    · filter_upwards with n; exact binomProb_le_one ..

/-- Theorem 2 of `Erdos745`: supercritical upper bound. -/
theorem supercritical (lam : ℝ) (hlam : 1 < lam) (A : ℝ)
    (hA : 1 / (lam - 1 - Real.log lam) < A) :
    Tendsto (fun n : ℕ => probability lam n (fun G =>
      (secondLargestComponentOrder G : ℝ) ≤ A * Real.log n)) atTop (𝓝 1) :=
  supercritical_upper hlam hA

/-- Theorem 3 of `Erdos745`: noncritical asymptotic convergence in probability. -/
theorem noncritical_asymptotic (lam : ℝ) (hlam : 0 < lam) (hne : lam ≠ 1) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => probability lam n (fun G =>
      |(secondLargestComponentOrder G : ℝ) / Real.log n -
        1 / (lam - 1 - Real.log lam)| < ε)) atTop (𝓝 1) := by
  intro ε hε
  have hlo := noncritical_lower hlam hne hε
  have hhi : Tendsto (fun n : ℕ => probability lam n (fun G =>
      (secondLargestComponentOrder G : ℝ) < (1 / rateI lam + ε) * Real.log n)) atTop (𝓝 1) := by
    have hA : 1 / rateI lam < 1 / rateI lam + ε / 2 := by linarith
    have hle : Tendsto (fun n : ℕ => probability lam n (fun G =>
        (secondLargestComponentOrder G : ℝ) ≤ (1 / rateI lam + ε / 2) * Real.log n)) atTop (𝓝 1) :=
      if hlt : lam < 1 then subcritical_upper hlam hlt hA
      else supercritical_upper (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm) hA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hle tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact binomProb_mono fun G h => by nlinarith
    · filter_upwards with n; exact binomProb_le_one ..
  have hcomb : Tendsto (fun n : ℕ => 1 - ((1 - probability lam n (fun G =>
        (1 / rateI lam - ε) * Real.log n < (secondLargestComponentOrder G : ℝ))) +
      (1 - probability lam n (fun G =>
        (secondLargestComponentOrder G : ℝ) < (1 / rateI lam + ε) * Real.log n)))) atTop (𝓝 1) := by
    simpa only [sub_self, add_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hlo).add ((tendsto_const_nhds (x := (1 : ℝ))).sub hhi))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomb tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let P1 : SimpleGraph (Fin n) → Prop := fun G => (1 / rateI lam - ε) * Real.log n < (secondLargestComponentOrder G : ℝ)
    let P2 : SimpleGraph (Fin n) → Prop := fun G => (secondLargestComponentOrder G : ℝ) < (1 / rateI lam + ε) * Real.log n
    have hcompl1 := binomProb_compl n (edgeProbability lam n) P1
    have hcompl2 := binomProb_compl n (edgeProbability lam n) P2
    have hcompl_and := binomProb_compl n (edgeProbability lam n) (fun G => P1 G ∧ P2 G)
    have hunion : binomProb n (edgeProbability lam n) (fun G => ¬ (P1 G ∧ P2 G)) ≤
        binomProb n (edgeProbability lam n) (fun G => ¬ P1 G) +
        binomProb n (edgeProbability lam n) (fun G => ¬ P2 G) :=
      (binomProb_mono fun G h => not_and_or.mp h).trans (binomProb_union_le ..)
    have hsub : binomProb n (edgeProbability lam n) (fun G => P1 G ∧ P2 G) ≤
        probability lam n (fun G =>
          |(secondLargestComponentOrder G : ℝ) / Real.log n - 1 / (lam - 1 - Real.log lam)| < ε) :=
      binomProb_mono fun G ⟨h1, h2⟩ => by
        change |(secondLargestComponentOrder G : ℝ) / Real.log n - 1 / rateI lam| < ε
        rw [abs_lt]
        exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hlog]; linarith,
               by rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog]; linarith⟩
    change _ ≤ _ at hsub
    have h1 : binomProb n (edgeProbability lam n) P1 = probability lam n P1 := rfl
    have h2 : binomProb n (edgeProbability lam n) P2 = probability lam n P2 := rfl
    linarith
  · filter_upwards with n; exact binomProb_le_one ..

end JSP000613
