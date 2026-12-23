module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

@[expose] public section

open MeasureTheory Finset
open scoped Topology unitInterval BigOperators

namespace JSP000613

/-- The edge probability `1/n`, with zero at `n = 0`. -/
noncomputable def criticalEdgeProbability (n : ℕ) : unitInterval :=
  if hn : n = 0 then 0 else
    ⟨(1 : ℝ) / n, unitInterval.div_mem (by positivity) (Nat.cast_nonneg n)
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn))⟩

/-- The independent-edge random graph `G(n, 1/n)`. -/
noncomputable def criticalRandomGraph (n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.binomialRandom (Fin n) (criticalEdgeProbability n)

/-- The multiset of component sizes, retaining repetitions. -/
noncomputable def componentOrders {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Multiset ℕ := by
  classical
  exact (Finset.univ : Finset G.ConnectedComponent).val.map fun C ↦ C.supp.ncard

/-- Component sizes listed in decreasing order. -/
noncomputable def rankedComponentOrders {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : List ℕ :=
  (componentOrders G).sort (· ≥ ·)

/-- The second-largest component size, or zero if fewer than two components exist. -/
noncomputable def secondLargestComponentOrder {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  (rankedComponentOrders G).getD 1 0

/-- The probability of an event in `G(n, 1/n)`. -/
noncomputable def criticalProbability (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (criticalRandomGraph n).real {G | P G}

/-- The edge probability `λ/n`, clipped to `[0, 1]` at small indices. -/
noncomputable def edgeProbability (lam : ℝ) (n : ℕ) : unitInterval :=
  ⟨max 0 (min 1 (lam / n)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

/-- The independent-edge random graph with clipped edge probability `λ/n`. -/
noncomputable def randomGraph (lam : ℝ) (n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.binomialRandom (Fin n) (edgeProbability lam n)

/-- The probability of an event in the model with parameter `λ`. -/
noncomputable def probability (lam : ℝ) (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (randomGraph lam n).real {G | P G}

/-- Generic real probability of an event in `G(Fin n, p)`. -/
noncomputable def binomProb (n : ℕ) (p : unitInterval)
    (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (SimpleGraph.binomialRandom (Fin n) p).real {G | P G}

/-- All unordered pairs of distinct vertices in `Fin n`. -/
noncomputable def allPairs (n : ℕ) : Finset (Sym2 (Fin n)) := by
  classical
  exact Finset.univ.filter (fun e : Sym2 (Fin n) => ¬ e.IsDiag)

lemma mem_allPairs {n : ℕ} {e : Sym2 (Fin n)} : e ∈ allPairs n ↔ ¬ e.IsDiag := by
  classical
  simp [allPairs]

lemma card_allPairs (n : ℕ) : (allPairs n).card = n.choose 2 := by
  classical
  have h2 := Sym2.card_diagSet_compl (α := Fin n)
  rw [Fintype.card_fin] at h2
  rw [← h2, ← Fintype.card_coe (allPairs n)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => by simp [allPairs, Sym2.diagSet])

/-- Weight of a single graph `G` under `G(Fin n, p)`. -/
noncomputable def graphWeight (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) : ℝ :=
  (p : ℝ) ^ G.edgeSet.ncard * (1 - (p : ℝ)) ^ (n.choose 2 - G.edgeSet.ncard)

lemma graphWeight_nonneg (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) :
    0 ≤ graphWeight n p G := by
  unfold graphWeight
  exact mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)

lemma binomialRandom_real_singleton (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G} = graphWeight n p G := by
  rw [measureReal_def, SimpleGraph.binomialRandom_singleton]
  simp [graphWeight, Nat.card_eq_fintype_card, Fintype.card_fin, unitInterval.coe_symm_eq]

private lemma measurableSet_singleton_graph {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
  have heq : ({G} : Set (SimpleGraph (Fin n))) =
      ⋂ e : Sym2 (Fin n), {H : SimpleGraph (Fin n) | (e ∈ H.edgeSet) = (e ∈ G.edgeSet)} := by
    ext H; simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl; intro e; rfl
    · intro h; ext u v; have := h s(u, v); simpa [SimpleGraph.mem_edgeSet] using this
  rw [heq]
  refine MeasurableSet.iInter fun e => ?_
  have hm : Measurable (fun H : SimpleGraph (Fin n) => e ∈ H.edgeSet) := by
    exact (measurable_set_iff.mp (SimpleGraph.measurable_edgeSet (V := Fin n))) e
  exact hm (measurableSet_singleton (e ∈ G.edgeSet))

/-- Exact finite-sum formula for `binomProb`. -/
lemma binomProb_eq_sum (n : ℕ) (p : unitInterval) (P : SimpleGraph (Fin n) → Prop)
    [DecidablePred P] :
    binomProb n p P = ∑ G ∈ Finset.univ.filter P, graphWeight n p G := by
  classical
  unfold binomProb
  have hset : {G : SimpleGraph (Fin n) | P G} =
      ⋃ G ∈ (Finset.univ.filter P : Finset (SimpleGraph (Fin n))), ({G} : Set _) := by
    ext G; simp
  rw [hset, measureReal_biUnion_finset]
  · simp [binomialRandom_real_singleton]
  · intro x _ y _ hxy
    simp [Set.disjoint_singleton_left, hxy]
  · intro x _; exact measurableSet_singleton_graph x

lemma binomProb_eq_sum_indicator (n : ℕ) (p : unitInterval) (P : SimpleGraph (Fin n) → Prop) :
    binomProb n p P = ∑ G : SimpleGraph (Fin n),
      Set.indicator {G | P G} (graphWeight n p) G := by
  classical
  rw [binomProb_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases h : P G <;> simp [Set.indicator, h]

lemma sum_graphWeight_eq_one (n : ℕ) (p : unitInterval) :
    ∑ G : SimpleGraph (Fin n), graphWeight n p G = 1 := by
  have := binomProb_eq_sum n p (fun _ => True)
  simp [binomProb] at this
  exact this.symm

lemma binomProb_nonneg (n : ℕ) (p : unitInterval) (P : SimpleGraph (Fin n) → Prop) :
    0 ≤ binomProb n p P := by
  unfold binomProb; exact measureReal_nonneg

lemma binomProb_le_one (n : ℕ) (p : unitInterval) (P : SimpleGraph (Fin n) → Prop) :
    binomProb n p P ≤ 1 := by
  unfold binomProb
  simp

lemma binomProb_mono {n : ℕ} {p : unitInterval} {P Q : SimpleGraph (Fin n) → Prop}
    (h : ∀ G, P G → Q G) : binomProb n p P ≤ binomProb n p Q := by
  unfold binomProb
  exact measureReal_mono h

lemma binomProb_compl (n : ℕ) (p : unitInterval) (P : SimpleGraph (Fin n) → Prop) :
    binomProb n p (fun G => ¬ P G) = 1 - binomProb n p P := by
  classical
  have h1 := binomProb_eq_sum n p P
  have h2 := binomProb_eq_sum n p (fun G => ¬ P G)
  have ht := sum_graphWeight_eq_one n p
  have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (SimpleGraph (Fin n))) P
    (graphWeight n p)
  linarith

lemma binomProb_union_le (n : ℕ) (p : unitInterval)
    (P Q : SimpleGraph (Fin n) → Prop) :
    binomProb n p (fun G => P G ∨ Q G) ≤ binomProb n p P + binomProb n p Q := by
  classical
  unfold binomProb
  exact measureReal_union_le {G | P G} {G | Q G}

lemma binomProb_exists_le {ι : Type*} (n : ℕ) (p : unitInterval) (s : Finset ι)
    (P : ι → SimpleGraph (Fin n) → Prop) :
    binomProb n p (fun G => ∃ i ∈ s, P i G) ≤ ∑ i ∈ s, binomProb n p (P i) := by
  classical
  unfold binomProb
  have hset : {G : SimpleGraph (Fin n) | ∃ i ∈ s, P i G} = ⋃ i ∈ s, {G | P i G} := by
    ext G; simp
  rw [hset]
  exact measureReal_biUnion_finset_le s (fun i => {G | P i G})

/-- Edge finset using `Classical.decPred` to avoid instance mismatch. -/
noncomputable def edgesFinset {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical
  exact G.edgeSet.toFinset

lemma mem_edgesFinset {n : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ edgesFinset G ↔ e ∈ G.edgeSet := by
  classical
  simp [edgesFinset]

lemma card_edgesFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    (edgesFinset G).card = G.edgeSet.ncard := by
  classical
  unfold edgesFinset
  exact (Set.ncard_eq_toFinset_card' G.edgeSet).symm

lemma edgesFinset_subset_allPairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgesFinset G ⊆ allPairs n := fun _ he =>
  mem_allPairs.mpr (G.not_isDiag_of_mem_edgeSet (mem_edgesFinset.mp he))

lemma edgesFinset_fromEdgeSet {n : ℕ} (S : Finset (Sym2 (Fin n))) (hS : S ⊆ allPairs n) :
    edgesFinset (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) = S := by
  ext e
  rw [mem_edgesFinset, SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.diagSet, Set.mem_ofPred_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_allPairs.mp (hS h)⟩⟩

lemma edgesFinset_inj {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (h : edgesFinset G₁ = edgesFinset G₂) : G₁ = G₂ := by
  ext u v
  simpa [mem_edgesFinset, SimpleGraph.mem_edgeSet] using Finset.ext_iff.mp h s(u, v)

/-- Bijection between `SimpleGraph (Fin n)` and subsets of `allPairs n`. -/
noncomputable def graphEquivSubsets (n : ℕ) :
    SimpleGraph (Fin n) ≃ (allPairs n).powerset where
  toFun G := ⟨edgesFinset G, Finset.mem_powerset.mpr (edgesFinset_subset_allPairs G)⟩
  invFun s := SimpleGraph.fromEdgeSet (s.1 : Set (Sym2 (Fin n)))
  left_inv G := edgesFinset_inj (edgesFinset_fromEdgeSet (edgesFinset G) (edgesFinset_subset_allPairs G))
  right_inv s := Subtype.ext (edgesFinset_fromEdgeSet s.1 (Finset.mem_powerset.mp s.2))

/-- Cylinder probability: fixing `E_in` present and `E_out` absent (non-diag, disjoint). -/
lemma binomProb_cylinder (n : ℕ) (p : unitInterval)
    (E_in E_out : Finset (Sym2 (Fin n)))
    (hin : E_in ⊆ allPairs n) (hout : E_out ⊆ allPairs n)
    (hdisj : Disjoint E_in E_out) :
    binomProb n p (fun G => (∀ e ∈ E_in, e ∈ G.edgeSet) ∧ (∀ e ∈ E_out, e ∉ G.edgeSet)) =
      (p : ℝ) ^ E_in.card * (1 - (p : ℝ)) ^ E_out.card := by
  classical
  rw [binomProb_eq_sum]
  let R := allPairs n \ (E_in ∪ E_out)
  have hcard_all : E_in.card + E_out.card + R.card = n.choose 2 := by
    have hsub : E_in ∪ E_out ⊆ allPairs n := Finset.union_subset hin hout
    have h1 : (E_in ∪ E_out).card + R.card = (allPairs n).card := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      simpa [R, add_comm] using this
    rw [Finset.card_union_of_disjoint hdisj, card_allPairs] at h1
    exact h1
  have hsum :
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          (∀ e ∈ E_in, e ∈ G.edgeSet) ∧ (∀ e ∈ E_out, e ∉ G.edgeSet)),
        graphWeight n p G =
      ∑ T ∈ R.powerset,
        (p : ℝ) ^ (E_in.card + T.card) * (1 - (p : ℝ)) ^ (E_out.card + (R.card - T.card)) := by
    refine Finset.sum_bij
      (fun G _ => edgesFinset G \ E_in)
      (fun G hG => ?_)
      (fun G₁ hG₁ G₂ hG₂ heq => ?_)
      (fun T hT => ?_)
      (fun G hG => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
      rw [Finset.mem_powerset]
      intro e he
      rw [Finset.mem_sdiff] at he
      rw [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨edgesFinset_subset_allPairs G he.1, ?_⟩
      rintro (h1 | h2)
      · exact he.2 h1
      · exact hG.2 e h2 (mem_edgesFinset.mp he.1)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG₁ hG₂
      have h1 : edgesFinset G₁ = E_in ∪ (edgesFinset G₁ \ E_in) := by
        ext e; simp only [Finset.mem_union, Finset.mem_sdiff, mem_edgesFinset]
        exact ⟨fun h => by by_cases he : e ∈ E_in <;> simp [h, he],
               fun h => h.elim (hG₁.1 e) (fun x => x.1)⟩
      have h2 : edgesFinset G₂ = E_in ∪ (edgesFinset G₂ \ E_in) := by
        ext e; simp only [Finset.mem_union, Finset.mem_sdiff, mem_edgesFinset]
        exact ⟨fun h => by by_cases he : e ∈ E_in <;> simp [h, he],
               fun h => h.elim (hG₂.1 e) (fun x => x.1)⟩
      exact edgesFinset_inj (by rw [h1, h2, heq])
    · rw [Finset.mem_powerset] at hT
      let G := SimpleGraph.fromEdgeSet ((E_in ∪ T : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
      have hsub : E_in ∪ T ⊆ allPairs n := Finset.union_subset hin (hT.trans Finset.sdiff_subset)
      have hG_edges : edgesFinset G = E_in ∪ T := edgesFinset_fromEdgeSet _ hsub
      refine ⟨G, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun e he => mem_edgesFinset.mp (hG_edges.symm ▸ Finset.mem_union_left T he),
          fun e he hmem => ?_⟩
        rcases Finset.mem_union.mp (hG_edges ▸ mem_edgesFinset.mpr hmem) with h1 | h2
        · exact Finset.disjoint_left.mp hdisj h1 he
        · exact (Finset.mem_sdiff.mp (hT h2)).2 (Finset.mem_union_right E_in he)
      · rw [hG_edges]; ext e
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hn⟩ => h.elim (fun x => (hn x).elim) id,
          fun h2 => ⟨Or.inr h2, fun h1 => (Finset.mem_sdiff.mp (hT h2)).2 (Finset.mem_union_left E_out h1)⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
      unfold graphWeight
      have he_sub : E_in ⊆ edgesFinset G := fun e he => mem_edgesFinset.mpr (hG.1 e he)
      have hcard_e : G.edgeSet.ncard = E_in.card + (edgesFinset G \ E_in).card := by
        rw [← card_edgesFinset G]
        have := Finset.card_sdiff_add_card_eq_card he_sub
        omega
      have hT_sub : edgesFinset G \ E_in ⊆ R := by
        intro e he
        rw [Finset.mem_sdiff] at he
        rw [Finset.mem_sdiff, Finset.mem_union]
        refine ⟨edgesFinset_subset_allPairs G he.1, ?_⟩
        rintro (h1 | h2)
        · exact he.2 h1
        · exact hG.2 e h2 (mem_edgesFinset.mp he.1)
      have hle : (edgesFinset G \ E_in).card ≤ R.card := Finset.card_le_card hT_sub
      rw [hcard_e, show n.choose 2 - (E_in.card + (edgesFinset G \ E_in).card) =
          E_out.card + (R.card - (edgesFinset G \ E_in).card) by omega]
  rw [hsum]
  have hfact :
      ∑ T ∈ R.powerset,
        (p : ℝ) ^ (E_in.card + T.card) * (1 - (p : ℝ)) ^ (E_out.card + (R.card - T.card)) =
      (p : ℝ) ^ E_in.card * (1 - (p : ℝ)) ^ E_out.card *
        ∑ T ∈ R.powerset, (p : ℝ) ^ T.card * (1 - (p : ℝ)) ^ (R.card - T.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [pow_add, pow_add]; ring
  rw [hfact]
  have hbin := Finset.sum_pow_mul_eq_add_pow (p : ℝ) (1 - (p : ℝ)) R
  rw [show (p : ℝ) + (1 - (p : ℝ)) = 1 by ring, one_pow] at hbin
  rw [hbin, mul_one]

/-- Exact subset probability `P(E_in ⊆ E(G)) = p ^ |E_in|`. -/
lemma binomProb_superset (n : ℕ) (p : unitInterval) (E_in : Finset (Sym2 (Fin n)))
    (hin : E_in ⊆ allPairs n) :
    binomProb n p (fun G => ∀ e ∈ E_in, e ∈ G.edgeSet) = (p : ℝ) ^ E_in.card := by
  have := binomProb_cylinder n p E_in ∅ hin (Finset.empty_subset _) (Finset.disjoint_empty_right _)
  simpa using this

/-- Exact sprinkling identity: if `p = p₁ + p₂ - p₁ p₂`, then `G(n, p) = G(n, p₁) ⊔ G(n, p₂)`. -/
lemma binomProb_sprinkle (n : ℕ) (p₁ p₂ p : unitInterval)
    (hp : (p : ℝ) = (p₁ : ℝ) + (p₂ : ℝ) - (p₁ : ℝ) * (p₂ : ℝ))
    (P : SimpleGraph (Fin n) → Prop) :
    binomProb n p P =
      ∑ G₁ : SimpleGraph (Fin n), graphWeight n p₁ G₁ *
        binomProb n p₂ (fun G₂ => P (G₁ ⊔ G₂)) := by
  classical
  have hprob :
      ∀ G : SimpleGraph (Fin n),
        graphWeight n p G =
          ∑ G₁ : SimpleGraph (Fin n), ∑ G₂ : SimpleGraph (Fin n),
            if G₁ ⊔ G₂ = G then graphWeight n p₁ G₁ * graphWeight n p₂ G₂ else 0 := by
    intro G
    let S := edgesFinset G
    have hS : S ⊆ allPairs n := edgesFinset_subset_allPairs G
    have hsup_eq : ∀ G₁ G₂ : SimpleGraph (Fin n),
        G₁ ⊔ G₂ = G ↔ edgesFinset G₁ ∪ edgesFinset G₂ = S := by
      intro G₁ G₂
      constructor
      · intro h; subst h; ext e; simp [S, mem_edgesFinset, SimpleGraph.edgeSet_sup]
      · intro h; apply edgesFinset_inj
        change edgesFinset (G₁ ⊔ G₂) = S
        rw [← h]; ext e; simp [mem_edgesFinset, SimpleGraph.edgeSet_sup]
    have hbi :
        ∑ G₁ : SimpleGraph (Fin n), ∑ G₂ : SimpleGraph (Fin n),
          (if G₁ ⊔ G₂ = G then graphWeight n p₁ G₁ * graphWeight n p₂ G₂ else 0) =
        ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
          if A ∪ B = S then
            ((p₁ : ℝ) ^ A.card * (1 - (p₁ : ℝ)) ^ (n.choose 2 - A.card)) *
            ((p₂ : ℝ) ^ B.card * (1 - (p₂ : ℝ)) ^ (n.choose 2 - B.card))
          else 0 := by
      let f : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → ℝ := fun A B =>
        if A ∪ B = S then
          ((p₁ : ℝ) ^ A.card * (1 - (p₁ : ℝ)) ^ (n.choose 2 - A.card)) *
          ((p₂ : ℝ) ^ B.card * (1 - (p₂ : ℝ)) ^ (n.choose 2 - B.card))
        else 0
      trans ∑ A ∈ (allPairs n).powerset, ∑ B ∈ (allPairs n).powerset, f A B
      · rw [← Finset.sum_coe_sort (allPairs n).powerset]
        refine Fintype.sum_equiv (graphEquivSubsets n) _ _ fun G₁ => ?_
        rw [← Finset.sum_coe_sort (allPairs n).powerset]
        refine Fintype.sum_equiv (graphEquivSubsets n) _ _ fun G₂ => ?_
        simp only [f, graphEquivSubsets, Equiv.coe_fn_mk, hsup_eq, graphWeight, ← card_edgesFinset]
      · symm
        refine (Finset.sum_subset (Finset.powerset_mono.mpr hS) fun A _ hA =>
          Finset.sum_eq_zero fun B _ => ?_).trans ?_
        · exact ite_eq_right fun hu : A ∪ B = S => hA (Finset.mem_powerset.mpr (hu ▸ Finset.subset_union_left))
        · refine Finset.sum_congr rfl fun A _ => ?_
          refine Finset.sum_subset (Finset.powerset_mono.mpr hS) fun B _ hB => ?_
          exact ite_eq_right fun hu : A ∪ B = S => hB (Finset.mem_powerset.mpr (hu ▸ Finset.subset_union_right))
    rw [hbi]
    have hinner : ∀ A ∈ S.powerset,
        ∑ B ∈ S.powerset, (if A ∪ B = S then
          ((p₁ : ℝ) ^ A.card * (1 - (p₁ : ℝ)) ^ (n.choose 2 - A.card)) *
          ((p₂ : ℝ) ^ B.card * (1 - (p₂ : ℝ)) ^ (n.choose 2 - B.card)) else 0) =
        (p₁ : ℝ) ^ A.card * (1 - (p₁ : ℝ)) ^ (S.card - A.card) *
        (p₂ : ℝ) ^ (S.card - A.card) *
        ((1 - (p₁ : ℝ)) * (1 - (p₂ : ℝ))) ^ (n.choose 2 - S.card) := by
      intro A hA
      have hAS : A ⊆ S := Finset.mem_powerset.mp hA
      have hScard : S.card ≤ n.choose 2 := by
        rw [← card_allPairs n]; exact Finset.card_le_card hS
      have hAcard : A.card ≤ S.card := Finset.card_le_card hAS
      rw [← Finset.sum_filter]
      have hsumC :
          ∑ B ∈ S.powerset.filter (fun B => A ∪ B = S),
            ((p₁ : ℝ) ^ A.card * (1 - (p₁ : ℝ)) ^ (n.choose 2 - A.card)) *
            ((p₂ : ℝ) ^ B.card * (1 - (p₂ : ℝ)) ^ (n.choose 2 - B.card)) =
          ∑ C ∈ A.powerset,
            ((p₁ : ℝ) ^ A.card * (1 - (p₁ : ℝ)) ^ (n.choose 2 - A.card)) *
            ((p₂ : ℝ) ^ ((S.card - A.card) + C.card) *
              (1 - (p₂ : ℝ)) ^ ((n.choose 2 - S.card) + (A.card - C.card))) := by
        refine Finset.sum_bij (fun B _ => B ∩ A) ?_ ?_ ?_ ?_
        · intro B _; exact Finset.mem_powerset.mpr Finset.inter_subset_right
        · intro B₁ hB₁ B₂ hB₂ heq
          simp only [Finset.mem_filter, Finset.mem_powerset] at hB₁ hB₂
          ext e
          by_cases heA : e ∈ A
          · have := Finset.ext_iff.mp heq e; simpa [heA] using this
          · have h1 : e ∈ B₁ ↔ e ∈ S := by
              have := Finset.ext_iff.mp hB₁.2 e; simpa [heA] using this
            have h2 : e ∈ B₂ ↔ e ∈ S := by
              have := Finset.ext_iff.mp hB₂.2 e; simpa [heA] using this
            rw [h1, h2]
        · intro C hC
          have hCA : C ⊆ A := Finset.mem_powerset.mp hC
          refine ⟨(S \ A) ∪ C, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.union_subset Finset.sdiff_subset (hCA.trans hAS), ?_⟩
            ext e; simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (h1 | h2 | h3)
              · exact hAS h1
              · exact h2.1
              · exact hAS (hCA h3)
            · intro h; by_cases heA : e ∈ A <;> simp [h, heA]
          · ext e; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun x => (x.2 h2).elim) id, fun h => ⟨Or.inr h, hCA h⟩⟩
        · intro B hB
          simp only [Finset.mem_filter, Finset.mem_powerset] at hB
          have hBsplit : B = (S \ A) ∪ (B ∩ A) := by
            ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            constructor
            · intro he; by_cases heA : e ∈ A
              · exact Or.inr ⟨he, heA⟩
              · exact Or.inl ⟨hB.1 he, heA⟩
            · rintro (⟨heS, heA⟩ | ⟨heB, _⟩)
              · exact (by simpa [heA] using (Finset.ext_iff.mp hB.2 e).mpr heS)
              · exact heB
          have hd : Disjoint (S \ A) (B ∩ A) :=
            Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
          have hBcard : B.card = (S.card - A.card) + (B ∩ A).card := by
            conv_lhs => rw [hBsplit]
            rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hAS]
          have hCcard : (B ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
          rw [hBcard, show n.choose 2 - ((S.card - A.card) + (B ∩ A).card) =
              (n.choose 2 - S.card) + (A.card - (B ∩ A).card) by omega]
      rw [hsumC]
      have hfactor :
          ∑ C ∈ A.powerset,
            ((p₁ : ℝ) ^ A.card * (1 - (p₁ : ℝ)) ^ (n.choose 2 - A.card)) *
            ((p₂ : ℝ) ^ ((S.card - A.card) + C.card) *
              (1 - (p₂ : ℝ)) ^ ((n.choose 2 - S.card) + (A.card - C.card))) =
          (p₁ : ℝ) ^ A.card * (1 - (p₁ : ℝ)) ^ (S.card - A.card) *
          (p₂ : ℝ) ^ (S.card - A.card) *
          ((1 - (p₁ : ℝ)) * (1 - (p₂ : ℝ))) ^ (n.choose 2 - S.card) *
          ∑ C ∈ A.powerset, (p₂ : ℝ) ^ C.card * (1 - (p₂ : ℝ)) ^ (A.card - C.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [show n.choose 2 - A.card = (S.card - A.card) + (n.choose 2 - S.card) by omega,
            pow_add, pow_add, pow_add, mul_pow]
        ring
      rw [hfactor]
      have hbin := Finset.sum_pow_mul_eq_add_pow (p₂ : ℝ) (1 - (p₂ : ℝ)) A
      rw [show (p₂ : ℝ) + (1 - (p₂ : ℝ)) = 1 by ring, one_pow] at hbin
      rw [hbin, mul_one]
    rw [Finset.sum_congr rfl hinner]
    have hfactor2 :
        ∑ A ∈ S.powerset,
          (p₁ : ℝ) ^ A.card * (1 - (p₁ : ℝ)) ^ (S.card - A.card) *
          (p₂ : ℝ) ^ (S.card - A.card) *
          ((1 - (p₁ : ℝ)) * (1 - (p₂ : ℝ))) ^ (n.choose 2 - S.card) =
        (∑ A ∈ S.powerset, (p₁ : ℝ) ^ A.card * ((1 - (p₁ : ℝ)) * (p₂ : ℝ)) ^ (S.card - A.card)) *
          ((1 - (p₁ : ℝ)) * (1 - (p₂ : ℝ))) ^ (n.choose 2 - S.card) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [mul_pow (1 - (p₁ : ℝ)) (p₂ : ℝ)]; ring
    rw [hfactor2]
    have hbin2 := Finset.sum_pow_mul_eq_add_pow (p₁ : ℝ) ((1 - (p₁ : ℝ)) * (p₂ : ℝ)) S
    rw [hbin2, show (p₁ : ℝ) + (1 - (p₁ : ℝ)) * (p₂ : ℝ) = (p : ℝ) by linarith,
        show (1 - (p₁ : ℝ)) * (1 - (p₂ : ℝ)) = 1 - (p : ℝ) by linarith]
    unfold graphWeight
    rw [show G.edgeSet.ncard = S.card from (card_edgesFinset G).symm]
  rw [binomProb_eq_sum_indicator]
  simp_rw [binomProb_eq_sum_indicator, Finset.mul_sum]
  calc ∑ G : SimpleGraph (Fin n), Set.indicator {G | P G} (graphWeight n p) G
      = ∑ G : SimpleGraph (Fin n), ∑ G₁ : SimpleGraph (Fin n), ∑ G₂ : SimpleGraph (Fin n),
          if G₁ ⊔ G₂ = G then
            graphWeight n p₁ G₁ * Set.indicator {G₂ | P (G₁ ⊔ G₂)} (graphWeight n p₂) G₂
          else 0 := by
        refine Fintype.sum_congr _ _ fun G => ?_
        by_cases hP : P G
        · simp only [Set.indicator_of_mem (show G ∈ {G | P G} from hP)]
          rw [hprob G]
          refine Fintype.sum_congr _ _ fun G₁ => Fintype.sum_congr _ _ fun G₂ => ?_
          split_ifs with heq
          · subst heq; simp [Set.indicator_of_mem (show G₂ ∈ {G₂ | P (G₁ ⊔ G₂)} from hP)]
          · rfl
        · simp only [Set.indicator_of_notMem (show G ∉ {G | P G} from hP)]
          symm
          refine Finset.sum_eq_zero fun G₁ _ => Finset.sum_eq_zero fun G₂ _ => ?_
          split_ifs with heq
          · subst heq; simp [Set.indicator_of_notMem (show G₂ ∉ {G₂ | P (G₁ ⊔ G₂)} from hP)]
          · rfl
    _ = ∑ G₁ : SimpleGraph (Fin n), ∑ G₂ : SimpleGraph (Fin n),
          ∑ G : SimpleGraph (Fin n),
            if G₁ ⊔ G₂ = G then
              graphWeight n p₁ G₁ * Set.indicator {G₂ | P (G₁ ⊔ G₂)} (graphWeight n p₂) G₂
            else 0 := by
        rw [Finset.sum_comm]
        refine Fintype.sum_congr _ _ fun G₁ => Finset.sum_comm
    _ = ∑ G₁ : SimpleGraph (Fin n), ∑ G₂ : SimpleGraph (Fin n),
          graphWeight n p₁ G₁ * Set.indicator {G₂ | P (G₁ ⊔ G₂)} (graphWeight n p₂) G₂ := by
        refine Fintype.sum_congr _ _ fun G₁ => Fintype.sum_congr _ _ fun G₂ => by simp

/-- Helper: `L.getD 1 0 = b` on `a :: b :: rest`. -/
private lemma list_getD_one_cons_cons {a b : ℕ} {rest : List ℕ} :
    (a :: b :: rest).getD 1 0 = b := rfl

/-- Existence of two distinct connected components of size at least `k` implies `L₂ ≥ k`. -/
lemma le_secondLargestComponentOrder_of_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (C₁ C₂ : G.ConnectedComponent)
    (hne : C₁ ≠ C₂) (h1 : k ≤ C₁.supp.ncard) (h2 : k ≤ C₂.supp.ncard) :
    k ≤ secondLargestComponentOrder G := by
  classical
  have hmem : Multiset.ofList [C₁.supp.ncard, C₂.supp.ncard] ≤ componentOrders G := by
    unfold componentOrders
    have hval : ({C₁, C₂} : Finset G.ConnectedComponent).val = Multiset.ofList [C₁, C₂] := by
      rw [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hne)]; rfl
    have hsub : Multiset.map (fun C : G.ConnectedComponent => C.supp.ncard)
        ({C₁, C₂} : Finset G.ConnectedComponent).val ≤
        Multiset.map (fun C : G.ConnectedComponent => C.supp.ncard) Finset.univ.val :=
      Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ _))
    simpa [hval] using hsub
  have hperm : (rankedComponentOrders G).Perm (componentOrders G).toList := by
    have hcoe : Multiset.ofList (rankedComponentOrders G) = componentOrders G := by
      simp [rankedComponentOrders]
    have := congrArg Multiset.toList hcoe
    exact Multiset.coe_eq_coe.mp (by rw [Multiset.coe_toList, hcoe])
  have hsorted : (rankedComponentOrders G).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort (componentOrders G) (· ≥ ·)
  have hlen : 2 ≤ (rankedComponentOrders G).length := by
    have hcard : 2 ≤ (componentOrders G).card := by
      have := Multiset.card_le_card hmem; simpa using this
    rw [hperm.length_eq, Multiset.length_toList]; exact hcard
  have hcount : 2 ≤ ((rankedComponentOrders G).filter (fun x => decide (k ≤ x))).length := by
    have hfilt := Multiset.filter_le_filter (fun x => k ≤ x) hmem
    have hc := Multiset.card_le_card hfilt
    have hleft : (Multiset.filter (fun x => k ≤ x) (Multiset.ofList [C₁.supp.ncard, C₂.supp.ncard])).card = 2 := by
      rw [Multiset.filter_coe, Multiset.coe_card, List.filter_cons, List.filter_cons,
        List.filter_nil, ite_eq_left (decide_eq_true h1), ite_eq_left (decide_eq_true h2)]
      rfl
    rw [hleft] at hc
    have hEq : (Multiset.filter (fun x => k ≤ x) (componentOrders G)).card =
        ((rankedComponentOrders G).filter (fun x => decide (k ≤ x))).length := by
      have hcoe : Multiset.ofList (rankedComponentOrders G) = componentOrders G := by
        simp [rankedComponentOrders]
      rw [← hcoe]; simp [Multiset.filter_coe]
    omega
  unfold secondLargestComponentOrder
  cases hL : rankedComponentOrders G with
  | nil => simp [hL] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [hL] at hlen
    | cons b tail =>
      rw [hL] at hsorted hcount
      rw [list_getD_one_cons_cons]
      by_contra hlt
      have hb : decide (k ≤ b) = false := decide_eq_false hlt
      have htail : ∀ x ∈ tail, ¬ (k ≤ x) := by
        intro x hx
        have hbx : b ≥ x := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 x hx
        omega
      have hfr : tail.filter (fun x => decide (k ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simpa using htail x hx
      simp [List.filter_cons, hb, hfr] at hcount
      by_cases ha : k ≤ a <;> simp [ha] at hcount

/-- If at most one connected component has size `> k`, then `L₂ ≤ k`. -/
lemma secondLargestComponentOrder_le_of_atMostOne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ)
    (h : ∀ C₁ C₂ : G.ConnectedComponent, k < C₁.supp.ncard → k < C₂.supp.ncard → C₁ = C₂) :
    secondLargestComponentOrder G ≤ k := by
  classical
  have hsorted : (rankedComponentOrders G).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort (componentOrders G) (· ≥ ·)
  unfold secondLargestComponentOrder
  cases hL : rankedComponentOrders G with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [hL] at hsorted
      rw [list_getD_one_cons_cons]
      by_contra hgt
      have hb : k < b := Nat.lt_of_not_ge hgt
      have ha : k < a := by
        have hab : a ≥ b := (List.pairwise_cons.mp hsorted).1 b (List.mem_cons_self ..)
        omega
      have hcount_ge : 2 ≤ ((rankedComponentOrders G).filter (fun x => decide (k < x))).length := by
        rw [hL]; simp [ha, hb]
      have hEq : ((rankedComponentOrders G).filter (fun x => decide (k < x))).length =
          ((componentOrders G).filter (fun x => k < x)).card := by
        have hcoe : Multiset.ofList (rankedComponentOrders G) = componentOrders G := by
          simp [rankedComponentOrders]
        rw [← hcoe]; simp [Multiset.filter_coe]
      have hcount_le : ((componentOrders G).filter (fun x => k < x)).card ≤ 1 := by
        unfold componentOrders
        rw [Multiset.filter_map, Multiset.card_map]
        have hsub : ((Finset.univ : Finset G.ConnectedComponent).filter (fun C => k < C.supp.ncard)).card ≤ 1 :=
          Finset.card_le_one.mpr fun C₁ h₁ C₂ h₂ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            exact h C₁ C₂ h₁ h₂
        exact hsub
      omega

/-- `L₂ > k` implies there exist two distinct components of size `> k`. -/
lemma exists_two_gt_of_lt_secondLargest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : k < secondLargestComponentOrder G) :
    ∃ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂ ∧ k < C₁.supp.ncard ∧ k < C₂.supp.ncard := by
  by_contra h
  push Not at h
  have hle := secondLargestComponentOrder_le_of_atMostOne G k (fun C₁ C₂ h1 h2 => by
    by_contra hne; exact (not_lt_of_ge (h C₁ C₂ hne h1)) h2)
  omega

/-- Every component size is at most `|V|`, and the sum of component sizes is `|V|`. -/
lemma sum_component_ncard {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∑ C : G.ConnectedComponent, C.supp.ncard = Fintype.card V := by
  classical
  have := Finset.card_eq_sum_card_fiberwise
    (f := G.connectedComponentMk) (s := Finset.univ) (t := Finset.univ) (by intro v _; simp)
  rw [← Finset.card_univ, this]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← Set.ncard_coe_finset]
  congr 1; ext v
  simp [SimpleGraph.ConnectedComponent.mem_supp_iff]

/-- If there is no component of size in `(k, n/2]`, then `L₂ ≤ k`. -/
lemma secondLargestComponentOrder_le_of_no_mid {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (hno : ∀ C : G.ConnectedComponent, ¬ (k < C.supp.ncard ∧ 2 * C.supp.ncard ≤ n)) :
    secondLargestComponentOrder G ≤ k := by
  classical
  refine secondLargestComponentOrder_le_of_atMostOne G k fun C₁ C₂ h1 h2 => ?_
  by_contra hne
  have hm1 : n < 2 * C₁.supp.ncard := by
    by_contra hle; exact hno C₁ ⟨h1, Nat.le_of_not_lt hle⟩
  have hm2 : n < 2 * C₂.supp.ncard := by
    by_contra hle; exact hno C₂ ⟨h2, Nat.le_of_not_lt hle⟩
  have hsum : C₁.supp.ncard + C₂.supp.ncard ≤ Fintype.card (Fin n) := by
    have := Finset.sum_le_sum_of_subset
      (f := fun C : G.ConnectedComponent => C.supp.ncard)
      (Finset.subset_univ ({C₁, C₂} : Finset G.ConnectedComponent))
    rw [Finset.sum_pair hne, sum_component_ncard] at this
    exact this
  rw [Fintype.card_fin] at hsum
  omega

end JSP000613
