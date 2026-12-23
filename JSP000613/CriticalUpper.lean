module

public import JSP000613.Model
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open Finset Real
open scoped BigOperators

namespace JSP000613

/-! ### Finite expectation and exact Binomial(m, p) moments -/

/-- Finite expectation under `G(Fin n, p)`. -/
noncomputable def binomExp (n : ℕ) (p : unitInterval) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), graphWeight n p G * f G

lemma binomExp_nonneg {n : ℕ} {p : unitInterval} {f : SimpleGraph (Fin n) → ℝ}
    (hf : ∀ G, 0 ≤ f G) : 0 ≤ binomExp n p f :=
  Finset.sum_nonneg fun G _ => mul_nonneg (graphWeight_nonneg n p G) (hf G)

lemma binomExp_mono {n : ℕ} {p : unitInterval} {f g : SimpleGraph (Fin n) → ℝ}
    (h : ∀ G, f G ≤ g G) : binomExp n p f ≤ binomExp n p g :=
  Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (h G) (graphWeight_nonneg n p G)

lemma binomExp_add {n : ℕ} {p : unitInterval} (f g : SimpleGraph (Fin n) → ℝ) :
    binomExp n p f + binomExp n p g = binomExp n p (fun G => f G + g G) := by
  unfold binomExp; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun G _ => (mul_add ..).symm

lemma binomExp_sub {n : ℕ} {p : unitInterval} (f g : SimpleGraph (Fin n) → ℝ) :
    binomExp n p f - binomExp n p g = binomExp n p (fun G => f G - g G) := by
  unfold binomExp; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun G _ => (mul_sub ..).symm

lemma binomExp_congr {n : ℕ} {p : unitInterval} {f g : SimpleGraph (Fin n) → ℝ}
    (h : ∀ G, f G = g G) : binomExp n p f = binomExp n p g := by
  unfold binomExp; exact Finset.sum_congr rfl fun G _ => congrArg (graphWeight n p G * ·) (h G)

lemma binomExp_const (n : ℕ) (p : unitInterval) (c : ℝ) :
    binomExp n p (fun _ => c) = c := by
  unfold binomExp
  rw [← Finset.sum_mul, sum_graphWeight_eq_one, one_mul]

lemma binomExp_indicator (n : ℕ) (p : unitInterval) (P : SimpleGraph (Fin n) → Prop) :
    binomExp n p (fun G => @ite ℝ (P G) (Classical.propDecidable _) 1 0) = binomProb n p P := by
  classical
  rw [binomProb_eq_sum]
  unfold binomExp
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases hG : P G <;> simp [hG]

lemma markov_binom {n : ℕ} {p : unitInterval} {f : SimpleGraph (Fin n) → ℝ} {a : ℝ}
    (ha : 0 < a) (hf : ∀ G, 0 ≤ f G) :
    binomProb n p (fun G => a ≤ f G) ≤ binomExp n p f / a := by
  rw [le_div_iff₀ ha, ← binomExp_indicator]
  have h1 : binomExp n p (fun G => @ite ℝ (a ≤ f G) (Classical.propDecidable _) 1 0) * a =
      binomExp n p (fun G => @ite ℝ (a ≤ f G) (Classical.propDecidable _) a 0) := by
    unfold binomExp; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases h : a ≤ f G <;> simp [h]
  rw [h1]
  exact binomExp_mono fun G => by
    by_cases h : a ≤ f G
    · simp [h]
    · simpa [h] using hf G

/-- Binomial(m, p) expectation of `g : ℕ → ℝ`. -/
noncomputable def binomMoment (m : ℕ) (p : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * g j

lemma binomMoment_const (m : ℕ) (p : ℝ) (c : ℝ) : binomMoment m p (fun _ => c) = c := by
  unfold binomMoment
  rw [← Finset.sum_mul]
  have := add_pow p (1 - p) m
  rw [show p + (1 - p) = 1 by ring, one_pow] at this
  have heq : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) = 1 := by
    convert this.symm using 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq, one_mul]

lemma binomMoment_id (m : ℕ) (p : ℝ) : binomMoment m p (fun j => (j : ℝ)) = m * p := by
  induction m with
  | zero => simp [binomMoment]
  | succ m _ =>
    unfold binomMoment
    have hsplit : ∑ j ∈ Finset.range (m + 2),
        ((m + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (m + 1 - j) * (j : ℝ) =
      ∑ j ∈ Finset.range (m + 1),
        ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) * ((j : ℝ) + 1) := by
      rw [Finset.sum_range_succ']
      simp [Nat.cast_add, Nat.cast_one]
    rw [hsplit]
    have hstep : ∀ j ∈ Finset.range (m + 1),
        ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) * ((j : ℝ) + 1) =
        ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
      intro j _
      have habs : ((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast (by
          have := Nat.add_one_mul_choose_eq m j
          linarith [this] : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j)
      calc ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) * ((j : ℝ) + 1)
          = (((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * (p * p ^ j * (1 - p) ^ (m - j)) := by
            rw [pow_succ]; ring
        _ = ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
            rw [habs]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    have h1 := binomMoment_const m p 1
    unfold binomMoment at h1
    simp only [mul_one] at h1
    rw [h1, mul_one]

lemma binomMoment_sq (m : ℕ) (p : ℝ) :
    binomMoment m p (fun j => (j : ℝ) ^ 2) = m * p * (1 - p) + (m * p) ^ 2 := by
  have hfall : binomMoment m p (fun j => (j : ℝ) * ((j : ℝ) - 1)) = (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 := by
    cases m with
    | zero => simp [binomMoment]
    | succ m =>
      cases m with
      | zero => simp [binomMoment, Finset.sum_range_succ]
      | succ m =>
        unfold binomMoment
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        have hstep : ∀ j ∈ Finset.range (m + 1),
            ((m + 2).choose (j + 2) : ℝ) * p ^ (j + 2) * (1 - p) ^ (m + 2 - (j + 2)) *
              ((j + 2 : ℕ) * ((j + 2 : ℕ) - 1 : ℝ)) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * p ^ 2 *
              ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
          intro j _
          have h1 : (m + 2).choose (j + 2) * (j + 2) = (m + 2) * (m + 1).choose (j + 1) := by
            have := Nat.add_one_mul_choose_eq (m + 1) (j + 1); linarith
          have h2 : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j := by
            have := Nat.add_one_mul_choose_eq m j; linarith
          have habs : ((m + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
              ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
            exact_mod_cast (by
              calc (m + 2).choose (j + 2) * (j + 2) * (j + 1)
                  = (m + 2) * ((m + 1).choose (j + 1) * (j + 1)) := by rw [h1]; ring
                _ = (m + 2) * (m + 1) * m.choose j := by rw [h2]; ring)
          have hsub : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hsub, show m + 2 - (j + 2) = m - j by omega, pow_add]
          calc ((m + 2).choose (j + 2) : ℝ) * (p ^ j * p ^ 2) * (1 - p) ^ (m - j) *
                (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))
              = (((m + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
                (p ^ 2 * (p ^ j * (1 - p) ^ (m - j))) := by ring
            _ = _ := by rw [habs]; ring
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
        have h1 := binomMoment_const m p 1
        unfold binomMoment at h1; simp only [mul_one] at h1
        rw [h1, mul_one]; push_cast; ring
  have hrel : binomMoment m p (fun j => (j : ℝ) ^ 2) =
      binomMoment m p (fun j => (j : ℝ) * ((j : ℝ) - 1)) + binomMoment m p (fun j => (j : ℝ)) := by
    unfold binomMoment; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrel, hfall, binomMoment_id]; ring

lemma binomMoment_exp (m : ℕ) (p θ : ℝ) :
    binomMoment m p (fun j => Real.exp (θ * j)) = (1 + p * (Real.exp θ - 1)) ^ m := by
  unfold binomMoment
  have := add_pow (p * Real.exp θ) (1 - p) m
  rw [show p * Real.exp θ + (1 - p) = 1 + p * (Real.exp θ - 1) by ring] at this
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [mul_pow, ← Real.exp_nat_mul, show (j : ℝ) * θ = θ * (j : ℝ) by ring]
  ring

lemma binomMoment_tail_le (m k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomMoment m p (fun j => if k ≤ j then (1 : ℝ) else 0) ≤
      ((m : ℝ) * p) ^ k / (k.factorial : ℝ) := by
  -- Simple bound: for each j ≥ k, C(m, j) p^j (1-p)^{m-j} ≤ C(m, k) p^k · C(m-k, j-k) p^{j-k} (1-p)^{(m-k)-(j-k)}
  unfold binomMoment
  by_cases hkm : m < k
  · have : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) *
        (if k ≤ j then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [Finset.mem_range] at hj; rw [ite_eq_right (by omega), mul_zero]
    rw [this]; positivity
  have hle : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) *
        (if k ≤ j then (1 : ℝ) else 0) ≤
      (m.choose k : ℝ) * p ^ k * ∑ r ∈ Finset.range (m - k + 1),
        ((m - k).choose r : ℝ) * p ^ r * (1 - p) ^ (m - k - r) := by
    rw [Finset.mul_sum]
    have hfilt : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) *
          (if k ≤ j then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.range (m - k + 1),
          (m.choose (k + r) : ℝ) * p ^ (k + r) * (1 - p) ^ (m - k - r) := by
      rw [Finset.sum_congr rfl (f := fun j => (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * (if k ≤ j then (1 : ℝ) else 0))
        (g := fun j => if k ≤ j then (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) else 0)
        (fun j _ => by split_ifs <;> ring)]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨k + r, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        rw [show k + (j - k) = j by omega, show m - k - (j - k) = m - j by omega]
    rw [hfilt]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hch : m.choose (k + r) ≤ m.choose k * (m - k).choose r := by
      have hid : m.choose (k + r) * (k + r).choose k = m.choose k * (m - k).choose r := by
        have := Nat.choose_mul (n := m) (k := k + r) (s := k)
        simpa [Nat.add_sub_cancel_left] using this
      have hpos : 1 ≤ (k + r).choose k := Nat.choose_pos (by omega)
      calc m.choose (k + r) = m.choose (k + r) * 1 := (mul_one _).symm
        _ ≤ m.choose (k + r) * (k + r).choose k := Nat.mul_le_mul_left _ hpos
        _ = m.choose k * (m - k).choose r := hid
    have hchR : (m.choose (k + r) : ℝ) ≤ (m.choose k : ℝ) * ((m - k).choose r : ℝ) := by
      exact_mod_cast hch
    rw [pow_add]
    have hnonneg : 0 ≤ p ^ k * p ^ r * (1 - p) ^ (m - k - r) := by
      have := sub_nonneg.mpr hp1; positivity
    calc (m.choose (k + r) : ℝ) * (p ^ k * p ^ r) * (1 - p) ^ (m - k - r)
        = (m.choose (k + r) : ℝ) * (p ^ k * p ^ r * (1 - p) ^ (m - k - r)) := by ring
      _ ≤ ((m.choose k : ℝ) * ((m - k).choose r : ℝ)) * (p ^ k * p ^ r * (1 - p) ^ (m - k - r)) :=
          mul_le_mul_of_nonneg_right hchR hnonneg
      _ = _ := by ring
  have h1 := binomMoment_const (m - k) p 1
  unfold binomMoment at h1; simp only [mul_one] at h1
  rw [h1, mul_one] at hle
  refine hle.trans ?_
  have hch_le : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    have := Nat.descFactorial_eq_factorial_mul_choose m k
    have hdesc : m.descFactorial k ≤ m ^ k := Nat.descFactorial_le_pow m k
    have hnat : m.choose k * k.factorial ≤ m ^ k := by linarith [this, hdesc]
    exact_mod_cast hnat
  calc (m.choose k : ℝ) * p ^ k
      ≤ ((m : ℝ) ^ k / (k.factorial : ℝ)) * p ^ k :=
        mul_le_mul_of_nonneg_right hch_le (pow_nonneg hp0 k)
    _ = ((m : ℝ) * p) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring

/-! ### Deterministic BFS exploration process on `SimpleGraph (Fin n)` -/

/-- State of BFS component exploration from a fixed root vertex. -/
structure BFSState (n : ℕ) where
  explored : Finset (Fin n)
  queue : List (Fin n)
  unexplored : Finset (Fin n)
  deriving DecidableEq

/-- Initial BFS state at `t = 0`. -/
def bfsInit {n : ℕ} (v : Fin n) : BFSState n :=
  { explored := ∅, queue := [v], unexplored := Finset.univ.erase v }

/-- One step of BFS: pop head `u` of queue, expose edges to `unexplored`. -/
noncomputable def bfsStep {n : ℕ} (G : SimpleGraph (Fin n)) (st : BFSState n) : BFSState n := by
  classical
  exact match st.queue with
  | [] => st
  | u :: rest =>
    let nbrs := (st.unexplored.filter (fun w => G.Adj u w)).sort (· ≤ ·)
    { explored := insert u st.explored
      queue := rest ++ nbrs
      unexplored := st.unexplored \ nbrs.toFinset }

/-- BFS state after `t` steps. -/
noncomputable def bfsRun {n : ℕ} (v : Fin n) (G : SimpleGraph (Fin n)) : ℕ → BFSState n
  | 0 => bfsInit v
  | t + 1 => bfsStep G (bfsRun v G t)

/-- Number of newly discovered neighbors at step `t`. -/
noncomputable def bfsNew {n : ℕ} (v : Fin n) (G : SimpleGraph (Fin n)) (t : ℕ) : ℕ := by
  classical
  exact match (bfsRun v G t).queue with
  | [] => 0
  | u :: _ => ((bfsRun v G t).unexplored.filter (fun w => G.Adj u w)).card

/-- Active queue length after `t` steps. -/
noncomputable def bfsY {n : ℕ} (v : Fin n) (G : SimpleGraph (Fin n)) (t : ℕ) : ℕ :=
  (bfsRun v G t).queue.length

/-- Structural invariant of BFS state. -/
structure BFSInv {n : ℕ} (v : Fin n) (G : SimpleGraph (Fin n)) (t : ℕ) (st : BFSState n) : Prop where
  nodup : st.queue.Nodup
  disj_eq : Disjoint st.explored st.queue.toFinset
  disj_eu : Disjoint st.explored st.unexplored
  disj_qu : Disjoint st.queue.toFinset st.unexplored
  cover : st.explored ∪ st.queue.toFinset ∪ st.unexplored = Finset.univ
  card_exp : st.queue ≠ [] → st.explored.card = t
  card_exp_dead : st.queue = [] → st.explored.card ≤ t
  no_edge_eu : ∀ a ∈ st.explored, ∀ b ∈ st.unexplored, ¬ G.Adj a b
  in_comp : ∀ a ∈ st.explored ∪ st.queue.toFinset, G.Reachable v a
  closed_dead : st.queue = [] → ∀ a ∈ st.explored, ∀ b, G.Adj a b → b ∈ st.explored
  mem_v : v ∈ st.explored ∪ st.queue.toFinset

lemma bfsRun_inv {n : ℕ} (v : Fin n) (G : SimpleGraph (Fin n)) (t : ℕ) :
    BFSInv v G t (bfsRun v G t) := by
  classical
  induction t with
  | zero =>
    refine ⟨by simp [bfsRun, bfsInit], by simp [bfsRun, bfsInit], by simp [bfsRun, bfsInit],
      by simp [bfsRun, bfsInit], ?_, fun _ => by simp [bfsRun, bfsInit],
      fun h => by simp [bfsRun, bfsInit] at h,
      fun a ha => by simp [bfsRun, bfsInit] at ha,
      fun a ha => ?_, fun h => by simp [bfsRun, bfsInit] at h, by simp [bfsRun, bfsInit]⟩
    · ext x; simp only [bfsRun, bfsInit, Finset.mem_union, Finset.notMem_empty,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton,
        Finset.mem_erase, Finset.mem_univ, and_true, iff_true, false_or]
      exact em (x = v)
    · simp only [bfsRun, bfsInit, Finset.empty_union, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, Finset.mem_singleton] at ha
      subst ha; exact SimpleGraph.Reachable.refl _
  | succ t ih =>
    change BFSInv v G (t + 1) (bfsStep G (bfsRun v G t))
    unfold bfsStep
    cases hq : (bfsRun v G t).queue with
    | nil =>
      refine ⟨ih.nodup, ih.disj_eq, ih.disj_eu, ih.disj_qu, ih.cover,
        fun h => (h hq).elim, fun _ => (ih.card_exp_dead hq).trans (Nat.le_succ _),
        ih.no_edge_eu, ih.in_comp, fun _ => ih.closed_dead hq, ih.mem_v⟩
    | cons u rest =>
      let N := (bfsRun v G t).unexplored.filter (fun w => G.Adj u w)
      let nbrs := N.sort (· ≤ ·)
      have hntf : nbrs.toFinset = N := by ext x; simp [nbrs]
      have hnd_nbrs : nbrs.Nodup := Finset.sort_nodup _ _
      have hnd_all : (u :: rest).Nodup := hq ▸ ih.nodup
      rw [List.nodup_cons] at hnd_all
      have hu_unexp : ∀ w ∈ N, w ∈ (bfsRun v G t).unexplored := fun w hw => (Finset.mem_filter.mp hw).1
      have hdisj_rn : Disjoint rest.toFinset N :=
        Finset.disjoint_left.mpr fun w hw1 hw2 => by
          have : w ∈ (bfsRun v G t).queue.toFinset := by
            rw [hq]; simp [List.mem_toFinset.mp hw1]
          exact Finset.disjoint_left.mp ih.disj_qu this (hu_unexp w hw2)
      have hnd_q' : (rest ++ nbrs).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd_all.2, hnd_nbrs, fun a ha b hb heq => ?_⟩
        subst heq
        exact Finset.disjoint_left.mp hdisj_rn (List.mem_toFinset.mpr ha)
          (hntf ▸ List.mem_toFinset.mpr hb)
      have hu_not_exp : u ∉ (bfsRun v G t).explored := fun h =>
        Finset.disjoint_left.mp ih.disj_eq h (by rw [hq]; simp)
      have hu_not_unexp : u ∉ (bfsRun v G t).unexplored := fun h =>
        Finset.disjoint_left.mp ih.disj_qu (by rw [hq]; simp) h
      have hdisj_eq' : Disjoint (insert u (bfsRun v G t).explored) (rest ++ nbrs).toFinset := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [List.mem_toFinset, List.mem_append] at hx2
        rcases Finset.mem_insert.mp hx1 with rfl | hxe
        · rcases hx2 with hr | hn
          · exact hnd_all.1 hr
          · exact hu_not_unexp (hu_unexp x (hntf ▸ List.mem_toFinset.mpr hn))
        · rcases hx2 with hr | hn
          · exact Finset.disjoint_left.mp ih.disj_eq hxe (by rw [hq]; simp [hr])
          · exact Finset.disjoint_left.mp ih.disj_eu hxe (hu_unexp x (hntf ▸ List.mem_toFinset.mpr hn))
      have hdisj_eu' : Disjoint (insert u (bfsRun v G t).explored)
          ((bfsRun v G t).unexplored \ nbrs.toFinset) := by
        rw [hntf, Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_sdiff] at hx2
        rcases Finset.mem_insert.mp hx1 with rfl | hxe
        · exact hu_not_unexp hx2.1
        · exact Finset.disjoint_left.mp ih.disj_eu hxe hx2.1
      have hdisj_qu' : Disjoint (rest ++ nbrs).toFinset
          ((bfsRun v G t).unexplored \ nbrs.toFinset) := by
        rw [hntf, Finset.disjoint_left]
        intro x hx1 hx2
        rw [List.mem_toFinset, List.mem_append] at hx1
        rw [Finset.mem_sdiff] at hx2
        rcases hx1 with hr | hn
        · exact Finset.disjoint_left.mp ih.disj_qu (by rw [hq]; simp [hr]) hx2.1
        · exact hx2.2 (hntf ▸ List.mem_toFinset.mpr hn)
      have hcover' : insert u (bfsRun v G t).explored ∪ (rest ++ nbrs).toFinset ∪
          ((bfsRun v G t).unexplored \ nbrs.toFinset) = Finset.univ := by
        rw [hntf]; ext x
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_append,
          Finset.mem_sdiff, Finset.mem_univ, iff_true]
        have := Finset.ext_iff.mp ih.cover x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true, hq, List.toFinset_cons,
          Finset.mem_insert, List.mem_toFinset] at this
        rcases this with (h1 | rfl | h2) | h3
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inl h2))
        · by_cases hN : x ∈ N
          · exact Or.inl (Or.inr (Or.inr (by rwa [← List.mem_toFinset, hntf])))
          · exact Or.inr ⟨h3, hN⟩
      have hce : (insert u (bfsRun v G t).explored).card = t + 1 := by
        rw [Finset.card_insert_of_notMem hu_not_exp, ih.card_exp (by simp [hq])]
      have hno_eu' : ∀ a ∈ insert u (bfsRun v G t).explored,
          ∀ b ∈ (bfsRun v G t).unexplored \ nbrs.toFinset, ¬ G.Adj a b := by
        intro a ha b hb hadj
        rw [hntf, Finset.mem_sdiff] at hb
        rcases Finset.mem_insert.mp ha with rfl | hae
        · exact hb.2 (Finset.mem_filter.mpr ⟨hb.1, hadj⟩)
        · exact ih.no_edge_eu a hae b hb.1 hadj
      have hreach_u : G.Reachable v u := ih.in_comp u (by rw [hq]; simp)
      have hin_comp' : ∀ a ∈ insert u (bfsRun v G t).explored ∪ (rest ++ nbrs).toFinset,
          G.Reachable v a := by
        intro a ha
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_append] at ha
        rcases ha with (rfl | hae) | (hr | hn)
        · exact hreach_u
        · exact ih.in_comp a (Finset.mem_union_left _ hae)
        · exact ih.in_comp a (Finset.mem_union_right _ (by rw [hq]; simp [hr]))
        · have hmemN : a ∈ N := hntf ▸ List.mem_toFinset.mpr hn
          exact hreach_u.trans (Finset.mem_filter.mp hmemN).2.reachable
      have hclosed' : rest ++ nbrs = [] → ∀ a ∈ insert u (bfsRun v G t).explored,
          ∀ b, G.Adj a b → b ∈ insert u (bfsRun v G t).explored := by
        intro hemp a ha b hadj
        have hmem_all := Finset.ext_iff.mp hcover' b
        simp only [Finset.mem_union, hemp, List.toFinset_nil, Finset.notMem_empty, or_false,
          Finset.mem_univ, iff_true] at hmem_all
        rcases hmem_all with hb | hbu
        · exact hb
        · exact (hno_eu' a ha b hbu hadj).elim
      have hmem_v' : v ∈ insert u (bfsRun v G t).explored ∪ (rest ++ nbrs).toFinset := by
        have := ih.mem_v
        simp only [Finset.mem_union, hq, List.toFinset_cons, Finset.mem_insert,
          List.mem_toFinset] at this ⊢
        rcases this with h1 | rfl | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (List.mem_append_left _ h2)
      exact ⟨hnd_q', hdisj_eq', hdisj_eu', hdisj_qu', hcover', fun _ => hce,
        fun _ => le_of_eq hce, hno_eu', hin_comp', hclosed', hmem_v'⟩

/-- If `|C(v)| > k`, then BFS is still alive (`bfsY v G k > 0`) at step `k`. -/
lemma bfsY_pos_of_lt_comp_ncard {n : ℕ} (v : Fin n) (G : SimpleGraph (Fin n)) (k : ℕ)
    (hk : k < (G.connectedComponentMk v).supp.ncard) :
    0 < bfsY v G k := by
  by_contra h0
  have hemp : (bfsRun v G k).queue = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)
  have inv := bfsRun_inv v G k
  have hsub : (G.connectedComponentMk v).supp ⊆ ((bfsRun v G k).explored : Set (Fin n)) := by
    intro w hw
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw
    have hr : G.Reachable v w := SimpleGraph.ConnectedComponent.exact hw.symm
    obtain ⟨p⟩ := hr
    have hv_exp : v ∈ (bfsRun v G k).explored := by
      simpa [hemp] using inv.mem_v
    have hwalk : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ (bfsRun v G k).explored →
        b ∈ (bfsRun v G k).explored := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (inv.closed_dead hemp _ ha _ hadj)
    exact hwalk p hv_exp
  have hle : (G.connectedComponentMk v).supp.ncard ≤ (bfsRun v G k).explored.card := by
    calc (G.connectedComponentMk v).supp.ncard
        ≤ ((bfsRun v G k).explored : Set (Fin n)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (bfsRun v G k).explored.card := Set.ncard_coe_finset _
  have := inv.card_exp_dead hemp
  omega

/-- Queue length evolution: `Y_{t+1} = Y_t - 1 + X_t` while alive, `0` when dead. -/
lemma bfsY_succ {n : ℕ} (v : Fin n) (G : SimpleGraph (Fin n)) (t : ℕ) :
    bfsY v G (t + 1) = if bfsY v G t = 0 then 0 else bfsY v G t - 1 + bfsNew v G t := by
  classical
  unfold bfsY bfsNew
  rw [bfsRun]
  unfold bfsStep
  cases hq : (bfsRun v G t).queue with
  | nil => simp [hq]
  | cons u rest => simp

/-- Cardinality of `unexplored` while alive at step `t`. -/
lemma bfsRun_unexp_card {n : ℕ} (v : Fin n) (G : SimpleGraph (Fin n)) (t : ℕ)
    (halive : 0 < bfsY v G t) :
    (bfsRun v G t).unexplored.card + t + bfsY v G t = n := by
  classical
  have inv := bfsRun_inv v G t
  have hne : (bfsRun v G t).queue ≠ [] := fun h => by simp [bfsY, h] at halive
  have h1 : ((bfsRun v G t).explored ∪ (bfsRun v G t).queue.toFinset ∪ (bfsRun v G t).unexplored).card = n := by
    rw [inv.cover, Finset.card_univ, Fintype.card_fin]
  have hd12 : Disjoint (bfsRun v G t).explored (bfsRun v G t).queue.toFinset := inv.disj_eq
  have hd12_3 : Disjoint ((bfsRun v G t).explored ∪ (bfsRun v G t).queue.toFinset) (bfsRun v G t).unexplored :=
    Finset.disjoint_union_left.mpr ⟨inv.disj_eu, inv.disj_qu⟩
  rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
    inv.card_exp hne, List.toFinset_card_of_nodup inv.nodup] at h1
  unfold bfsY
  omega

/-- Key independence lemma: `bfsRun v G t` depends only on edges with at least one endpoint in
`(bfsRun v G t).explored`. -/
lemma bfsRun_eq_of_adj_eq_on_explored {n : ℕ} (v : Fin n) (G₁ G₂ : SimpleGraph (Fin n)) (t : ℕ)
    (h : ∀ a ∈ (bfsRun v G₁ t).explored, ∀ b, G₁.Adj a b ↔ G₂.Adj a b) :
    bfsRun v G₂ t = bfsRun v G₁ t := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    have hsub : (bfsRun v G₁ t).explored ⊆ (bfsRun v G₁ (t + 1)).explored := by
      change (bfsRun v G₁ t).explored ⊆ (bfsStep G₁ (bfsRun v G₁ t)).explored
      unfold bfsStep
      cases (bfsRun v G₁ t).queue with
      | nil => exact Finset.Subset.rfl
      | cons u rest => exact Finset.subset_insert _ _
    have hprev := ih (fun a ha b => h a (hsub ha) b)
    change bfsStep G₂ (bfsRun v G₂ t) = bfsStep G₁ (bfsRun v G₁ t)
    rw [hprev]
    unfold bfsStep
    cases hq : (bfsRun v G₁ t).queue with
    | nil => rfl
    | cons u rest =>
      have hu_in : u ∈ (bfsRun v G₁ (t + 1)).explored := by
        change u ∈ (bfsStep G₁ (bfsRun v G₁ t)).explored
        unfold bfsStep; rw [hq]; simp
      have hfilt : (bfsRun v G₁ t).unexplored.filter (fun w => G₂.Adj u w) =
          (bfsRun v G₁ t).unexplored.filter (fun w => G₁.Adj u w) := by
        ext w; simp [(h u hu_in w).symm]
      simp [hfilt]

/-! ### Stopped BFS process and exact Tower Law -/

/-- Stopped BFS state carrying `stopped : Bool` (true once `Y = 0` or `Y ≥ H`). -/
structure BFSStopState (n : ℕ) where
  bfs : BFSState n
  stopped : Bool
  deriving DecidableEq

/-- Initial stopped BFS state at `t = 0`. -/
def bfsStopInit {n : ℕ} (v : Fin n) (H : ℕ) : BFSStopState n :=
  { bfs := bfsInit v
    stopped := decide (H ≤ 1) }

/-- One step of stopped BFS: once stopped, state freezes; otherwise advance BFS and stop
if the new queue hits `0` or reaches `≥ H`. -/
noncomputable def bfsStopStep {n : ℕ} (H : ℕ) (G : SimpleGraph (Fin n))
    (st : BFSStopState n) : BFSStopState n :=
  if st.stopped then st
  else
    let bfs' := bfsStep G st.bfs
    { bfs := bfs', stopped := decide (bfs'.queue.length = 0 ∨ H ≤ bfs'.queue.length) }

/-- Stopped BFS state after `t` steps. -/
noncomputable def bfsStopRun {n : ℕ} (v : Fin n) (H : ℕ) (G : SimpleGraph (Fin n)) :
    ℕ → BFSStopState n
  | 0 => bfsStopInit v H
  | t + 1 => bfsStopStep H G (bfsStopRun v H G t)

/-- Number of newly discovered neighbors at step `t` (0 when stopped). -/
noncomputable def bfsStopNew {n : ℕ} (v : Fin n) (H : ℕ) (G : SimpleGraph (Fin n)) (t : ℕ) : ℕ := by
  classical
  exact if (bfsStopRun v H G t).stopped then 0
    else match (bfsStopRun v H G t).bfs.queue with
      | [] => 0
      | u :: _ => ((bfsStopRun v H G t).bfs.unexplored.filter (fun w => G.Adj u w)).card

/-- Queue length of stopped BFS at step `t`. -/
noncomputable def bfsStopY {n : ℕ} (v : Fin n) (H : ℕ) (G : SimpleGraph (Fin n)) (t : ℕ) : ℕ :=
  (bfsStopRun v H G t).bfs.queue.length

lemma bfsStopRun_stopped_mono {n : ℕ} (v : Fin n) (H : ℕ) (G : SimpleGraph (Fin n))
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hs : (bfsStopRun v H G t₁).stopped = true) :
    bfsStopRun v H G t₂ = bfsStopRun v H G t₁ := by
  induction t₂ with
  | zero =>
    have ht1 : t₁ = 0 := by omega
    subst ht1
    rfl
  | succ t ih =>
    by_cases h : t₁ ≤ t
    · have heq := ih h
      change bfsStopStep H G (bfsStopRun v H G t) = _
      rw [heq]; simp [bfsStopStep, hs]
    · have ht1 : t₁ = t + 1 := by omega
      subst ht1
      rfl

lemma bfsStopRun_not_stopped_eq {n : ℕ} (v : Fin n) (H : ℕ) (G : SimpleGraph (Fin n)) (t : ℕ)
    (hns : (bfsStopRun v H G t).stopped = false) :
    (bfsStopRun v H G t).bfs = bfsRun v G t ∧
    0 < (bfsStopRun v H G t).bfs.queue.length ∧
    (bfsStopRun v H G t).bfs.queue.length < H := by
  induction t with
  | zero =>
    have hH : ¬ H ≤ 1 := by simpa [bfsStopRun, bfsStopInit] using hns
    refine ⟨rfl, ?_, ?_⟩
    · simp [bfsStopRun, bfsStopInit, bfsInit]
    · simp [bfsStopRun, bfsStopInit, bfsInit]; omega
  | succ t ih =>
    have hns_t : (bfsStopRun v H G t).stopped = false := by
      cases hs : (bfsStopRun v H G t).stopped with
      | false => rfl
      | true =>
        have := bfsStopRun_stopped_mono v H G (Nat.le_succ t) hs
        rw [this, hs] at hns; cases hns
    have ⟨hbfs, _, _⟩ := ih hns_t
    have hstep : bfsStopRun v H G (t + 1) =
        { bfs := bfsStep G (bfsStopRun v H G t).bfs
          stopped := decide ((bfsStep G (bfsStopRun v H G t).bfs).queue.length = 0 ∨
            H ≤ (bfsStep G (bfsStopRun v H G t).bfs).queue.length) } := by
      simp [bfsStopRun, bfsStopStep, hns_t]
    have hcond : ¬ ((bfsStep G (bfsStopRun v H G t).bfs).queue.length = 0 ∨
        H ≤ (bfsStep G (bfsStopRun v H G t).bfs).queue.length) := by
      rw [hstep] at hns; simpa using hns
    have hcond' : ¬ ((bfsStep G (bfsStopRun v H G t).bfs).queue.length = 0 ∨
        H ≤ (bfsStep G (bfsStopRun v H G t).bfs).queue.length) := hcond
    rw [hstep, hbfs]
    rw [hbfs] at hcond'
    push Not at hcond'
    exact ⟨rfl, Nat.pos_of_ne_zero hcond'.1, hcond'.2⟩

lemma bfsStopY_succ {n : ℕ} (v : Fin n) (H : ℕ) (G : SimpleGraph (Fin n)) (t : ℕ) :
    bfsStopY v H G (t + 1) =
      if (bfsStopRun v H G t).stopped then bfsStopY v H G t
      else bfsStopY v H G t - 1 + bfsStopNew v H G t := by
  classical
  unfold bfsStopY bfsStopNew
  cases hs : (bfsStopRun v H G t).stopped with
  | true => simp [bfsStopRun, bfsStopStep, hs]
  | false =>
    have ⟨_, hpos, _⟩ := bfsStopRun_not_stopped_eq v H G t hs
    simp only [bfsStopRun, bfsStopStep, hs, Bool.false_eq_true, ↓reduceIte, bfsStep]
    cases hq : (bfsStopRun v H G t).bfs.queue with
    | nil =>
      rw [hq] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
    | cons u rest => simp [List.length_cons, List.length_append, Finset.length_sort]

lemma bfsStopRun_eq_of_adj_eq_on_explored {n : ℕ} (v : Fin n) (H : ℕ)
    (G₁ G₂ : SimpleGraph (Fin n)) (t : ℕ)
    (h : ∀ a ∈ (bfsStopRun v H G₁ t).bfs.explored, ∀ b, G₁.Adj a b ↔ G₂.Adj a b) :
    bfsStopRun v H G₂ t = bfsStopRun v H G₁ t := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    have hsub : (bfsStopRun v H G₁ t).bfs.explored ⊆ (bfsStopRun v H G₁ (t + 1)).bfs.explored := by
      change (bfsStopRun v H G₁ t).bfs.explored ⊆ (bfsStopStep H G₁ (bfsStopRun v H G₁ t)).bfs.explored
      unfold bfsStopStep
      split_ifs
      · exact Finset.Subset.rfl
      · unfold bfsStep
        cases (bfsStopRun v H G₁ t).bfs.queue with
        | nil => exact Finset.Subset.rfl
        | cons u rest => exact Finset.subset_insert _ _
    have hprev := ih (fun a ha b => h a (hsub ha) b)
    change bfsStopStep H G₂ (bfsStopRun v H G₂ t) = bfsStopStep H G₁ (bfsStopRun v H G₁ t)
    rw [hprev]
    unfold bfsStopStep
    by_cases hs : (bfsStopRun v H G₁ t).stopped = true
    · simp [hs]
    · simp only [hs]
      have hbfs_eq : bfsStep G₂ (bfsStopRun v H G₁ t).bfs = bfsStep G₁ (bfsStopRun v H G₁ t).bfs := by
        unfold bfsStep
        cases hq : (bfsStopRun v H G₁ t).bfs.queue with
        | nil => rfl
        | cons u rest =>
          have hu_in : u ∈ (bfsStopRun v H G₁ (t + 1)).bfs.explored := by
            change u ∈ (bfsStopStep H G₁ (bfsStopRun v H G₁ t)).bfs.explored
            simp [bfsStopStep, hs, bfsStep, hq]
          have hfilt : (bfsStopRun v H G₁ t).bfs.unexplored.filter (fun w => G₂.Adj u w) =
              (bfsStopRun v H G₁ t).bfs.unexplored.filter (fun w => G₁.Adj u w) := by
            ext w; simp [(h u hu_in w).symm]
          simp [hfilt]
      rw [hbfs_eq]

/-- Exact **Tower Law** for stopped BFS: for any state weight `h` and step function `g`,
conditioning on `bfsStopRun v H G t` reveals `Binomial(|unexplored|, p)` new neighbors when unstopped. -/
lemma bfsStop_tower {n : ℕ} (v : Fin n) (H : ℕ) (p : unitInterval) (t : ℕ)
    (h : BFSStopState n → ℝ) (g : ℕ → ℝ) :
    binomExp n p (fun G => h (bfsStopRun v H G t) *
        (if (bfsStopRun v H G t).stopped then g 0 else g (bfsStopNew v H G t))) =
      binomExp n p (fun G => h (bfsStopRun v H G t) *
        (if (bfsStopRun v H G t).stopped then g 0
         else binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) g)) := by
  classical
  have hpart : ∀ F : SimpleGraph (Fin n) → ℝ,
      binomExp n p F = ∑ st ∈ (Finset.univ.image (fun G : SimpleGraph (Fin n) => bfsStopRun v H G t)),
        ∑ G ∈ Finset.univ.filter (fun G => bfsStopRun v H G t = st), graphWeight n p G * F G := by
    intro F; unfold binomExp
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun G => bfsStopRun v H G t)
      (fun G _ => Finset.mem_image_of_mem _ (Finset.mem_univ G))]
  rw [hpart, hpart]
  refine Finset.sum_congr rfl fun st hst => ?_
  by_cases hstop : st.stopped = true
  · refine Finset.sum_congr rfl fun G hG => ?_
    have heq : bfsStopRun v H G t = st := (Finset.mem_filter.mp hG).2
    simp [heq, hstop]
  · have hns : st.stopped = false := Bool.eq_false_iff.mpr hstop
    obtain ⟨G0, _, hG0⟩ := Finset.mem_image.mp hst
    have ⟨hbfs0, hpos, _⟩ := bfsStopRun_not_stopped_eq v H G0 t (hG0 ▸ hns)
    have inv0 : BFSInv v G0 t st.bfs := by rw [← hG0, hbfs0]; exact bfsRun_inv v G0 t
    cases hq : st.bfs.queue with
    | nil =>
      rw [hG0, hq] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
    | cons u rest =>
      have hu_not_exp : u ∉ st.bfs.explored := fun hx =>
        Finset.disjoint_left.mp inv0.disj_eq hx (by rw [hq]; simp)
      let Q : Finset (Sym2 (Fin n)) := st.bfs.unexplored.image (fun w => s(u, w))
      have hQ_sub : Q ⊆ allPairs n := by
        intro e he
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
        rw [mem_allPairs, Sym2.mk_isDiag_iff]
        intro heq; subst heq
        exact Finset.disjoint_left.mp inv0.disj_qu (by rw [hq]; simp) hw
      have hQ_card : Q.card = st.bfs.unexplored.card := by
        refine Finset.card_image_of_injOn ?_
        intro w₁ hw₁ w₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (Finset.disjoint_left.mp inv0.disj_qu (by rw [hq]; simp) hw₁).elim
      have hmod_inv : ∀ (G : SimpleGraph (Fin n)) (S : Finset (Sym2 (Fin n))),
          S ⊆ Q → bfsStopRun v H G t = st →
          bfsStopRun v H (SimpleGraph.fromEdgeSet (((edgesFinset G \ Q) ∪ S : Finset _) : Set _)) t = st := by
        intro G S hSQ hG
        let G' := SimpleGraph.fromEdgeSet (((edgesFinset G \ Q) ∪ S : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
        have hG'_e : edgesFinset G' = (edgesFinset G \ Q) ∪ S :=
          edgesFinset_fromEdgeSet _ (Finset.union_subset
            (Finset.sdiff_subset.trans (edgesFinset_subset_allPairs G)) (hSQ.trans hQ_sub))
        rw [← hG]
        refine bfsStopRun_eq_of_adj_eq_on_explored v H G G' t ?_
        rw [hG]; intro a ha b
        have hnotQ : s(a, b) ∉ Q := by
          intro hm
          obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hm
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu_not_exp ha
          · exact Finset.disjoint_left.mp inv0.disj_eu ha hw
        have hiff : s(a, b) ∈ edgesFinset G ↔ s(a, b) ∈ edgesFinset G' := by
          rw [hG'_e]; simp only [Finset.mem_union, Finset.mem_sdiff, hnotQ, not_false_eq_true, and_true]
          exact ⟨Or.inl, fun x => x.elim id (fun hs => (hnotQ (hSQ hs)).elim)⟩
        simpa [mem_edgesFinset, SimpleGraph.mem_edgeSet] using hiff
      let baseOf : SimpleGraph (Fin n) → Finset (Sym2 (Fin n)) := fun G => edgesFinset G \ Q
      let fib := Finset.univ.filter (fun G : SimpleGraph (Fin n) => bfsStopRun v H G t = st)
      have hsplit : ∀ f : SimpleGraph (Fin n) → ℝ,
          ∑ G ∈ fib, graphWeight n p G * f G =
          ∑ B ∈ fib.image baseOf, ∑ S ∈ Q.powerset,
            (p : ℝ) ^ (B.card + S.card) * (1 - (p : ℝ)) ^ (n.choose 2 - (B.card + S.card)) *
              f (SimpleGraph.fromEdgeSet (((B ∪ S : Finset _) : Set _))) := by
        intro f
        rw [← Finset.sum_fiberwise_of_maps_to (g := baseOf) (fun G hG => Finset.mem_image_of_mem _ hG)]
        refine Finset.sum_congr rfl fun B hB => ?_
        obtain ⟨GB, hGB_mem, hGB_eq⟩ := Finset.mem_image.mp hB
        have hGB_st : bfsStopRun v H GB t = st := (Finset.mem_filter.mp hGB_mem).2
        have hB_sub : B ⊆ allPairs n := hGB_eq ▸ Finset.sdiff_subset.trans (edgesFinset_subset_allPairs GB)
        have hBQ_disj : Disjoint B Q := hGB_eq ▸ Finset.sdiff_disjoint
        refine Finset.sum_bij (fun G _ => edgesFinset G ∩ Q) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_powerset.mpr Finset.inter_subset_right
        · intro G₁ hG₁ G₂ hG₂ heq
          have hb₁ : baseOf G₁ = B := (Finset.mem_filter.mp hG₁).2
          have hb₂ : baseOf G₂ = B := (Finset.mem_filter.mp hG₂).2
          have h1 : edgesFinset G₁ = B ∪ (edgesFinset G₁ ∩ Q) := by
            rw [← hb₁]; ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, baseOf]; tauto
          have h2 : edgesFinset G₂ = B ∪ (edgesFinset G₂ ∩ Q) := by
            rw [← hb₂]; ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, baseOf]; tauto
          exact edgesFinset_inj (by rw [h1, h2, heq])
        · intro S hS
          have hSQ : S ⊆ Q := Finset.mem_powerset.mp hS
          let G' := SimpleGraph.fromEdgeSet (((B ∪ S : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))))
          have hG'_e : edgesFinset G' = B ∪ S :=
            edgesFinset_fromEdgeSet _ (Finset.union_subset hB_sub (hSQ.trans hQ_sub))
          have hG'_st : bfsStopRun v H G' t = st := by
            simpa [G', baseOf, hGB_eq] using hmod_inv GB S hSQ hGB_st
          have hG'_base : baseOf G' = B := by
            rw [show baseOf G' = (B ∪ S) \ Q by simp [baseOf, hG'_e]]
            ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun hs => (h2 (hSQ hs)).elim),
              fun hb => ⟨Or.inl hb, Finset.disjoint_left.mp hBQ_disj hb⟩⟩
          refine ⟨G', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'_st⟩, hG'_base⟩, ?_⟩
          rw [hG'_e]; ext e; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hb => (Finset.disjoint_left.mp hBQ_disj hb h2).elim) id,
            fun hs => ⟨Or.inr hs, hSQ hs⟩⟩
        · intro G hG
          have hb : baseOf G = B := (Finset.mem_filter.mp hG).2
          have hGe : edgesFinset G = B ∪ (edgesFinset G ∩ Q) := by
            rw [← hb]; ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, baseOf]; tauto
          have hd : Disjoint B (edgesFinset G ∩ Q) := hBQ_disj.mono_right Finset.inter_subset_right
          have hcard : G.edgeSet.ncard = B.card + (edgesFinset G ∩ Q).card := by
            rw [← card_edgesFinset G]
            conv_lhs => rw [hGe]
            exact Finset.card_union_of_disjoint hd
          have hG_rec : SimpleGraph.fromEdgeSet (((B ∪ (edgesFinset G ∩ Q) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))) = G :=
            edgesFinset_inj ((edgesFinset_fromEdgeSet _ (hGe ▸ edgesFinset_subset_allPairs G)).trans hGe.symm)
          simp only [graphWeight, hcard, hG_rec]
      rw [hsplit, hsplit]
      refine Finset.sum_congr rfl fun B hB => ?_
      obtain ⟨GB, hGB_mem, hGB_eq⟩ := Finset.mem_image.mp hB
      have hGB_st : bfsStopRun v H GB t = st := (Finset.mem_filter.mp hGB_mem).2
      have hB_sub : B ⊆ allPairs n := hGB_eq ▸ Finset.sdiff_subset.trans (edgesFinset_subset_allPairs GB)
      have hBQ_disj : Disjoint B Q := hGB_eq ▸ Finset.sdiff_disjoint
      have hBQ_card : B.card + Q.card ≤ n.choose 2 := by
        rw [← Finset.card_union_of_disjoint hBQ_disj, ← card_allPairs n]
        exact Finset.card_le_card (Finset.union_subset hB_sub hQ_sub)
      have hcommon : ∀ S ∈ Q.powerset,
          bfsStopRun v H (SimpleGraph.fromEdgeSet (((B ∪ S : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))))) t = st := fun S hS => by
        have hm := hmod_inv GB S (Finset.mem_powerset.mp hS) hGB_st
        have hB_eq : edgesFinset GB \ Q = B := hGB_eq
        simpa [hB_eq] using hm
      have hnew_card : ∀ S ∈ Q.powerset,
          bfsStopNew v H (SimpleGraph.fromEdgeSet (((B ∪ S : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))))) t = S.card := by
        intro S hS
        have hSQ : S ⊆ Q := Finset.mem_powerset.mp hS
        let G' := SimpleGraph.fromEdgeSet (((B ∪ S : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))))
        have hG'_e : edgesFinset G' = B ∪ S :=
          edgesFinset_fromEdgeSet _ (Finset.union_subset hB_sub (hSQ.trans hQ_sub))
        unfold bfsStopNew
        rw [hcommon S hS, hns, hq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hbi : (st.bfs.unexplored.filter (fun w => G'.Adj u w)).image (fun w => s(u, w)) = S := by
          ext e; simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨w, ⟨hw, hadj⟩, rfl⟩
            have hm : s(u, w) ∈ B ∪ S := hG'_e ▸ mem_edgesFinset.mpr hadj
            rcases Finset.mem_union.mp hm with hb | hs'
            · exact (Finset.disjoint_left.mp hBQ_disj hb
                (Finset.mem_image.mpr ⟨w, hw, rfl⟩)).elim
            · exact hs'
          · intro hs
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hSQ hs)
            refine ⟨w, ⟨hw, mem_edgesFinset.mp (hG'_e.symm ▸ Finset.mem_union_right B hs)⟩, rfl⟩
        have hinj : Set.InjOn (fun w : Fin n => s(u, w))
            ((st.bfs.unexplored.filter (fun w => G'.Adj u w)) : Set (Fin n)) := by
          intro w₁ hw₁ w₂ _ heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact (Finset.disjoint_left.mp inv0.disj_qu (by rw [hq]; simp) (Finset.mem_filter.mp hw₁).1).elim
        conv_rhs => rw [← hbi]
        convert (Finset.card_image_of_injOn hinj).symm
      let wB := (p : ℝ) ^ B.card * (1 - (p : ℝ)) ^ (n.choose 2 - B.card - Q.card) * h st
      have hlhs :
          ∑ S ∈ Q.powerset,
            (p : ℝ) ^ (B.card + S.card) * (1 - (p : ℝ)) ^ (n.choose 2 - (B.card + S.card)) *
              (h (bfsStopRun v H (SimpleGraph.fromEdgeSet (((B ∪ S : Finset _) : Set _))) t) *
                (if (bfsStopRun v H (SimpleGraph.fromEdgeSet (((B ∪ S : Finset _) : Set _))) t).stopped
                 then g 0 else g (bfsStopNew v H (SimpleGraph.fromEdgeSet (((B ∪ S : Finset _) : Set _))) t))) =
          wB * ∑ S ∈ Q.powerset, (p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ (Q.card - S.card) * g S.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSle : S.card ≤ Q.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [hcommon S hS, hns, hnew_card S hS, pow_add,
            show n.choose 2 - (B.card + S.card) = (n.choose 2 - B.card - Q.card) + (Q.card - S.card) by omega,
            pow_add]
        simp only [Bool.false_eq_true, ↓reduceIte, wB]; ring
      have hrhs :
          ∑ S ∈ Q.powerset,
            (p : ℝ) ^ (B.card + S.card) * (1 - (p : ℝ)) ^ (n.choose 2 - (B.card + S.card)) *
              (h (bfsStopRun v H (SimpleGraph.fromEdgeSet (((B ∪ S : Finset _) : Set _))) t) *
                (if (bfsStopRun v H (SimpleGraph.fromEdgeSet (((B ∪ S : Finset _) : Set _))) t).stopped
                 then g 0 else binomMoment (bfsStopRun v H (SimpleGraph.fromEdgeSet (((B ∪ S : Finset _) : Set _))) t).bfs.unexplored.card (p : ℝ) g)) =
          wB * binomMoment st.bfs.unexplored.card (p : ℝ) g *
            ∑ S ∈ Q.powerset, (p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ (Q.card - S.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSle : S.card ≤ Q.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [hcommon S hS, hns, pow_add,
            show n.choose 2 - (B.card + S.card) = (n.choose 2 - B.card - Q.card) + (Q.card - S.card) by omega,
            pow_add]
        simp only [Bool.false_eq_true, ↓reduceIte, wB]; ring
      rw [hlhs, hrhs]
      have hbin1 : ∑ S ∈ Q.powerset, (p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ (Q.card - S.card) = 1 := by
        have := Finset.sum_pow_mul_eq_add_pow (p : ℝ) (1 - (p : ℝ)) Q
        simpa [add_sub_cancel, one_pow] using this
      rw [hbin1, mul_one]; congr 1
      rw [← hQ_card]; unfold binomMoment
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Q.card + 1))
        (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS))))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : ∑ S ∈ Q.powerset.filter (fun S => S.card = j),
          (p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ (Q.card - S.card) * g S.card =
          ((Q.powerset.filter (fun S => S.card = j)).card : ℝ) *
            ((p : ℝ) ^ j * (1 - (p : ℝ)) ^ (Q.card - j) * g j) := by
        rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hconst, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard]; ring

/-- Masked version of `bfsStop_tower`: zeroes out the stopped branch cleanly with zero boilerplate. -/
lemma bfsStop_tower_masked {n : ℕ} (v : Fin n) (H : ℕ) (p : unitInterval) (t : ℕ)
    (w : BFSStopState n → ℝ) (g : ℕ → ℝ) :
    binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else w (bfsStopRun v H G t)) *
        (if (bfsStopRun v H G t).stopped then (0 : ℝ) else g (bfsStopNew v H G t))) =
      binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else w (bfsStopRun v H G t)) *
        (if (bfsStopRun v H G t).stopped then (0 : ℝ)
         else binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) g)) := by
  have h := bfsStop_tower v H p t (fun st => if st.stopped then (0 : ℝ) else w st) g
  have h1 : binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else w (bfsStopRun v H G t)) *
        (if (bfsStopRun v H G t).stopped then (0 : ℝ) else g (bfsStopNew v H G t))) =
      binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else w (bfsStopRun v H G t)) *
        (if (bfsStopRun v H G t).stopped then g 0 else g (bfsStopNew v H G t))) :=
    binomExp_congr fun G => by cases (bfsStopRun v H G t).stopped <;> simp
  have h2 : binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else w (bfsStopRun v H G t)) *
        (if (bfsStopRun v H G t).stopped then g 0
         else binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) g)) =
      binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else w (bfsStopRun v H G t)) *
        (if (bfsStopRun v H G t).stopped then (0 : ℝ)
         else binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) g)) :=
    binomExp_congr fun G => by cases (bfsStopRun v H G t).stopped <;> simp
  exact h1.trans (h.trans h2)

lemma binomExp_mul_not_stopped {n : ℕ} {p : unitInterval} (v : Fin n) (H t : ℕ) (c : ℝ) :
    c * binomProb n p (fun G => (bfsStopRun v H G t).stopped = false) =
      binomExp n p (fun G => if (bfsStopRun v H G t).stopped then (0 : ℝ) else c) := by
  rw [← binomExp_indicator]; unfold binomExp; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun G _ => by
    by_cases hs : (bfsStopRun v H G t).stopped = true
    · simp [hs]
    · simp [Bool.eq_false_iff.mpr hs]; ring

/-- Elementary bound `exp θ ≤ 1 + θ + θ^2` for `0 ≤ θ ≤ 1`. -/
lemma exp_le_one_add_add_sq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.exp θ ≤ 1 + θ + θ ^ 2 := by
  have hb := Real.exp_bound (show |θ| ≤ 1 by rwa [abs_of_nonneg h0]) (n := 2) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, θ ^ m / (m.factorial : ℝ) = 1 + θ := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_le] at hb
  have hrem : |θ| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) ≤ θ ^ 2 := by
    rw [abs_of_nonneg h0]; norm_num; nlinarith [sq_nonneg θ]
  linarith [hb.2, hrem]

/-! ### Subcritical exponential tail bound `P(|C(v)| > k) ≤ exp(-k I(λ))` -/

/-- Exact BFS exponential supermartingale bound: for `p * n ≤ lam < 1`,
`P(|C(v)| > k) ≤ (lam * exp(1 - lam))^k`. -/
lemma bfs_exp_subcritical_upper {n k : ℕ} {p : unitInterval} {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hpn : (p : ℝ) * n ≤ lam) (v : Fin n) :
    binomProb n p (fun G => k < (G.connectedComponentMk v).supp.ncard) ≤
      (lam * Real.exp (1 - lam)) ^ k := by
  let θ : ℝ := -Real.log lam
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith [Real.log_neg hlam0 hlam1]
  have heθ : Real.exp θ = lam⁻¹ := by dsimp [θ]; rw [Real.exp_neg, Real.exp_log hlam0]
  have hstep : ∀ t : ℕ,
      binomExp n p (fun G => (if (bfsStopRun v (n + 1) G (t + 1)).stopped then (0 : ℝ)
          else Real.exp (θ * bfsStopY v (n + 1) G (t + 1)))) ≤
        (lam * Real.exp (1 - lam)) *
          binomExp n p (fun G => (if (bfsStopRun v (n + 1) G t).stopped then (0 : ℝ)
            else Real.exp (θ * bfsStopY v (n + 1) G t))) := by
    intro t
    have hpt : ∀ G : SimpleGraph (Fin n),
        (if (bfsStopRun v (n + 1) G (t + 1)).stopped then (0 : ℝ)
          else Real.exp (θ * bfsStopY v (n + 1) G (t + 1))) ≤
        (if (bfsStopRun v (n + 1) G t).stopped then (0 : ℝ)
          else Real.exp (θ * ((bfsStopY v (n + 1) G t : ℝ) - 1))) *
          (if (bfsStopRun v (n + 1) G t).stopped then Real.exp 0
           else Real.exp (θ * bfsStopNew v (n + 1) G t)) := by
      intro G
      cases hs : (bfsStopRun v (n + 1) G t).stopped with
      | true =>
        have heq := bfsStopRun_stopped_mono v (n + 1) G (Nat.le_succ t) hs
        simp [heq, hs]
      | false =>
        have ⟨_, hpos, _⟩ := bfsStopRun_not_stopped_eq v (n + 1) G t hs
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hy := bfsStopY_succ v (n + 1) G t
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hy
        rw [← Real.exp_add]
        have hexp_eq : θ * ((bfsStopY v (n + 1) G t : ℝ) - 1) + θ * (bfsStopNew v (n + 1) G t : ℝ) =
            θ * (bfsStopY v (n + 1) G (t + 1) : ℝ) := by
          rw [hy]
          change θ * (((bfsStopRun v (n + 1) G t).bfs.queue.length : ℝ) - 1) + θ * (bfsStopNew v (n + 1) G t : ℝ) =
            θ * (((bfsStopRun v (n + 1) G t).bfs.queue.length - 1 + bfsStopNew v (n + 1) G t : ℕ) : ℝ)
          rw [Nat.cast_add, Nat.cast_sub hpos, Nat.cast_one]; ring
        rw [hexp_eq]
        split_ifs
        · exact le_of_lt (Real.exp_pos _)
        · exact le_rfl
    refine (binomExp_mono hpt).trans ?_
    have htower := bfsStop_tower v (n + 1) p t
      (fun st => if st.stopped then (0 : ℝ) else Real.exp (θ * ((st.bfs.queue.length : ℝ) - 1)))
      (fun j => Real.exp (θ * j))
    have hlhs : binomExp n p (fun G =>
        (if (bfsStopRun v (n + 1) G t).stopped then (0 : ℝ) else Real.exp (θ * ((bfsStopY v (n + 1) G t : ℝ) - 1))) *
        (if (bfsStopRun v (n + 1) G t).stopped then Real.exp 0 else Real.exp (θ * (bfsStopNew v (n + 1) G t : ℝ)))) =
      binomExp n p (fun G =>
        (if (bfsStopRun v (n + 1) G t).stopped then (0 : ℝ) else Real.exp (θ * (((bfsStopRun v (n + 1) G t).bfs.queue.length : ℝ) - 1))) *
        (if (bfsStopRun v (n + 1) G t).stopped then Real.exp (θ * ((0 : ℕ) : ℝ)) else Real.exp (θ * (bfsStopNew v (n + 1) G t : ℝ)))) := by
      unfold binomExp; refine Finset.sum_congr rfl fun G _ => ?_
      simp [bfsStopY]
    rw [hlhs, htower]
    rw [show (lam * Real.exp (1 - lam)) *
        binomExp n p (fun G => if (bfsStopRun v (n + 1) G t).stopped then (0 : ℝ)
          else Real.exp (θ * bfsStopY v (n + 1) G t)) =
      binomExp n p (fun G => (lam * Real.exp (1 - lam)) *
        (if (bfsStopRun v (n + 1) G t).stopped then (0 : ℝ)
          else Real.exp (θ * bfsStopY v (n + 1) G t))) by
        unfold binomExp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G _ => by ring]
    refine binomExp_mono fun G => ?_
    cases hs : (bfsStopRun v (n + 1) G t).stopped with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, binomMoment_exp]
      have hu_le : ((bfsStopRun v (n + 1) G t).bfs.unexplored.card : ℝ) ≤ n := by
        calc ((bfsStopRun v (n + 1) G t).bfs.unexplored.card : ℝ)
            ≤ (Finset.univ : Finset (Fin n)).card := by exact_mod_cast Finset.card_le_univ _
          _ = n := by simp
      have hfactor : (1 + (p : ℝ) * (Real.exp θ - 1)) ^ (bfsStopRun v (n + 1) G t).bfs.unexplored.card ≤
          Real.exp (1 - lam) := by
        have hpos_e : 0 ≤ Real.exp θ - 1 := by rw [heθ]; linarith [(one_lt_inv₀ hlam0).mpr hlam1]
        have hnn : 0 ≤ 1 + (p : ℝ) * (Real.exp θ - 1) := by have := p.2.1; positivity
        calc (1 + (p : ℝ) * (Real.exp θ - 1)) ^ (bfsStopRun v (n + 1) G t).bfs.unexplored.card
            ≤ (Real.exp ((p : ℝ) * (Real.exp θ - 1))) ^ (bfsStopRun v (n + 1) G t).bfs.unexplored.card :=
              pow_le_pow_left₀ hnn (by linarith [Real.add_one_le_exp ((p : ℝ) * (Real.exp θ - 1))]) _
          _ = Real.exp ((bfsStopRun v (n + 1) G t).bfs.unexplored.card * (p : ℝ) * (Real.exp θ - 1)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (lam * (Real.exp θ - 1)) := by
              refine Real.exp_le_exp.mpr ?_
              have hp0 : 0 ≤ (p : ℝ) := p.2.1
              have hup : ((bfsStopRun v (n + 1) G t).bfs.unexplored.card : ℝ) * (p : ℝ) ≤ lam :=
                (mul_le_mul_of_nonneg_right hu_le hp0).trans (by linarith)
              exact mul_le_mul_of_nonneg_right hup hpos_e
          _ = Real.exp (1 - lam) := by rw [heθ]; congr 1; field_simp
      have he_negθ : Real.exp (θ * (((bfsStopRun v (n + 1) G t).bfs.queue.length : ℝ) - 1)) =
          lam * Real.exp (θ * ((bfsStopRun v (n + 1) G t).bfs.queue.length : ℝ)) := by
        rw [show θ * (((bfsStopRun v (n + 1) G t).bfs.queue.length : ℝ) - 1) =
            -θ + θ * ((bfsStopRun v (n + 1) G t).bfs.queue.length : ℝ) by ring,
          Real.exp_add, show Real.exp (-θ) = lam by dsimp [θ]; rw [neg_neg, Real.exp_log hlam0]]
      rw [he_negθ]
      calc lam * Real.exp (θ * ((bfsStopRun v (n + 1) G t).bfs.queue.length : ℝ)) *
            (1 + (p : ℝ) * (Real.exp θ - 1)) ^ (bfsStopRun v (n + 1) G t).bfs.unexplored.card
          ≤ lam * Real.exp (θ * ((bfsStopRun v (n + 1) G t).bfs.queue.length : ℝ)) * Real.exp (1 - lam) :=
            mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ = (lam * Real.exp (1 - lam)) *
            Real.exp (θ * ((bfsStopRun v (n + 1) G t).bfs.queue.length : ℝ)) := by ring
  have hind : ∀ t : ℕ,
      binomExp n p (fun G => if (bfsStopRun v (n + 1) G t).stopped then (0 : ℝ)
        else Real.exp (θ * bfsStopY v (n + 1) G t)) ≤
      (lam * Real.exp (1 - lam)) ^ t * Real.exp θ := by
    intro t; induction t with
    | zero =>
      simp only [pow_zero, one_mul]
      refine (binomExp_mono fun G => ?_).trans (by rw [binomExp_const])
      split_ifs
      · exact le_of_lt (Real.exp_pos θ)
      · simp [bfsStopY, bfsStopRun, bfsStopInit, bfsInit]
    | succ t ih =>
      calc _ ≤ (lam * Real.exp (1 - lam)) *
              binomExp n p (fun G => if (bfsStopRun v (n + 1) G t).stopped then (0 : ℝ)
                else Real.exp (θ * bfsStopY v (n + 1) G t)) := hstep t
        _ ≤ (lam * Real.exp (1 - lam)) * ((lam * Real.exp (1 - lam)) ^ t * Real.exp θ) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (lam * Real.exp (1 - lam)) ^ (t + 1) * Real.exp θ := by rw [pow_succ]; ring
  have hmarkov := markov_binom (n := n) (p := p) (a := Real.exp θ) (Real.exp_pos θ)
    (f := fun G => if (bfsStopRun v (n + 1) G k).stopped then (0 : ℝ)
      else Real.exp (θ * bfsStopY v (n + 1) G k))
    (fun G => by split_ifs <;> positivity)
  have hmono : binomProb n p (fun G => k < (G.connectedComponentMk v).supp.ncard) ≤
      binomProb n p (fun G => Real.exp θ ≤
        if (bfsStopRun v (n + 1) G k).stopped then (0 : ℝ)
        else Real.exp (θ * bfsStopY v (n + 1) G k)) := by
    refine binomProb_mono fun G hgt => ?_
    have hall_alive : ∀ j ≤ k, 0 < bfsY v G j := fun j hj => by
      have hne : j < (G.connectedComponentMk v).supp.ncard := lt_of_le_of_lt hj hgt
      exact bfsY_pos_of_lt_comp_ncard v G j hne
    have hns_k : (bfsStopRun v (n + 1) G k).stopped = false := by
      have hlen_lt : ∀ j, (bfsRun v G j).queue.length < n + 1 := fun j => by
        have hnd := (bfsRun_inv v G j).nodup
        have := List.toFinset_card_of_nodup hnd
        have hle : (bfsRun v G j).queue.toFinset.card ≤ n := by
          calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := by simp
        omega
      have hstep_ns : ∀ m, m ≤ k → (bfsStopRun v (n + 1) G m).stopped = false := by
        intro m; induction m with
        | zero =>
          intro _; change decide (n + 1 ≤ 1) = false
          rw [decide_eq_false_iff_not]
          have := v.pos; omega
        | succ j ih =>
          intro hjk
          have hns_j := ih (by omega)
          have ⟨hbfs_j, _, _⟩ := bfsStopRun_not_stopped_eq v (n + 1) G j hns_j
          have hpos_next := hall_alive (j + 1) hjk
          have hlt_next := hlen_lt (j + 1)
          have hstep_eq : bfsStopRun v (n + 1) G (j + 1) =
              { bfs := bfsRun v G (j + 1)
                stopped := decide ((bfsRun v G (j + 1)).queue.length = 0 ∨
                  n + 1 ≤ (bfsRun v G (j + 1)).queue.length) } := by
            change bfsStopStep (n + 1) G (bfsStopRun v (n + 1) G j) = _
            simp only [bfsStopStep, hns_j, Bool.false_eq_true, ↓reduceIte, hbfs_j]
            rfl
          rw [hstep_eq, decide_eq_false_iff_not]; push Not
          exact ⟨Nat.ne_of_gt hpos_next, hlt_next⟩
      exact hstep_ns k le_rfl
    simp only [hns_k, Bool.false_eq_true, ↓reduceIte]
    have ⟨hbfs_k, hpos_k, _⟩ := bfsStopRun_not_stopped_eq v (n + 1) G k hns_k
    apply Real.exp_le_exp.mpr
    have : (1 : ℝ) ≤ (bfsStopY v (n + 1) G k : ℝ) := by unfold bfsStopY; exact_mod_cast hpos_k
    nlinarith
  exact hmono.trans (hmarkov.trans ((div_le_div_of_nonneg_right (hind k) (le_of_lt (Real.exp_pos θ))).trans_eq
    (mul_div_cancel_right₀ _ (ne_of_gt (Real.exp_pos θ)))))

/-! ### Nachmias–Peres (2010) critical upper bound `P(L₁ > A n^(2/3)) → 0` -/

/-- Truncated square drift lower bound: `E[min(Y_{t+1}, 2H)² - min(Y_t, 2H)²] ≥ (1/6) P(¬ stopped_t)`
for `H ≥ 6`, `t ≤ T₁`, `2 H (T₁ + H) ≤ n / 6`, `n ≥ 4`. -/
lemma binom_trunc_sq_tail_le (u H : ℕ) (hH : 6 ≤ H) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hup : (u : ℝ) * p ≤ 1) :
    binomMoment u p (fun j => if H + 1 ≤ j then 4 * (j : ℝ) ^ 2 else 0) ≤ 1 / 6 := by
  have hterm : ∀ j : ℕ, H + 1 ≤ j →
      (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j) * (4 * (j : ℝ) ^ 2) ≤
      8 / ((j - 2).factorial : ℝ) := by
    intro j hj
    have hj2 : 2 ≤ j := by omega
    have hch : (u.choose j : ℝ) ≤ (u : ℝ) ^ j / (j.factorial : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))]
      have h1 := Nat.descFactorial_eq_factorial_mul_choose u j
      have h2 := Nat.descFactorial_le_pow u j
      exact_mod_cast (by linarith : u.choose j * j.factorial ≤ u ^ j)
    have h1p : (1 - p) ^ (u - j) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)
    have hupj : ((u : ℝ) * p) ^ j ≤ 1 := pow_le_one₀ (by positivity) hup
    have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1 : ℕ) : ℝ) * ((j - 2).factorial : ℝ) := by
      have hnat : j.factorial = j * (j - 1) * (j - 2).factorial := by
        have h1 : j = (j - 1) + 1 := by omega
        have h2 : j - 1 = (j - 2) + 1 := by omega
        calc j.factorial = ((j - 1) + 1).factorial := by rw [← h1]
          _ = ((j - 1) + 1) * (j - 1).factorial := Nat.factorial_succ _
          _ = j * ((j - 2) + 1).factorial := by rw [← h1]; conv_rhs => rw [← h2]
          _ = j * (((j - 2) + 1) * (j - 2).factorial) := by rw [Nat.factorial_succ]
          _ = j * (j - 1) * (j - 2).factorial := by rw [← h2]; ring
      exact_mod_cast hnat
    have hj_ineq : (j : ℝ) ≤ 2 * ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * (j - 1))
    calc (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j) * (4 * (j : ℝ) ^ 2)
        ≤ (u.choose j : ℝ) * p ^ j * 1 * (4 * (j : ℝ) ^ 2) := by
          gcongr
      _ ≤ ((u : ℝ) ^ j / (j.factorial : ℝ)) * p ^ j * (4 * (j : ℝ) ^ 2) := by
          rw [mul_one]; gcongr
      _ = ((u : ℝ) * p) ^ j * (4 * (j : ℝ) ^ 2 / (j.factorial : ℝ)) := by rw [mul_pow]; ring
      _ ≤ 1 * (4 * (j : ℝ) ^ 2 / (j.factorial : ℝ)) := by gcongr
      _ = 4 * (j : ℝ) ^ 2 / ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * ((j - 2).factorial : ℝ)) := by
          rw [one_mul, hfac]
      _ ≤ 8 / ((j - 2).factorial : ℝ) := by
          have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
          have hjm1_pos : (0 : ℝ) < (j - 1 : ℕ) := by exact_mod_cast (by omega : 0 < j - 1)
          have hjm2_pos : (0 : ℝ) < (j - 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
          rw [div_le_div_iff₀ (by positivity) hjm2_pos]
          nlinarith
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / ((H - 1 + k).factorial : ℝ)) ≤
      2 / ((H - 1).factorial : ℝ) := by
    intro m
    have hfac_ge : ∀ k : ℕ, (H - 1).factorial * 2 ^ k ≤ (H - 1 + k).factorial := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [show H - 1 + (k + 1) = (H - 1 + k) + 1 by omega, Nat.factorial_succ, pow_succ]
        have h2 : 2 ≤ (H - 1 + k) + 1 := by omega
        calc (H - 1).factorial * (2 ^ k * 2) = 2 * ((H - 1).factorial * 2 ^ k) := by ring
          _ ≤ ((H - 1 + k) + 1) * (H - 1 + k).factorial := Nat.mul_le_mul h2 ih
    calc ∑ k ∈ Finset.range m, (1 / ((H - 1 + k).factorial : ℝ))
        ≤ ∑ k ∈ Finset.range m, (1 / ((H - 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hpos1 : (0 : ℝ) < ((H - 1).factorial : ℝ) * 2 ^ k := by positivity
          have hcast : ((H - 1).factorial : ℝ) * 2 ^ k ≤ ((H - 1 + k).factorial : ℝ) := by
            exact_mod_cast hfac_ge k
          calc 1 / ((H - 1 + k).factorial : ℝ)
              ≤ 1 / (((H - 1).factorial : ℝ) * 2 ^ k) :=
                one_div_le_one_div_of_le hpos1 hcast
            _ = (1 / ((H - 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
                rw [one_div_pow]; field_simp
      _ = (1 / ((H - 1).factorial : ℝ)) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k :=
          (Finset.mul_sum ..).symm
      _ ≤ (1 / ((H - 1).factorial : ℝ)) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
          have : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m := by ring
          linarith
      _ = 2 / ((H - 1).factorial : ℝ) := by ring
  unfold binomMoment
  calc ∑ j ∈ Finset.range (u + 1), (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j) *
          (if H + 1 ≤ j then 4 * (j : ℝ) ^ 2 else 0)
      ≤ ∑ j ∈ (Finset.range (u + 1)).filter (fun j => H + 1 ≤ j), 8 / ((j - 2).factorial : ℝ) := by
        rw [show ∑ j ∈ Finset.range (u + 1), (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j) *
              (if H + 1 ≤ j then 4 * (j : ℝ) ^ 2 else 0) =
            ∑ j ∈ (Finset.range (u + 1)).filter (fun j => H + 1 ≤ j),
              (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j) * (4 * (j : ℝ) ^ 2) by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring]
        exact Finset.sum_le_sum fun j hj => hterm j (Finset.mem_filter.mp hj).2
    _ ≤ ∑ k ∈ Finset.range (u + 1), 8 * (1 / ((H - 1 + k).factorial : ℝ)) := by
        have hsub : ∑ j ∈ (Finset.range (u + 1)).filter (fun j => H + 1 ≤ j), 8 / ((j - 2).factorial : ℝ) =
            ∑ k ∈ ((Finset.range (u + 1)).filter (fun j => H + 1 ≤ j)).image (fun j => j - (H + 1)),
              8 * (1 / ((H - 1 + k).factorial : ℝ)) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hge := (Finset.mem_filter.mp hj).2
            rw [show H - 1 + (j - (H + 1)) = j - 2 by omega]; ring
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            dsimp only at heq
            omega
        rw [hsub]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hge := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega)
    _ = 8 * ∑ k ∈ Finset.range (u + 1), (1 / ((H - 1 + k).factorial : ℝ)) :=
        (Finset.mul_sum ..).symm
    _ ≤ 8 * (2 / ((H - 1).factorial : ℝ)) := mul_le_mul_of_nonneg_left (hgeom (u + 1)) (by norm_num)
    _ = 16 / ((H - 1).factorial : ℝ) := by ring
    _ ≤ 1 / 6 := by
        have h120 : (120 : ℝ) ≤ ((H - 1).factorial : ℝ) := by
          have : Nat.factorial 5 ≤ (H - 1).factorial := Nat.factorial_le (by omega)
          exact_mod_cast (by norm_num [Nat.factorial] at this; exact this)
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
        linarith

/-- Hitting-time survival bound for critical BFS: `P(¬ stopped_{T1}) ≤ 12 H / T1`. -/
lemma critical_surv1_le {n H T1 : ℕ} (hn4 : 4 ≤ n) (hH6 : 6 ≤ H) (hT1_ge1 : 1 ≤ T1)
    (h2HT1H : 2 * (H : ℝ) * ((T1 : ℝ) + (H : ℝ)) ≤ (n : ℝ) / 6)
    (hT1H_le : (T1 : ℝ) + (H : ℝ) ≤ (n : ℝ) / 4)
    (v : Fin n)
    (hexpY_le : ∀ t : ℕ, binomExp n (criticalEdgeProbability n) (fun G => (bfsStopY v H G t : ℝ)) ≤ 1) :
    binomProb n (criticalEdgeProbability n) (fun G => (bfsStopRun v H G T1).stopped = false) ≤
      12 * (H : ℝ) / (T1 : ℝ) := by
  let p := criticalEdgeProbability n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp_val : (p : ℝ) = 1 / (n : ℝ) := by
    dsimp [p]; unfold criticalEdgeProbability; rw [dite_eq_right (by omega : n ≠ 0)]
  let f : ℕ → ℝ := fun y => ((min y (2 * H) : ℕ) : ℝ) ^ 2
  have hdrift : ∀ t < T1,
      (1 / 6 : ℝ) * binomProb n p (fun G => (bfsStopRun v H G t).stopped = false) ≤
        binomExp n p (fun G => f (bfsStopY v H G (t + 1))) -
        binomExp n p (fun G => f (bfsStopY v H G t)) := by
    intro t ht
    have hdiff_eq : binomExp n p (fun G => f (bfsStopY v H G (t + 1))) -
          binomExp n p (fun G => f (bfsStopY v H G t)) =
        binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
          (if (bfsStopRun v H G t).stopped then (0 : ℝ)
           else f (bfsStopY v H G t - 1 + bfsStopNew v H G t) - f (bfsStopY v H G t))) := by
      rw [binomExp_sub]
      refine binomExp_congr fun G => ?_
      have hy := bfsStopY_succ v H G t
      cases hs : (bfsStopRun v H G t).stopped with
      | true => simp [hy, hs]
      | false => simp [hy, hs]
    rw [hdiff_eq]
    let g_raw : ℕ → ℕ → ℝ := fun y j => ((y : ℝ) - 1 + j) ^ 2 - (y : ℝ) ^ 2
    let g_tail : ℕ → ℝ := fun j => if H + 1 ≤ j then 4 * (j : ℝ) ^ 2 else 0
    have hpt : ∀ G : SimpleGraph (Fin n),
        (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
          (if (bfsStopRun v H G t).stopped then (0 : ℝ)
           else g_raw (bfsStopY v H G t) (bfsStopNew v H G t)) -
        (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
          (if (bfsStopRun v H G t).stopped then (0 : ℝ)
           else g_tail (bfsStopNew v H G t)) ≤
        (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
          (if (bfsStopRun v H G t).stopped then (0 : ℝ)
           else f (bfsStopY v H G t - 1 + bfsStopNew v H G t) - f (bfsStopY v H G t)) := by
      intro G
      cases hs : (bfsStopRun v H G t).stopped with
      | true => simp
      | false =>
        have ⟨_, hpos, hltH⟩ := bfsStopRun_not_stopped_eq v H G t hs
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        have hfy : f (bfsStopY v H G t) = (bfsStopY v H G t : ℝ) ^ 2 := by
          dsimp [f]
          have hle : bfsStopY v H G t ≤ 2 * H := by unfold bfsStopY; omega
          rw [min_eq_left hle]
        rw [hfy]; dsimp [g_raw, g_tail]
        by_cases hj : H + 1 ≤ bfsStopNew v H G t
        · rw [ite_eq_left hj]
          have hfnn : 0 ≤ f (bfsStopY v H G t - 1 + bfsStopNew v H G t) := sq_nonneg _
          have hyr : (bfsStopY v H G t : ℝ) ≤ (H : ℝ) := by unfold bfsStopY; exact_mod_cast le_of_lt hltH
          have hxr : (H : ℝ) ≤ (bfsStopNew v H G t : ℝ) := by exact_mod_cast (by omega : H ≤ bfsStopNew v H G t)
          have hy1 : (1 : ℝ) ≤ (bfsStopY v H G t : ℝ) := by unfold bfsStopY; exact_mod_cast hpos
          have hsq_aux : ∀ yR xR hR : ℝ, 1 ≤ yR → yR ≤ hR → hR ≤ xR →
              (yR - 1 + xR) ^ 2 ≤ 4 * xR ^ 2 := fun yR xR hR hy1 hyh hhx => by
            have h1 : yR - 1 + xR ≤ 2 * xR := by linarith
            have h2 : 0 ≤ yR - 1 + xR := by linarith
            have h3 : (yR - 1 + xR) * (yR - 1 + xR) ≤ (2 * xR) * (2 * xR) :=
              mul_le_mul h1 h1 h2 (by linarith)
            linarith
          have hstep_sq := hsq_aux (bfsStopY v H G t : ℝ) (bfsStopNew v H G t : ℝ) (H : ℝ) hy1 hyr hxr
          linarith only [hfnn, hstep_sq]
        · rw [ite_eq_right hj, sub_zero]
          have hle2H : bfsStopY v H G t - 1 + bfsStopNew v H G t ≤ 2 * H := by
            unfold bfsStopY; omega
          have hfn : f (bfsStopY v H G t - 1 + bfsStopNew v H G t) =
              ((bfsStopY v H G t : ℝ) - 1 + bfsStopNew v H G t) ^ 2 := by
            dsimp [f]; rw [min_eq_left hle2H]; unfold bfsStopY
            rw [Nat.cast_add, Nat.cast_sub hpos, Nat.cast_one]
          rw [hfn]
    have hraw_alg : ∀ (s : Bool) (y x : ℕ),
        (if s = true then (0 : ℝ) else 1) * (if s = true then (0 : ℝ) else ((y : ℝ) - 1 + x) ^ 2 - (y : ℝ) ^ 2) =
        (if s = true then (0 : ℝ) else 1) * (if s = true then (0 : ℝ) else (x : ℝ) ^ 2) +
        (if s = true then (0 : ℝ) else 2 * ((y : ℝ) - 1)) * (if s = true then (0 : ℝ) else (x : ℝ)) +
        (if s = true then (0 : ℝ) else 1 - 2 * (y : ℝ)) := by
      intro s y x; cases s
      · simp; ring
      · simp
    have hcomb_pt : ∀ (s : Bool) (y m2 m1 mt : ℝ),
        (if s = true then (0 : ℝ) else 1) * (if s = true then (0 : ℝ) else m2) +
        (if s = true then (0 : ℝ) else 2 * (y - 1)) * (if s = true then (0 : ℝ) else m1) +
        (if s = true then (0 : ℝ) else 1 - 2 * y) -
        (if s = true then (0 : ℝ) else 1) * (if s = true then (0 : ℝ) else mt) =
        (if s = true then (0 : ℝ) else m2 + 2 * (y - 1) * m1 + (1 - 2 * y) - mt) := by
      intro s y m2 m1 mt; cases s
      · simp
      · simp
    have hdrift_alg : ∀ (up p1 y tail : ℝ),
        3 / 4 ≤ up → 3 / 4 ≤ p1 → 0 ≤ y → 2 * y * (1 - up) ≤ 1 / 6 → tail ≤ 1 / 6 →
        1 / 6 ≤ (up * p1 + up ^ 2) + 2 * (y - 1) * up + (1 - 2 * y) - tail := by
      intro up p1 y tail h1 h3 _ h2y ht
      have hvar : (1 / 2 : ℝ) ≤ up * p1 := by
        have := mul_le_mul h1 h3 (by norm_num : (0 : ℝ) ≤ 3 / 4) (by linarith)
        linarith
      have hsq : 0 ≤ (up - 1) ^ 2 := sq_nonneg _
      linarith
    have hlow : (1 / 6 : ℝ) * binomProb n p (fun G => (bfsStopRun v H G t).stopped = false) ≤
        binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
          (if (bfsStopRun v H G t).stopped then (0 : ℝ) else g_raw (bfsStopY v H G t) (bfsStopNew v H G t))) -
        binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
          (if (bfsStopRun v H G t).stopped then (0 : ℝ) else g_tail (bfsStopNew v H G t))) := by
      have hdeq :
          binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
            (if (bfsStopRun v H G t).stopped then (0 : ℝ) else g_raw (bfsStopY v H G t) (bfsStopNew v H G t))) -
          binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
            (if (bfsStopRun v H G t).stopped then (0 : ℝ) else g_tail (bfsStopNew v H G t))) =
          binomExp n p (fun G => if (bfsStopRun v H G t).stopped then (0 : ℝ) else
            binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) (fun j => (j : ℝ) ^ 2) +
            2 * ((bfsStopY v H G t : ℝ) - 1) * binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) (fun j => (j : ℝ)) +
            (1 - 2 * (bfsStopY v H G t : ℝ)) -
            binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) g_tail) := by
        have hd1 :
            binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
              (if (bfsStopRun v H G t).stopped then (0 : ℝ) else g_raw (bfsStopY v H G t) (bfsStopNew v H G t))) =
            binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
              (if (bfsStopRun v H G t).stopped then (0 : ℝ) else (bfsStopNew v H G t : ℝ) ^ 2)) +
            binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 2 * ((bfsStopY v H G t : ℝ) - 1)) *
              (if (bfsStopRun v H G t).stopped then (0 : ℝ) else (bfsStopNew v H G t : ℝ))) +
            binomExp n p (fun G => if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1 - 2 * (bfsStopY v H G t : ℝ)) := by
          rw [binomExp_add, binomExp_add]
          exact binomExp_congr fun G => hraw_alg (bfsStopRun v H G t).stopped (bfsStopY v H G t) (bfsStopNew v H G t)
        rw [hd1]
        rw [bfsStop_tower_masked v H p t (fun _ => 1) (fun j => (j : ℝ) ^ 2)]
        have ht2 : binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 2 * ((bfsStopY v H G t : ℝ) - 1)) *
              (if (bfsStopRun v H G t).stopped then (0 : ℝ) else (bfsStopNew v H G t : ℝ))) =
            binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 2 * ((bfsStopY v H G t : ℝ) - 1)) *
              (if (bfsStopRun v H G t).stopped then (0 : ℝ)
               else binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) (fun j => (j : ℝ)))) :=
          bfsStop_tower_masked v H p t (fun st => 2 * ((st.bfs.queue.length : ℝ) - 1)) (fun j => (j : ℝ))
        rw [ht2]
        rw [bfsStop_tower_masked v H p t (fun _ => 1) g_tail]
        rw [binomExp_add, binomExp_add, binomExp_sub]
        exact binomExp_congr fun G => hcomb_pt (bfsStopRun v H G t).stopped (bfsStopY v H G t : ℝ)
          (binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) (fun j => (j : ℝ) ^ 2))
          (binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) (fun j => (j : ℝ)))
          (binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) g_tail)
      rw [hdeq, binomExp_mul_not_stopped]
      refine binomExp_mono fun G => ?_
      cases hs : (bfsStopRun v H G t).stopped with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, binomMoment_sq, binomMoment_id]
        have ⟨hbfs_t, hpos_t, hltH_t⟩ := bfsStopRun_not_stopped_eq v H G t hs
        have hcard_eq : (bfsStopRun v H G t).bfs.unexplored.card + t + bfsStopY v H G t = n := by
          have hc := bfsRun_unexp_card v G t (by unfold bfsY; rw [← hbfs_t]; exact hpos_t)
          unfold bfsY at hc; unfold bfsStopY; rwa [hbfs_t]
        set u := (bfsStopRun v H G t).bfs.unexplored.card
        set y := bfsStopY v H G t
        have hup : (u : ℝ) * (p : ℝ) ≤ 1 := by
          rw [hp_val, mul_one_div, div_le_one hn_pos]; exact_mod_cast (by omega : u ≤ n)
        have htail := binom_trunc_sq_tail_le u H hH6 p.2.1 p.2.2 hup
        have hup_lb : (3 / 4 : ℝ) ≤ (u : ℝ) * (p : ℝ) := by
          rw [hp_val, mul_one_div, le_div_iff₀ hn_pos]
          have hcr : (u : ℝ) = (n : ℝ) - (t : ℝ) - (y : ℝ) := by
            have : (u : ℝ) + (t : ℝ) + (y : ℝ) = n := by exact_mod_cast hcard_eq
            linarith
          have htr : (t : ℝ) ≤ T1 := by exact_mod_cast le_of_lt ht
          have hyr : (y : ℝ) ≤ H := by exact_mod_cast le_of_lt hltH_t
          linarith
        have h1p_lb : (3 / 4 : ℝ) ≤ 1 - (p : ℝ) := by
          rw [hp_val]
          have : (1 : ℝ) / n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn4)
          linarith
        have h2y_ub : 2 * (y : ℝ) * (1 - (u : ℝ) * (p : ℝ)) ≤ 1 / 6 := by
          have heq : 1 - (u : ℝ) * (p : ℝ) = ((t : ℝ) + (y : ℝ)) / n := by
            rw [hp_val]
            have : (u : ℝ) + (t : ℝ) + (y : ℝ) = n := by exact_mod_cast hcard_eq
            field_simp; linarith
          rw [heq, mul_div_assoc', div_le_iff₀ hn_pos]
          have hyr : (y : ℝ) ≤ H := by exact_mod_cast le_of_lt hltH_t
          have htr : (t : ℝ) ≤ T1 := by exact_mod_cast le_of_lt ht
          have hm1 : 2 * (y : ℝ) * ((t : ℝ) + (y : ℝ)) ≤ 2 * (H : ℝ) * ((T1 : ℝ) + (H : ℝ)) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          linarith
        exact hdrift_alg ((u : ℝ) * (p : ℝ)) (1 - (p : ℝ)) (y : ℝ)
          (binomMoment u (p : ℝ) g_tail) hup_lb h1p_lb (Nat.cast_nonneg _) h2y_ub htail
    refine hlow.trans ?_
    rw [binomExp_sub]
    exact binomExp_mono hpt
  have hsum : (1 / 6 : ℝ) * (T1 : ℝ) * binomProb n p (fun G => (bfsStopRun v H G T1).stopped = false) ≤
      binomExp n p (fun G => f (bfsStopY v H G T1)) := by
    have htele : ∑ t ∈ Finset.range T1,
        (binomExp n p (fun G => f (bfsStopY v H G (t + 1))) -
         binomExp n p (fun G => f (bfsStopY v H G t))) =
        binomExp n p (fun G => f (bfsStopY v H G T1)) -
        binomExp n p (fun G => f (bfsStopY v H G 0)) :=
      Finset.sum_range_sub (fun t => binomExp n p (fun G => f (bfsStopY v H G t))) T1
    have h0_nn : 0 ≤ binomExp n p (fun G => f (bfsStopY v H G 0)) := binomExp_nonneg fun _ => sq_nonneg _
    have hlb : ∑ _t ∈ Finset.range T1,
        ((1 / 6 : ℝ) * binomProb n p (fun G => (bfsStopRun v H G T1).stopped = false)) ≤
        ∑ t ∈ Finset.range T1, (1 / 6 : ℝ) * binomProb n p (fun G => (bfsStopRun v H G t).stopped = false) := by
      refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (binomProb_mono fun G hns => ?_) (by norm_num)
      cases hs : (bfsStopRun v H G t).stopped with
      | false => rfl
      | true =>
        have := bfsStopRun_stopped_mono v H G (le_of_lt (Finset.mem_range.mp ht)) hs
        rw [this, hs] at hns; cases hns
    calc (1 / 6 : ℝ) * (T1 : ℝ) * binomProb n p (fun G => (bfsStopRun v H G T1).stopped = false)
        = ∑ _t ∈ Finset.range T1, ((1 / 6 : ℝ) * binomProb n p (fun G => (bfsStopRun v H G T1).stopped = false)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ Finset.range T1, (1 / 6 : ℝ) * binomProb n p (fun G => (bfsStopRun v H G t).stopped = false) := hlb
      _ ≤ ∑ t ∈ Finset.range T1, (binomExp n p (fun G => f (bfsStopY v H G (t + 1))) -
            binomExp n p (fun G => f (bfsStopY v H G t))) :=
          Finset.sum_le_sum fun t ht => hdrift t (Finset.mem_range.mp ht)
      _ = binomExp n p (fun G => f (bfsStopY v H G T1)) - binomExp n p (fun G => f (bfsStopY v H G 0)) := htele
      _ ≤ binomExp n p (fun G => f (bfsStopY v H G T1)) := by linarith
  have hf_ub : binomExp n p (fun G => f (bfsStopY v H G T1)) ≤ 2 * (H : ℝ) := by
    calc binomExp n p (fun G => f (bfsStopY v H G T1))
        ≤ binomExp n p (fun G => 2 * (H : ℝ) * (bfsStopY v H G T1 : ℝ)) :=
          binomExp_mono fun G => by
            dsimp [f]
            have h1 : ((min (bfsStopY v H G T1) (2 * H) : ℕ) : ℝ) ≤ 2 * (H : ℝ) := by
              exact_mod_cast Nat.min_le_right _ _
            have h2 : ((min (bfsStopY v H G T1) (2 * H) : ℕ) : ℝ) ≤ (bfsStopY v H G T1 : ℝ) := by
              exact_mod_cast Nat.min_le_left _ _
            have hnn : 0 ≤ ((min (bfsStopY v H G T1) (2 * H) : ℕ) : ℝ) := Nat.cast_nonneg _
            have hm := mul_le_mul h1 h2 hnn (by positivity)
            linarith [sq ((min (bfsStopY v H G T1) (2 * H) : ℕ) : ℝ)]
      _ = 2 * (H : ℝ) * binomExp n p (fun G => (bfsStopY v H G T1 : ℝ)) := by
          unfold binomExp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G _ => by ring
      _ ≤ 2 * (H : ℝ) * 1 := mul_le_mul_of_nonneg_left (hexpY_le T1) (by positivity)
      _ = 2 * (H : ℝ) := mul_one _
  have hT1_pos : (0 : ℝ) < T1 := by exact_mod_cast hT1_ge1
  rw [le_div_iff₀ hT1_pos]
  linarith

/-- Exponential survival decay on `[T0, T0 + k]` for critical stopped BFS. -/
lemma critical_survT_exp_le {n H T0 : ℕ} (hn : 0 < n) (hT0_le_n : T0 ≤ n) (v : Fin n) (k : ℕ) :
    let p := criticalEdgeProbability n
    let θ : ℝ := (T0 : ℝ) / (2 * (n : ℝ))
    binomExp n p (fun G => if (bfsStopRun v H G (T0 + k)).stopped then (0 : ℝ)
        else Real.exp (θ * bfsStopY v H G (T0 + k))) ≤
      Real.exp (-((k : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)))) *
        binomExp n p (fun G => if (bfsStopRun v H G T0).stopped then (0 : ℝ)
          else Real.exp (θ * bfsStopY v H G T0)) := by
  intro p θ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hp_val : (p : ℝ) = 1 / (n : ℝ) := by
    dsimp [p]; unfold criticalEdgeProbability; rw [dite_eq_right (Nat.ne_of_gt hn)]
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]; rw [div_le_one (by positivity)]
    have : (T0 : ℝ) ≤ n := by exact_mod_cast hT0_le_n
    linarith
  have hstep_exp : ∀ t, T0 ≤ t →
      binomExp n p (fun G => if (bfsStopRun v H G (t + 1)).stopped then (0 : ℝ)
          else Real.exp (θ * bfsStopY v H G (t + 1))) ≤
        Real.exp (-((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2))) *
          binomExp n p (fun G => if (bfsStopRun v H G t).stopped then (0 : ℝ)
            else Real.exp (θ * bfsStopY v H G t)) := by
    intro t ht
    have hpt : ∀ G : SimpleGraph (Fin n),
        (if (bfsStopRun v H G (t + 1)).stopped then (0 : ℝ)
          else Real.exp (θ * bfsStopY v H G (t + 1))) ≤
        (if (bfsStopRun v H G t).stopped then (0 : ℝ)
          else Real.exp (θ * ((bfsStopY v H G t : ℝ) - 1))) *
        (if (bfsStopRun v H G t).stopped then Real.exp 0
          else Real.exp (θ * bfsStopNew v H G t)) := by
      intro G
      cases hs : (bfsStopRun v H G t).stopped with
      | true =>
        have heq := bfsStopRun_stopped_mono v H G (Nat.le_succ t) hs
        simp [heq, hs]
      | false =>
        have ⟨_, hpos, _⟩ := bfsStopRun_not_stopped_eq v H G t hs
        have hy := bfsStopY_succ v H G t
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hy ⊢
        rw [← Real.exp_add, show θ * ((bfsStopY v H G t : ℝ) - 1) + θ * (bfsStopNew v H G t : ℝ) =
            θ * (bfsStopY v H G (t + 1) : ℝ) by
          rw [hy]
          change θ * (((bfsStopRun v H G t).bfs.queue.length : ℝ) - 1) + θ * (bfsStopNew v H G t : ℝ) =
            θ * (((bfsStopRun v H G t).bfs.queue.length - 1 + bfsStopNew v H G t : ℕ) : ℝ)
          rw [Nat.cast_add, Nat.cast_sub hpos, Nat.cast_one]; ring]
        split_ifs
        · exact le_of_lt (Real.exp_pos _)
        · exact le_rfl
    refine (binomExp_mono hpt).trans ?_
    have htm := bfsStop_tower_masked v H p t
      (fun st => Real.exp (θ * ((st.bfs.queue.length : ℝ) - 1)))
      (fun j => Real.exp (θ * j))
    have hlhs_e : binomExp n p (fun G =>
          (if (bfsStopRun v H G t).stopped then (0 : ℝ) else Real.exp (θ * ((bfsStopY v H G t : ℝ) - 1))) *
          (if (bfsStopRun v H G t).stopped then Real.exp 0 else Real.exp (θ * (bfsStopNew v H G t : ℝ)))) =
        binomExp n p (fun G =>
          (if (bfsStopRun v H G t).stopped then (0 : ℝ) else Real.exp (θ * (((bfsStopRun v H G t).bfs.queue.length : ℝ) - 1))) *
          (if (bfsStopRun v H G t).stopped then (0 : ℝ) else Real.exp (θ * (bfsStopNew v H G t : ℝ)))) :=
      binomExp_congr fun G => by cases (bfsStopRun v H G t).stopped <;> simp [bfsStopY]
    rw [hlhs_e, htm]
    rw [show Real.exp (-((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2))) *
        binomExp n p (fun G => if (bfsStopRun v H G t).stopped then (0 : ℝ)
          else Real.exp (θ * bfsStopY v H G t)) =
      binomExp n p (fun G => Real.exp (-((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2))) *
        (if (bfsStopRun v H G t).stopped then (0 : ℝ)
          else Real.exp (θ * bfsStopY v H G t))) by
      unfold binomExp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G _ => by ring]
    refine binomExp_mono fun G => ?_
    cases hs : (bfsStopRun v H G t).stopped with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, binomMoment_exp]
      have ⟨hbfs_t, hpos_t, _⟩ := bfsStopRun_not_stopped_eq v H G t hs
      have hcard_eq : (bfsStopRun v H G t).bfs.unexplored.card + t + bfsStopY v H G t = n := by
        have hc := bfsRun_unexp_card v G t (by unfold bfsY; rw [← hbfs_t]; exact hpos_t)
        unfold bfsY at hc; unfold bfsStopY; rwa [hbfs_t]
      have hu_le : ((bfsStopRun v H G t).bfs.unexplored.card : ℝ) ≤ (n : ℝ) - T0 := by
        have : (bfsStopRun v H G t).bfs.unexplored.card + T0 ≤ n := by omega
        have : ((bfsStopRun v H G t).bfs.unexplored.card : ℝ) + T0 ≤ n := by exact_mod_cast this
        linarith
      have heθ_ub : Real.exp θ - 1 ≤ θ + θ ^ 2 := by linarith [exp_le_one_add_add_sq hθ0 hθ1]
      have heθ_nn : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
      have hpow_le : (1 + (p : ℝ) * (Real.exp θ - 1)) ^ (bfsStopRun v H G t).bfs.unexplored.card ≤
          Real.exp (((n : ℝ) - T0) / n * (θ + θ ^ 2)) := by
        have hnn : 0 ≤ 1 + (p : ℝ) * (Real.exp θ - 1) := by linarith [mul_nonneg p.2.1 heθ_nn]
        calc _ ≤ (Real.exp ((p : ℝ) * (Real.exp θ - 1))) ^ (bfsStopRun v H G t).bfs.unexplored.card :=
              pow_le_pow_left₀ hnn (by linarith [Real.add_one_le_exp ((p : ℝ) * (Real.exp θ - 1))]) _
          _ = Real.exp ((bfsStopRun v H G t).bfs.unexplored.card * ((p : ℝ) * (Real.exp θ - 1))) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (((n : ℝ) - T0) / n * (θ + θ ^ 2)) := by
              refine Real.exp_le_exp.mpr ?_
              rw [hp_val]
              have h1 : ((bfsStopRun v H G t).bfs.unexplored.card : ℝ) * (1 / n) ≤ ((n : ℝ) - T0) / n := by
                rw [mul_one_div]; exact div_le_div_of_nonneg_right hu_le (le_of_lt hn_pos)
              have hmul_eq : ((bfsStopRun v H G t).bfs.unexplored.card : ℝ) * (1 / n * (Real.exp θ - 1)) =
                  (((bfsStopRun v H G t).bfs.unexplored.card : ℝ) * (1 / n)) * (Real.exp θ - 1) := by ring
              rw [hmul_eq]
              have hnT0_nn : 0 ≤ ((n : ℝ) - T0) / n := by
                have hT0r : (T0 : ℝ) ≤ n := by exact_mod_cast hT0_le_n
                exact div_nonneg (by linarith) (le_of_lt hn_pos)
              exact mul_le_mul h1 heθ_ub heθ_nn hnT0_nn
      have hdrop : -θ + ((n : ℝ) - T0) / n * (θ + θ ^ 2) ≤ -((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) := by
        have h1 : ((n : ℝ) - T0) / n ≤ 1 := by
          rw [div_le_one hn_pos]; linarith [Nat.cast_nonneg (α := ℝ) T0]
        have h2 : ((n : ℝ) - T0) / n * θ ^ 2 ≤ θ ^ 2 := mul_le_of_le_one_left (sq_nonneg θ) h1
        have heq : -θ + ((n : ℝ) - T0) / n * θ + θ ^ 2 = -((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) := by
          dsimp [θ]; field_simp; ring
        linarith
      calc Real.exp (θ * ((bfsStopRun v H G t).bfs.queue.length - 1 : ℝ)) *
            (1 + (p : ℝ) * (Real.exp θ - 1)) ^ (bfsStopRun v H G t).bfs.unexplored.card
          ≤ Real.exp (θ * ((bfsStopRun v H G t).bfs.queue.length - 1 : ℝ)) *
            Real.exp (((n : ℝ) - T0) / n * (θ + θ ^ 2)) :=
            mul_le_mul_of_nonneg_left hpow_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-θ + ((n : ℝ) - T0) / n * (θ + θ ^ 2)) *
            Real.exp (θ * (bfsStopRun v H G t).bfs.queue.length) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2))) *
            Real.exp (θ * (bfsStopRun v H G t).bfs.queue.length) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdrop) (le_of_lt (Real.exp_pos _))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show T0 + (k + 1) = (T0 + k) + 1 by omega]
    refine (hstep_exp (T0 + k) (by omega)).trans ?_
    calc _ ≤ Real.exp (-((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2))) *
          (Real.exp (-((k : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)))) * _) :=
          mul_le_mul_of_nonneg_left ih (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(((k + 1 : ℕ) : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)))) * _ := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Combine per-vertex component tail bound into `P(L₂ ≤ T) ≥ 1 - ε` via Markov on `N_T`. -/
lemma critical_upper_combine {n H T : ℕ} {A ε : ℝ} (hn_pos : (0 : ℝ) < n)
    (hA_pos : 0 < A) (hT_ge : A * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (T : ℝ))
    (hH_lb : Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (H : ℝ))
    (hn_eq : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ))
    (hA_term1 : 1 / A ^ (3 / 2 : ℝ) ≤ ε / 2)
    (hA_term2 : 2304 * Real.exp (-(A ^ 3 / 512)) ≤ ε / 2)
    (hprob_hitH : ∀ v : Fin n,
      binomProb n (criticalEdgeProbability n) (fun G => (bfsStopRun v H G T).stopped = true ∧ H ≤ bfsStopY v H G T) ≤
        1 / (H : ℝ))
    (hprob_survT : ∀ v : Fin n,
      binomProb n (criticalEdgeProbability n) (fun G => (bfsStopRun v H G T).stopped = false) ≤
        (2304 * A / (n : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-(A ^ 3 / 512))) :
    1 - ε ≤ criticalProbability n (fun G => secondLargestComponentOrder G ≤ T) := by
  let p := criticalEdgeProbability n
  have hvertex_tail : ∀ v : Fin n,
      binomProb n p (fun G => T < (G.connectedComponentMk v).supp.ncard) ≤
        1 / (H : ℝ) + (2304 * A / (n : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-(A ^ 3 / 512)) := fun v => by
    have hsub : ∀ G : SimpleGraph (Fin n),
        T < (G.connectedComponentMk v).supp.ncard →
        ((bfsStopRun v H G T).stopped = true ∧ H ≤ bfsStopY v H G T) ∨
        (bfsStopRun v H G T).stopped = false := by
      intro G hgt
      cases hs : (bfsStopRun v H G T).stopped with
      | false => exact Or.inr rfl
      | true =>
        left; refine ⟨rfl, ?_⟩
        by_contra hltH
        have hall_pos : ∀ j ≤ T, 0 < bfsY v G j := fun j hj =>
          bfsY_pos_of_lt_comp_ncard v G j (lt_of_le_of_lt hj hgt)
        have hstop_ge : ∀ t ≤ T, (bfsStopRun v H G t).stopped = true → H ≤ bfsStopY v H G t := by
          intro t; induction t with
          | zero =>
            intro _ hs0
            have hH1 : H ≤ 1 := by simpa [bfsStopRun, bfsStopInit] using hs0
            have hy1 : 1 ≤ bfsStopY v H G 0 := by simp [bfsStopY, bfsStopRun, bfsStopInit, bfsInit]
            omega
          | succ t ih =>
            intro hle hst1
            cases hst : (bfsStopRun v H G t).stopped with
            | true =>
              have heq := bfsStopRun_stopped_mono v H G (Nat.le_succ t) hst
              rw [bfsStopY, heq]; exact ih (by omega) hst
            | false =>
              have ⟨hbfs_t, _, _⟩ := bfsStopRun_not_stopped_eq v H G t hst
              have hcond : (bfsRun v G (t + 1)).queue.length = 0 ∨
                  H ≤ (bfsRun v G (t + 1)).queue.length := by
                have hst' : (bfsStopStep H G (bfsStopRun v H G t)).stopped = true := hst1
                simp only [bfsStopStep, hst, Bool.false_eq_true, ↓reduceIte, hbfs_t] at hst'
                exact of_decide_eq_true hst'
              have h0 : (bfsRun v G (t + 1)).queue.length ≠ 0 := Nat.ne_of_gt (hall_pos (t + 1) hle)
              have hgeH := hcond.resolve_left h0
              have heq_bfs : (bfsStopRun v H G (t + 1)).bfs = bfsRun v G (t + 1) := by
                change (bfsStopStep H G (bfsStopRun v H G t)).bfs = _
                simp [bfsStopStep, hst, hbfs_t]; rfl
              rw [bfsStopY, heq_bfs]; exact hgeH
        exact hltH (hstop_ge T le_rfl hs)
    exact (binomProb_mono hsub).trans ((binomProb_union_le ..).trans
      (add_le_add (hprob_hitH v) (hprob_survT v)))
  let NT : SimpleGraph (Fin n) → ℝ := fun G =>
    ∑ v : Fin n, @ite ℝ (T < (G.connectedComponentMk v).supp.ncard) (Classical.propDecidable _) 1 0
  have hNT_exp : binomExp n p NT ≤
      (n : ℝ) * (1 / (H : ℝ) + (2304 * A / (n : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-(A ^ 3 / 512))) := by
    have hcomm : binomExp n p NT = ∑ v : Fin n,
        binomProb n p (fun G => T < (G.connectedComponentMk v).supp.ncard) := by
      simp_rw [← binomExp_indicator]
      unfold binomExp NT; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hcomm]
    calc ∑ v : Fin n, binomProb n p (fun G => T < (G.connectedComponentMk v).supp.ncard)
        ≤ ∑ _v : Fin n, (1 / (H : ℝ) + (2304 * A / (n : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-(A ^ 3 / 512))) :=
          Finset.sum_le_sum fun v _ => hvertex_tail v
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbad_sub : ∀ G : SimpleGraph (Fin n),
      T < secondLargestComponentOrder G → (T : ℝ) ≤ NT G := by
    intro G hTlt
    obtain ⟨C₁, _, _, hC₁, _⟩ := exists_two_gt_of_lt_secondLargest G T hTlt
    let : DecidablePred (fun v : Fin n => G.connectedComponentMk v = C₁) :=
      fun _ => Classical.propDecidable _
    let S : Finset (Fin n) := Finset.univ.filter (fun v => G.connectedComponentMk v = C₁)
    have hS_eq : (S : Set (Fin n)) = C₁.supp := by
      ext v; simp [S, SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hS_card : S.card = C₁.supp.ncard := by
      rw [← hS_eq, Set.ncard_coe_finset]
    have hsub_ind : ∀ v ∈ S,
        @ite ℝ (T < (G.connectedComponentMk v).supp.ncard) (Classical.propDecidable _) 1 0 = 1 := by
      intro v hv
      have heq : G.connectedComponentMk v = C₁ := (Finset.mem_filter.mp hv).2
      rw [ite_eq_left (heq ▸ hC₁)]
    calc (T : ℝ) ≤ (C₁.supp.ncard : ℝ) := by exact_mod_cast le_of_lt hC₁
      _ = (S.card : ℝ) := by rw [hS_card]
      _ = ∑ v ∈ S,
            @ite ℝ (T < (G.connectedComponentMk v).supp.ncard) (Classical.propDecidable _) 1 0 := by
          rw [Finset.sum_congr rfl hsub_ind, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ NT G := Finset.sum_le_univ_sum_of_nonneg fun v => by split_ifs <;> norm_num
  have hbad_le : binomProb n p (fun G => T < secondLargestComponentOrder G) ≤ ε := by
    have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT_ge
    refine (binomProb_mono hbad_sub).trans ?_
    refine (markov_binom hT_pos (fun G => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)).trans ?_
    refine (div_le_div_of_nonneg_right hNT_exp (le_of_lt hT_pos)).trans ?_
    have hratio : (n : ℝ) / (T : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / A := by
      calc (n : ℝ) / (T : ℝ) ≤ (n : ℝ) / (A * (n : ℝ) ^ (2 / 3 : ℝ)) :=
            div_le_div_of_nonneg_left (le_of_lt hn_pos) (by positivity) hT_ge
        _ = ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) / (A * (n : ℝ) ^ (2 / 3 : ℝ)) := by
            rw [← hn_eq]
        _ = (n : ℝ) ^ (1 / 3 : ℝ) / A := by
            have : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
            field_simp
    have h1 : (n : ℝ) / (T : ℝ) * (1 / (H : ℝ)) ≤ 1 / A ^ (3 / 2 : ℝ) := by
      have hA32 : A * Real.sqrt A = A ^ (3 / 2 : ℝ) := by
        calc A * Real.sqrt A = A ^ (1 : ℝ) * A ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = A ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hA_pos ..).symm
          _ = A ^ (3 / 2 : ℝ) := by norm_num
      calc (n : ℝ) / (T : ℝ) * (1 / (H : ℝ))
          ≤ ((n : ℝ) ^ (1 / 3 : ℝ) / A) * (1 / (Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ))) :=
            mul_le_mul hratio (one_div_le_one_div_of_le (by positivity) hH_lb) (by positivity) (by positivity)
        _ = 1 / (A * Real.sqrt A) := by
            have : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
            field_simp
        _ = 1 / A ^ (3 / 2 : ℝ) := by rw [hA32]
    have h2 : (n : ℝ) / (T : ℝ) * ((2304 * A / (n : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-(A ^ 3 / 512))) ≤
        2304 * Real.exp (-(A ^ 3 / 512)) := by
      calc _ ≤ ((n : ℝ) ^ (1 / 3 : ℝ) / A) *
              ((2304 * A / (n : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-(A ^ 3 / 512))) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = 2304 * Real.exp (-(A ^ 3 / 512)) := by
            have : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
            field_simp
    rw [mul_div_right_comm, mul_add]
    linarith
  have hcompl := binomProb_compl n p (fun G => T < secondLargestComponentOrder G)
  have heq_ev : binomProb n p (fun G => ¬ T < secondLargestComponentOrder G) =
      criticalProbability n (fun G => secondLargestComponentOrder G ≤ T) := by
    change binomProb n p _ = binomProb n p _
    congr 1; ext G; exact not_lt
  linarith

private lemma critical_expY_le {n H : ℕ} (hn_pos : (0 : ℝ) < n)
    (v : Fin n) (t : ℕ) :
    binomExp n (criticalEdgeProbability n) (fun G => (bfsStopY v H G t : ℝ)) ≤ 1 := by
  let p := criticalEdgeProbability n
  have hp_val : (p : ℝ) = 1 / (n : ℝ) := by
    have hn_ne : n ≠ 0 := by
      intro h0; subst h0; simp at hn_pos
    simp [p, criticalEdgeProbability, hn_ne]
  induction t with
  | zero =>
    simp [show ∀ G : SimpleGraph (Fin n), (bfsStopY v H G 0 : ℝ) = 1 from fun G => by
      simp [bfsStopY, bfsStopRun, bfsStopInit, bfsInit], binomExp_const]
  | succ t ih =>
    refine le_trans ?_ ih
    have hdiff : ∀ G : SimpleGraph (Fin n),
        (bfsStopY v H G (t + 1) : ℝ) = (bfsStopY v H G t : ℝ) +
          (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
            (if (bfsStopRun v H G t).stopped then (0 : ℝ) else (bfsStopNew v H G t : ℝ) - 1) := by
      intro G
      have hy := bfsStopY_succ v H G t
      cases hs : (bfsStopRun v H G t).stopped with
      | true => simp [hy, hs]
      | false =>
        have ⟨_, hpos, _⟩ := bfsStopRun_not_stopped_eq v H G t hs
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hy ⊢
        rw [hy]
        change (((bfsStopRun v H G t).bfs.queue.length - 1 + bfsStopNew v H G t : ℕ) : ℝ) = _
        rw [Nat.cast_add, Nat.cast_sub hpos, Nat.cast_one]; unfold bfsStopY; ring
    simp_rw [hdiff]
    have hadd : binomExp n p (fun G => (bfsStopY v H G t : ℝ) +
          (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
            (if (bfsStopRun v H G t).stopped then (0 : ℝ) else (bfsStopNew v H G t : ℝ) - 1)) =
        binomExp n p (fun G => (bfsStopY v H G t : ℝ)) +
        binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
            (if (bfsStopRun v H G t).stopped then (0 : ℝ) else (bfsStopNew v H G t : ℝ) - 1)) := by
      unfold binomExp; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun G _ => by ring
    rw [hadd]
    have hstep_le : binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
          (if (bfsStopRun v H G t).stopped then (0 : ℝ) else (bfsStopNew v H G t : ℝ) - 1)) ≤ 0 := by
      have htower := bfsStop_tower v H p t (fun st => if st.stopped then (0 : ℝ) else 1) (fun j => (j : ℝ) - 1)
      have hlhs_eq : binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
            (if (bfsStopRun v H G t).stopped then (0 : ℝ) else (bfsStopNew v H G t : ℝ) - 1)) =
          binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
            (if (bfsStopRun v H G t).stopped then ((0 : ℕ) : ℝ) - 1 else (bfsStopNew v H G t : ℝ) - 1)) := by
        unfold binomExp; refine Finset.sum_congr rfl fun G _ => ?_
        by_cases hs : (bfsStopRun v H G t).stopped = true <;> simp [hs]
      calc binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
              (if (bfsStopRun v H G t).stopped then (0 : ℝ) else (bfsStopNew v H G t : ℝ) - 1))
          = binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
              (if (bfsStopRun v H G t).stopped then ((0 : ℕ) : ℝ) - 1 else (bfsStopNew v H G t : ℝ) - 1)) := hlhs_eq
        _ = binomExp n p (fun G => (if (bfsStopRun v H G t).stopped then (0 : ℝ) else 1) *
              (if (bfsStopRun v H G t).stopped then ((0 : ℕ) : ℝ) - 1
               else binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) (fun j => (j : ℝ) - 1))) := htower
        _ ≤ binomExp n p (fun _ => 0) := by
            refine binomExp_mono fun G => ?_
            cases hs : (bfsStopRun v H G t).stopped with
            | true => simp
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
              have hlin : binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) (fun j => (j : ℝ) - 1) =
                  binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) (fun j => (j : ℝ)) -
                  binomMoment (bfsStopRun v H G t).bfs.unexplored.card (p : ℝ) (fun _ => 1) := by
                unfold binomMoment; rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
              rw [hlin, binomMoment_id, binomMoment_const, hp_val]
              have hu_le : ((bfsStopRun v H G t).bfs.unexplored.card : ℝ) ≤ n := by
                calc _ ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) := by exact_mod_cast Finset.card_le_univ _
                  _ = n := by simp
              have : ((bfsStopRun v H G t).bfs.unexplored.card : ℝ) * (1 / n) ≤ 1 := by
                rw [mul_one_div, div_le_one hn_pos]; exact hu_le
              linarith
        _ = 0 := binomExp_const n p 0
    linarith

private lemma critical_survT_prob_le {n H T T0 T1 : ℕ} {A : ℝ}
    (hn_pos : (0 : ℝ) < n) (hn_ne : n ≠ 0) (hA64 : 64 ≤ A) (hA_pos : 0 < A)
    (hn23_eq : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))
    (hn_eq : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ))
    (hH_le : (H : ℝ) ≤ 2 * Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ))
    (hT0_ge : (A / 4) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (T0 : ℝ))
    (hT0_le : (T0 : ℝ) ≤ A * (n : ℝ) ^ (2 / 3 : ℝ))
    (hT0_le_diff : T0 ≤ T - T0) (hT0_le_T : T0 ≤ T) (hT0_le_n : T0 ≤ n)
    (hT1_ge : (n : ℝ) ^ (2 / 3 : ℝ) / (96 * Real.sqrt A) ≤ (T1 : ℝ))
    (hT1_le_T0 : T1 ≤ T0)
    (v : Fin n)
    (hprob_surv1 : binomProb n (criticalEdgeProbability n)
        (fun G => (bfsStopRun v H G T1).stopped = false) ≤ 12 * (H : ℝ) / (T1 : ℝ)) :
    binomProb n (criticalEdgeProbability n) (fun G => (bfsStopRun v H G T).stopped = false) ≤
      (2304 * A / (n : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-(A ^ 3 / 512)) := by
  let p := criticalEdgeProbability n
  let θ : ℝ := (T0 : ℝ) / (2 * (n : ℝ))
  have hθ0 : 0 ≤ θ := by positivity
  have hind : ∀ k : ℕ,
      binomExp n p (fun G => if (bfsStopRun v H G (T0 + k)).stopped then (0 : ℝ)
          else Real.exp (θ * bfsStopY v H G (T0 + k))) ≤
        Real.exp (-((k : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)))) *
          binomExp n p (fun G => if (bfsStopRun v H G T0).stopped then (0 : ℝ)
            else Real.exp (θ * bfsStopY v H G T0)) :=
    fun k => critical_survT_exp_le (Nat.pos_of_ne_zero hn_ne) hT0_le_n v k
  have hT0_exp_ub : binomExp n p (fun G => if (bfsStopRun v H G T0).stopped then (0 : ℝ)
        else Real.exp (θ * bfsStopY v H G T0)) ≤
      Real.exp (θ * H) * binomProb n p (fun G => (bfsStopRun v H G T0).stopped = false) := by
    rw [binomExp_mul_not_stopped]
    refine binomExp_mono fun G => ?_
    cases hs : (bfsStopRun v H G T0).stopped with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨_, _, hltH⟩ := bfsStopRun_not_stopped_eq v H G T0 hs
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ0)
      unfold bfsStopY; exact_mod_cast le_of_lt hltH
  have hsurv_mono : binomProb n p (fun G => (bfsStopRun v H G T0).stopped = false) ≤
      binomProb n p (fun G => (bfsStopRun v H G T1).stopped = false) := by
    refine binomProb_mono fun G hns => ?_
    cases hs : (bfsStopRun v H G T1).stopped with
    | false => rfl
    | true =>
      have := bfsStopRun_stopped_mono v H G hT1_le_T0 hs
      rw [this, hs] at hns; cases hns
  have hsurv_T0 : binomProb n p (fun G => (bfsStopRun v H G T0).stopped = false) ≤
      2304 * A / (n : ℝ) ^ (1 / 3 : ℝ) := by
    refine (hsurv_mono.trans hprob_surv1).trans ?_
    calc 12 * (H : ℝ) / (T1 : ℝ)
        ≤ 12 * (2 * Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ)) /
            ((n : ℝ) ^ (2 / 3 : ℝ) / (96 * Real.sqrt A)) := by
          gcongr
      _ = 2304 * (Real.sqrt A) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) := by
          field_simp; ring
      _ = 2304 * A / (n : ℝ) ^ (1 / 3 : ℝ) := by
          rw [Real.sq_sqrt (le_of_lt hA_pos), hn23_eq]
          have : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
          field_simp
  have hθH_drop : θ * (H : ℝ) - ((T - T0 : ℕ) : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) ≤
      -(A ^ 3 / 512) := by
    have hθH_ub : θ * (H : ℝ) ≤ A ^ (3 / 2 : ℝ) := by
      have hA32 : A * Real.sqrt A = A ^ (3 / 2 : ℝ) := by
        calc A * Real.sqrt A = A ^ (1 : ℝ) * A ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = A ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hA_pos ..).symm
          _ = A ^ (3 / 2 : ℝ) := by norm_num
      calc θ * (H : ℝ)
          ≤ (A * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * n)) *
              (2 * Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ)) := by
            dsimp [θ]; gcongr
        _ = (A * Real.sqrt A) * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) / n := by ring
        _ = A ^ (3 / 2 : ℝ) := by rw [hA32, ← hn_eq]; field_simp
    have hT0_lb : A ^ 3 / 256 ≤ ((T - T0 : ℕ) : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) := by
      have hdiff_ge : (T0 : ℝ) ≤ ((T - T0 : ℕ) : ℝ) := by exact_mod_cast hT0_le_diff
      have hT03 : (A / 4) ^ 3 * (n : ℝ) ^ 2 ≤ (T0 : ℝ) ^ 3 := by
        have : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (le_of_lt hn_pos)]
          norm_num
        calc (A / 4) ^ 3 * (n : ℝ) ^ 2 = ((A / 4) * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
              rw [mul_pow, this]
          _ ≤ (T0 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hT0_ge 3
      calc A ^ 3 / 256 = ((A / 4) ^ 3 * (n : ℝ) ^ 2) / (4 * (n : ℝ) ^ 2) := by field_simp; ring
        _ ≤ (T0 : ℝ) ^ 3 / (4 * (n : ℝ) ^ 2) := div_le_div_of_nonneg_right hT03 (by positivity)
        _ = (T0 : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) := by ring
        _ ≤ ((T - T0 : ℕ) : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hdiff_ge (by positivity)
    have hA_dom : A ^ (3 / 2 : ℝ) ≤ A ^ 3 / 512 := by
      have h512 : (512 : ℝ) ≤ A ^ (3 / 2 : ℝ) := by
        have hp := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64) hA64 (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have h64 : (64 : ℝ) ^ (3 / 2 : ℝ) = 512 := by
          rw [show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
          norm_num
        linarith
      have hsq : A ^ (3 / 2 : ℝ) * A ^ (3 / 2 : ℝ) = A ^ 3 := by
        rw [← Real.rpow_add hA_pos]; norm_num
      have hm := mul_le_mul_of_nonneg_right h512 (Real.rpow_nonneg (le_of_lt hA_pos) (3 / 2 : ℝ))
      linarith only [hm, hsq]
    linarith
  have hT_eq : T0 + (T - T0) = T := by omega
  calc binomProb n p (fun G => (bfsStopRun v H G T).stopped = false)
      ≤ binomExp n p (fun G => if (bfsStopRun v H G T).stopped then (0 : ℝ)
          else Real.exp (θ * bfsStopY v H G T)) := by
        have h1e := binomExp_mul_not_stopped (p := p) v H T 1
        rw [one_mul] at h1e
        rw [h1e]
        refine binomExp_mono fun G => ?_
        cases (bfsStopRun v H G T).stopped with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Real.one_le_exp (mul_nonneg hθ0 (Nat.cast_nonneg _))
    _ ≤ Real.exp (-(((T - T0 : ℕ) : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)))) *
          binomExp n p (fun G => if (bfsStopRun v H G T0).stopped then (0 : ℝ)
            else Real.exp (θ * bfsStopY v H G T0)) := by
        simpa [hT_eq] using hind (T - T0)
    _ ≤ Real.exp (-(((T - T0 : ℕ) : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)))) *
          (Real.exp (θ * H) * binomProb n p (fun G => (bfsStopRun v H G T0).stopped = false)) :=
        mul_le_mul_of_nonneg_left hT0_exp_ub (le_of_lt (Real.exp_pos _))
    _ = binomProb n p (fun G => (bfsStopRun v H G T0).stopped = false) *
          Real.exp (θ * H - ((T - T0 : ℕ) : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2))) := by
        rw [show θ * (H : ℝ) - ((T - T0 : ℕ) : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) =
          -((T - T0 : ℕ) : ℝ) * ((T0 : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) + θ * H by ring,
          Real.exp_add]; ring
    _ ≤ (2304 * A / (n : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-(A ^ 3 / 512)) :=
        mul_le_mul hsurv_T0 (Real.exp_le_exp.mpr hθH_drop) (le_of_lt (Real.exp_pos _)) (by positivity)

/-- Critical upper bound for `Erdos745`: for every `ε > 0`, there exist `C > 0` and `N`
such that for all `n ≥ N`, `P(L₁ ≤ C n^(2/3)) ≥ 1 - ε` (hence `P(L₂ ≤ C n^(2/3)) ≥ 1 - ε`). -/
lemma critical_upper :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      1 - ε ≤ criticalProbability n (fun G =>
        (secondLargestComponentOrder G : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  intro ε hε
  let A : ℝ := max 64 (max ((2 / ε) ^ (2 / 3 : ℝ))
    ((512 * Real.log (max 2 (4608 / ε))) ^ (1 / 3 : ℝ)))
  have hA64 : 64 ≤ A := le_max_left ..
  have hA_pos : 0 < A := by linarith
  have hA_term1 : 1 / A ^ (3 / 2 : ℝ) ≤ ε / 2 := by
    have h1 : (2 / ε) ^ (2 / 3 : ℝ) ≤ A := le_trans (le_max_left ..) (le_max_right ..)
    have h2 : 2 / ε ≤ A ^ (3 / 2 : ℝ) := by
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / ε),
        show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
      exact hp
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hA_pos _) (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_iff₀ hε).mp h2 |> fun h => by linarith
  have hA_term2 : 2304 * Real.exp (-(A ^ 3 / 512)) ≤ ε / 2 := by
    have hlog_nn : 0 ≤ Real.log (max 2 (4608 / ε)) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_left ..))
    have h1 : (512 * Real.log (max 2 (4608 / ε))) ^ (1 / 3 : ℝ) ≤ A :=
      le_trans (le_max_right ..) (le_max_right ..)
    have h2 : 512 * Real.log (max 2 (4608 / ε)) ≤ A ^ 3 := by
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 (by norm_num : (0 : ℝ) ≤ 3)
      rw [← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * 3 = 1 by norm_num,
        Real.rpow_one] at hp
      simpa [Real.rpow_natCast] using hp
    have h3 : 4608 / ε ≤ Real.exp (A ^ 3 / 512) := by
      have : Real.log (max 2 (4608 / ε)) ≤ A ^ 3 / 512 := by linarith
      calc 4608 / ε ≤ max 2 (4608 / ε) := le_max_right ..
        _ = Real.exp (Real.log (max 2 (4608 / ε))) := (Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left ..))).symm
        _ ≤ Real.exp (A ^ 3 / 512) := Real.exp_le_exp.mpr this
    rw [Real.exp_neg]
    calc 2304 * (Real.exp (A ^ 3 / 512))⁻¹
        ≤ 2304 * (4608 / ε)⁻¹ := mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) h3) (by norm_num)
      _ = ε / 2 := by field_simp; ring
  let N : ℕ := max 64 ⌈(96 * A) ^ 3⌉₊
  refine ⟨2 * A, by linarith, N, fun n hn => ?_⟩
  have hn64 : 64 ≤ n := le_trans (le_max_left ..) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : n ≠ 0 := by omega
  have hsqrtA : 8 ≤ Real.sqrt A := by
    rw [show (8 : ℝ) = Real.sqrt 64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hA64
  have hn13_ge : 96 * A ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hN2 : (96 * A) ^ 3 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right ..) hn)
    have hp := Real.rpow_le_rpow (by positivity) hN2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hcube : ((96 * A) ^ 3) ^ (1 / 3 : ℝ) = 96 * A := by
      rw [← Real.rpow_natCast (96 * A) 3, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hn13_ge4 : 4 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by linarith
  have hn23_eq : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hn_eq : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    conv_lhs => rw [show (n : ℝ) = (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hn_pos]; norm_num
  let p := criticalEdgeProbability n
  have hp_val : (p : ℝ) = 1 / (n : ℝ) := by simp [p, criticalEdgeProbability, hn_ne]
  let T : ℕ := ⌈A * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊
  let T0 : ℕ := T / 2
  let H : ℕ := ⌈Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ)⌉₊
  let T1 : ℕ := ⌊(n : ℝ) ^ (2 / 3 : ℝ) / (48 * Real.sqrt A)⌋₊
  have hAn23_ge : 16 ≤ A * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have : (16 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by rw [hn23_eq]; nlinarith
    nlinarith
  have hH_ge6 : 6 ≤ H := Nat.le_ceil _ |> fun h => by
    have : (6 : ℝ) ≤ Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ) := by nlinarith
    exact_mod_cast (this.trans h)
  have hH_le : (H : ℝ) ≤ 2 * Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ) by positivity)
    nlinarith
  have hT_ge : A * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  have hT_le : (T : ℝ) ≤ 2 * A * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ A * (n : ℝ) ^ (2 / 3 : ℝ) by positivity)
    linarith
  have hT0_ge : (A / 4) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (T0 : ℝ) := by
    have h1 : T ≤ 2 * T0 + 1 := by omega
    have h1r : (T : ℝ) ≤ 2 * (T0 : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hT0_le : (T0 : ℝ) ≤ A * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : 2 * T0 ≤ T := by omega
    have h1r : 2 * (T0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast h1
    linarith
  have hT0_le_diff : T0 ≤ T - T0 := by omega
  have hT0_le_n : T0 ≤ n := by
    have : (T0 : ℝ) ≤ n := by
      have : A ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by linarith
      nlinarith [hn_eq, Real.rpow_nonneg (le_of_lt hn_pos) (2 / 3 : ℝ)]
    exact_mod_cast this
  have hT1_lb_raw : 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) / (48 * Real.sqrt A) := by
    rw [le_div_iff₀ (by positivity)]
    have hsqA_le : Real.sqrt A ≤ A := by
      rw [Real.sqrt_le_iff]; exact ⟨le_of_lt hA_pos, by nlinarith⟩
    rw [hn23_eq]; nlinarith
  have hT1_ge : (n : ℝ) ^ (2 / 3 : ℝ) / (96 * Real.sqrt A) ≤ (T1 : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((n : ℝ) ^ (2 / 3 : ℝ) / (48 * Real.sqrt A))
    have hhalf : (n : ℝ) ^ (2 / 3 : ℝ) / (48 * Real.sqrt A) =
        2 * ((n : ℝ) ^ (2 / 3 : ℝ) / (96 * Real.sqrt A)) := by ring
    linarith
  have hT1_ge1 : 1 ≤ T1 := by
    have : (1 : ℝ) ≤ (T1 : ℝ) := by
      have : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) / (96 * Real.sqrt A) := by
        rw [show (n : ℝ) ^ (2 / 3 : ℝ) / (96 * Real.sqrt A) =
          ((n : ℝ) ^ (2 / 3 : ℝ) / (48 * Real.sqrt A)) / 2 by ring]
        linarith
      linarith
    exact_mod_cast this
  have hT1_le_real : (T1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) / (48 * Real.sqrt A) :=
    Nat.floor_le (by positivity)
  have hT1_le_T0 : T1 ≤ T0 := by
    have hle : (T1 : ℝ) ≤ (T0 : ℝ) := by
      calc (T1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) / (48 * Real.sqrt A) := hT1_le_real
        _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
            exact div_le_self (Real.rpow_nonneg (le_of_lt hn_pos) _) (by linarith)
        _ ≤ (A / 4) * (n : ℝ) ^ (2 / 3 : ℝ) := by
            have := Real.rpow_nonneg (le_of_lt hn_pos) (2 / 3 : ℝ); nlinarith
        _ ≤ (T0 : ℝ) := hT0_ge
    exact_mod_cast hle
  have h2HT1H : 2 * (H : ℝ) * ((T1 : ℝ) + (H : ℝ)) ≤ (n : ℝ) / 6 := by
    have hterm1 : 2 * (H : ℝ) * (T1 : ℝ) ≤ (n : ℝ) / 12 := by
      calc 2 * (H : ℝ) * (T1 : ℝ)
          ≤ 2 * (2 * Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ)) *
              ((n : ℝ) ^ (2 / 3 : ℝ) / (48 * Real.sqrt A)) := by
            gcongr
        _ = ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) / 12 := by field_simp; ring
        _ = (n : ℝ) / 12 := by rw [← hn_eq]
    have hterm2 : 2 * (H : ℝ) * (H : ℝ) ≤ (n : ℝ) / 12 := by
      calc 2 * (H : ℝ) * (H : ℝ)
          ≤ 2 * (2 * Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ)) *
              (2 * Real.sqrt A * (n : ℝ) ^ (1 / 3 : ℝ)) := by gcongr
        _ = 8 * (Real.sqrt A) ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ = 8 * A * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [Real.sq_sqrt (le_of_lt hA_pos), ← hn23_eq]
        _ ≤ ((n : ℝ) ^ (1 / 3 : ℝ) / 12) * (n : ℝ) ^ (2 / 3 : ℝ) := by
            gcongr; linarith
        _ = (n : ℝ) / 12 := by rw [div_mul_eq_mul_div, ← hn_eq]
    linarith
  have hT1H_le : (T1 : ℝ) + (H : ℝ) ≤ (n : ℝ) / 4 := by
    have : (6 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge6
    nlinarith
  -- Bound 1: E[bfsStopY v H G t] ≤ 1 for all t
  have hexpY_le : ∀ (v : Fin n) (t : ℕ),
      binomExp n p (fun G => (bfsStopY v H G t : ℝ)) ≤ 1 :=
    fun v t => critical_expY_le hn_pos v t
  -- Bound 2: P(stopped_T ∧ Y_T ≥ H) ≤ 1 / H
  have hprob_hitH : ∀ v : Fin n,
      binomProb n p (fun G => (bfsStopRun v H G T).stopped = true ∧ H ≤ bfsStopY v H G T) ≤
        1 / (H : ℝ) := fun v => by
    have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    refine (binomProb_mono (Q := fun G => (H : ℝ) ≤ (bfsStopY v H G T : ℝ)) fun G ⟨_, hge⟩ => by exact_mod_cast hge).trans ?_
    exact (markov_binom hH_pos (f := fun G => (bfsStopY v H G T : ℝ)) (fun G => Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_right (hexpY_le v T) (le_of_lt hH_pos))
  -- Bound 3: P(¬ stopped_{T1}) ≤ 12 H / T1
  have hprob_surv1 : ∀ v : Fin n,
      binomProb n p (fun G => (bfsStopRun v H G T1).stopped = false) ≤
        12 * (H : ℝ) / (T1 : ℝ) := fun v =>
    critical_surv1_le (by omega) hH_ge6 hT1_ge1 h2HT1H hT1H_le v (hexpY_le v)
  -- Bound 4: Exponential supermartingale on [T0, T]
  have hprob_survT : ∀ v : Fin n,
      binomProb n p (fun G => (bfsStopRun v H G T).stopped = false) ≤
        (2304 * A / (n : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-(A ^ 3 / 512)) := fun v =>
    critical_survT_prob_le hn_pos hn_ne hA64 hA_pos hn23_eq hn_eq hH_le hT0_ge hT0_le
      hT0_le_diff (Nat.div_le_self T 2) hT0_le_n hT1_ge hT1_le_T0 v (hprob_surv1 v)
  have hcomb := critical_upper_combine hn_pos hA_pos hT_ge (Nat.le_ceil _) hn_eq hA_term1 hA_term2 hprob_hitH hprob_survT
  exact hcomb.trans (binomProb_mono fun G hle =>
    (show (secondLargestComponentOrder G : ℝ) ≤ (T : ℝ) by exact_mod_cast hle).trans hT_le)

end JSP000613
