module

public import JSP000613.Model
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Perm

@[expose] public section

open Finset Real
open scoped BigOperators Nat Classical

namespace JSP000613

/-! ### Part 1: Pitman's double-counting proof of Cayley's formula -/

section Cayley

/-- Parent map induced by a newest-first list of directed edges `(parent, child)`. -/
def parentOf {s : ℕ} : List (Fin s × Fin s) → Fin s → Option (Fin s)
  | [] => fun _ => none
  | (u, r) :: rest => Function.update (parentOf rest) r (some u)

/-- Follow `parent` pointers up to `fuel` steps to find the root. -/
def rootWalk {s : ℕ} (p : Fin s → Option (Fin s)) : ℕ → Fin s → Fin s
  | 0, v => v
  | fuel + 1, v =>
    match p v with
    | none => v
    | some u => rootWalk p fuel u

/-- Valid Pitman insertion sequences (stored newest-first: head is last edge added). -/
inductive ValidPitman {s : ℕ} : List (Fin s × Fin s) → Prop
  | nil : ValidPitman []
  | cons {u r : Fin s} {rest : List (Fin s × Fin s)} :
      ValidPitman rest →
      parentOf rest r = none →
      rootWalk (parentOf rest) s u ≠ r →
      ValidPitman ((u, r) :: rest)

private lemma rootWalk_of_none {s : ℕ} {p : Fin s → Option (Fin s)} {v : Fin s}
    (h : p v = none) (k : ℕ) : rootWalk p k v = v := by
  cases k with
  | zero => rfl
  | succ k => simp [rootWalk, h]

private lemma rootWalk_add {s : ℕ} (p : Fin s → Option (Fin s)) (a b : ℕ) (v : Fin s) :
    rootWalk p (a + b) v = rootWalk p b (rootWalk p a v) := by
  induction a generalizing v with
  | zero => simp [rootWalk]
  | succ a iha =>
    rw [Nat.succ_add, rootWalk, rootWalk]
    cases hp : p v with
    | none =>
      simp only [rootWalk_of_none hp]
    | some u => exact iha u

private lemma parentOf_eq_some_iff_mem {s : ℕ} {l : List (Fin s × Fin s)}
    (hl : ValidPitman l) (u r : Fin s) :
    parentOf l r = some u ↔ (u, r) ∈ l := by
  induction hl generalizing u r with
  | nil => simp [parentOf]
  | @cons u' r' rest hrest hr_none _ ih =>
    simp only [parentOf, List.mem_cons, Prod.mk.injEq]
    by_cases hrr : r = r'
    · subst hrr
      simp only [Function.update_self, Option.some.injEq]
      constructor
      · intro h; exact Or.inl ⟨h.symm, trivial⟩
      · rintro (⟨h, _⟩ | hmem)
        · exact h.symm
        · have := (ih u r).mpr hmem; rw [hr_none] at this; cases this
    · rw [Function.update_of_ne hrr, ih u r]
      simp [hrr]

private lemma validPitman_ne {s : ℕ} {l : List (Fin s × Fin s)} (hl : ValidPitman l) :
    ∀ e ∈ l, e.1 ≠ e.2 := by
  induction hl with
  | nil => simp
  | @cons u r rest hrest hr_none hne ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · intro heq; dsimp at heq; subst heq
      exact hne (rootWalk_of_none hr_none s)
    · exact ih e hmem

private lemma validPitman_nodup_child {s : ℕ} {l : List (Fin s × Fin s)} (hl : ValidPitman l) :
    (l.map Prod.snd).Nodup := by
  induction hl with
  | nil => simp
  | @cons u r rest hrest hr_none _ ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih⟩
    rintro ⟨⟨u', r'⟩, hmem, rfl⟩
    have := (parentOf_eq_some_iff_mem hrest u' r').mpr hmem
    rw [hr_none] at this; cases this

/-- Root reachability and acyclicity invariant for a Pitman sequence. -/
private lemma validPitman_rootWalk_stable {s : ℕ} {l : List (Fin s × Fin s)}
    (hl : ValidPitman l) :
    ∀ v : Fin s,
      (∀ k, s ≤ k → rootWalk (parentOf l) k v = rootWalk (parentOf l) s v) ∧
      parentOf l (rootWalk (parentOf l) s v) = none := by
  have hno_cycle : ∀ (p : Fin s → Option (Fin s)),
      (∀ v, ∃ k, p (rootWalk p k v) = none) →
      (∀ v k₁ k₂, k₁ ≤ k₂ → p (rootWalk p k₁ v) = none → rootWalk p k₂ v = rootWalk p k₁ v) ∧
      (∀ v, p (rootWalk p s v) = none) := by
    intro p hterm
    have hstab : ∀ v k₁ k₂, k₁ ≤ k₂ → p (rootWalk p k₁ v) = none →
        rootWalk p k₂ v = rootWalk p k₁ v := by
      intro v k₁ k₂ hle hnone
      have : k₂ = k₁ + (k₂ - k₁) := by omega
      rw [this, rootWalk_add, rootWalk_of_none hnone]
    refine ⟨hstab, fun v => ?_⟩
    by_contra hne
    have hstep_ne : ∀ i ≤ s, p (rootWalk p i v) ≠ none := fun i hi h0 =>
      hne (by rw [hstab v i s hi h0]; exact h0)
    have hcard : Fintype.card (Fin s) < Fintype.card (Fin (s + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (s + 1) => rootWalk p i.1 v) hcard
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    let d := j.1 - i.1
    have hd : 0 < d := by omega
    let w := rootWalk p i.1 v
    have hper : rootWalk p d w = w := by
      have : j.1 = i.1 + d := by omega
      change rootWalk p d (rootWalk p i.1 v) = rootWalk p i.1 v
      rw [← rootWalk_add, ← this, heq]
    have hiter : ∀ q : ℕ, rootWalk p (q * d) w = w := by
      intro q; induction q with
      | zero => simp [rootWalk]
      | succ q ihq => rw [Nat.succ_mul, rootWalk_add, ihq, hper]
    obtain ⟨K, hK⟩ := hterm w
    have hfix := hstab w K ((K + 1) * d) (by nlinarith) hK
    rw [hiter (K + 1)] at hfix
    rw [← hfix] at hK
    exact hstep_ne i.1 (by omega) hK
  have hterm : ∀ v, ∃ k, parentOf l (rootWalk (parentOf l) k v) = none := by
    induction hl with
    | nil => intro v; exact ⟨0, rfl⟩
    | @cons u r rest hrest hr_none hne ih =>
      have ⟨hst, hs_none⟩ := hno_cycle (parentOf rest) ih
      let p' := Function.update (parentOf rest) r (some u)
      have hroot_r : ∀ w, rootWalk (parentOf rest) s w ≠ r →
          ∀ k, rootWalk p' k w = rootWalk (parentOf rest) k w := by
        intro w hw k
        induction k generalizing w with
        | zero => rfl
        | succ k ihk =>
          simp only [rootWalk, p']
          have hwr : w ≠ r := fun heq => by
            subst heq; exact hw (rootWalk_of_none hr_none s)
          rw [Function.update_of_ne hwr]
          cases hp : parentOf rest w with
          | none => rfl
          | some w' =>
            refine ihk w' fun heq' => ?_
            have h1 : rootWalk (parentOf rest) (s + 1) w = rootWalk (parentOf rest) s w' := by
              simp [rootWalk, hp]
            rw [hst w s (s + 1) (Nat.le_succ _) (hs_none w)] at h1
            exact hw (h1.trans heq')
      intro v
      change ∃ k, p' (rootWalk p' k v) = none
      by_cases hv : rootWalk (parentOf rest) s v = r
      · classical
        have hP : ∃ m, rootWalk (parentOf rest) m v = r := ⟨s, hv⟩
        let m := Nat.find hP
        have hms : m ≤ s := Nat.find_min' hP hv
        have hmr : rootWalk (parentOf rest) m v = r := Nat.find_spec hP
        have hmin : ∀ j < m, rootWalk (parentOf rest) j v ≠ r := fun j hj => Nat.find_min hP hj
        have hagree' : ∀ m k w, k ≤ m → rootWalk (parentOf rest) m w = r →
            (∀ j < m, rootWalk (parentOf rest) j w ≠ r) →
            rootWalk p' k w = rootWalk (parentOf rest) k w := by
          intro m
          induction m with
          | zero =>
            intro k w hk _ _
            have hk0 : k = 0 := by omega
            subst hk0
            rfl
          | succ m ihm =>
            intro k w hk hwm hminw
            cases k with
            | zero => rfl
            | succ k =>
              have h0 : w ≠ r := by simpa [rootWalk] using hminw 0 (by omega)
              simp only [rootWalk, p', Function.update_of_ne h0]
              cases hp : parentOf rest w with
              | none => rfl
              | some w' =>
                exact ihm k w' (by omega) (by simpa [rootWalk, hp] using hwm)
                  (fun j hj => by simpa [rootWalk, hp] using hminw (j + 1) (by omega))
        refine ⟨m + 1 + s, ?_⟩
        rw [rootWalk_add p' (m + 1) s v, rootWalk_add p' m 1 v,
          hagree' m m v le_rfl hmr hmin, hmr]
        simp only [rootWalk, p', Function.update_self]
        rw [hroot_r u hne s, Function.update_of_ne hne]
        exact hs_none u
      · refine ⟨s, ?_⟩
        rw [hroot_r v hv s]
        change Function.update (parentOf rest) r (some u) _ = none
        rw [Function.update_of_ne hv]
        exact hs_none v
  have ⟨hst, hs_none⟩ := hno_cycle (parentOf l) hterm
  exact fun v => ⟨fun k hk => hst v s k hk (hs_none v), hs_none v⟩

/-- Roots of a Pitman sequence. -/
noncomputable def pitmanRoots {s : ℕ} (l : List (Fin s × Fin s)) : Finset (Fin s) := by
  classical
  exact Finset.univ.filter (fun v => parentOf l v = none)

private lemma card_pitmanRoots {s : ℕ} {l : List (Fin s × Fin s)} (hl : ValidPitman l) :
    (pitmanRoots l).card + l.length = s := by
  classical
  induction hl with
  | nil => simp [pitmanRoots, parentOf]
  | @cons u r rest hrest hr_none _ ih =>
    have hmem : r ∈ pitmanRoots rest := by simp [pitmanRoots, hr_none]
    have hupd : pitmanRoots ((u, r) :: rest) = (pitmanRoots rest).erase r := by
      ext v
      simp only [pitmanRoots, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, parentOf, Function.update_apply]
      by_cases hvr : v = r <;> simp [hvr]
    rw [hupd, Finset.card_erase_of_mem hmem, List.length_cons]
    have hpos : 0 < (pitmanRoots rest).card := Finset.card_pos.mpr ⟨r, hmem⟩
    omega

/-- Count of `ValidPitman` sequences of length `k` on `Fin s` (`k ≤ s - 1`). -/
private lemma card_validPitman {s k : ℕ} (hs : 1 ≤ s) (hk : k ≤ s - 1) :
    (Finset.univ.filter (fun l : List.Vector (Fin s × Fin s) k => ValidPitman l.1)).card =
      s ^ k * ((s - 1).factorial / (s - 1 - k).factorial) := by
  classical
  induction k with
  | zero =>
    simp only [pow_zero, Nat.sub_zero, one_mul]
    rw [Nat.div_self (Nat.factorial_pos _)]
    have h1 : (Finset.univ.filter (fun l : List.Vector (Fin s × Fin s) 0 => ValidPitman l.1)) =
        {List.Vector.nil} := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => List.Vector.eq_nil l, fun h => by subst h; exact ValidPitman.nil⟩
    rw [h1, Finset.card_singleton]
  | succ k ih =>
    let S_prev := Finset.univ.filter (fun l : List.Vector (Fin s × Fin s) k => ValidPitman l.1)
    let S_curr := Finset.univ.filter (fun l : List.Vector (Fin s × Fin s) (k + 1) => ValidPitman l.1)
    have hfib : S_curr.card = ∑ l ∈ S_prev,
        (Finset.univ.filter (fun ur : Fin s × Fin s =>
          parentOf l.1 ur.2 = none ∧ rootWalk (parentOf l.1) s ur.1 ≠ ur.2)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun l _ => ⟨l.tail, l.head⟩) ?_ ?_ ?_
      · intro l hl
        simp only [S_curr, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        rcases l with ⟨lst, hlen⟩
        cases lst with
        | nil => simp at hlen
        | cons hd tl =>
          change ValidPitman (hd :: tl) at hl
          cases hl with
          | cons hrest hr hne =>
            exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hne⟩⟩
      · intro l₁ _ l₂ _ heq
        simp only [Sigma.mk.inj_iff] at heq
        rw [← List.Vector.cons_head_tail l₁, ← List.Vector.cons_head_tail l₂,
          heq.1, eq_of_heq heq.2]
      · intro ⟨t, ur⟩ hmem
        simp only [Finset.mem_sigma, S_prev, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        refine ⟨List.Vector.cons ur t, ?_, ?_⟩
        · simp only [S_curr, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ValidPitman.cons hmem.1 hmem.2.1 hmem.2.2
        · simp
    rw [hfib]
    have hinner : ∀ l ∈ S_prev,
        (Finset.univ.filter (fun ur : Fin s × Fin s =>
          parentOf l.1 ur.2 = none ∧ rootWalk (parentOf l.1) s ur.1 ≠ ur.2)).card =
        s * (s - 1 - k) := by
      intro l hl
      simp only [S_prev, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hrc := card_pitmanRoots hl
      rw [l.2] at hrc
      have hsum_u :
          (Finset.univ.filter (fun ur : Fin s × Fin s =>
            parentOf l.1 ur.2 = none ∧ rootWalk (parentOf l.1) s ur.1 ≠ ur.2)).card =
          ∑ u : Fin s, ((pitmanRoots l.1).erase (rootWalk (parentOf l.1) s u)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun ur _ => ⟨ur.1, ur.2⟩) ?_ ?_ ?_
        · intro ur h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          simp only [Finset.mem_sigma, Finset.mem_erase, pitmanRoots, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨h.2.symm, h.1⟩
        · intro _ _ _ _ h; exact Prod.ext (Sigma.mk.inj h).1 (eq_of_heq (Sigma.mk.inj h).2)
        · intro ⟨u, r⟩ h
          simp only [Finset.mem_sigma, Finset.mem_erase, pitmanRoots, Finset.mem_filter,
            Finset.mem_univ, true_and] at h
          exact ⟨(u, r), by simp [h.1.symm, h.2], rfl⟩
      rw [hsum_u]
      have hval : ∀ u : Fin s, ((pitmanRoots l.1).erase (rootWalk (parentOf l.1) s u)).card = s - 1 - k := by
        intro u
        have hmem : rootWalk (parentOf l.1) s u ∈ pitmanRoots l.1 := by
          simp [pitmanRoots, (validPitman_rootWalk_stable hl u).2]
        rw [Finset.card_erase_of_mem hmem]; omega
      simp [hval]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, ih (by omega)]
    have hdiv : (s - 1).factorial / (s - 1 - k).factorial * (s - 1 - k) =
        (s - 1).factorial / (s - 1 - (k + 1)).factorial := by
      have hsub : s - 1 - k = (s - 1 - (k + 1)) + 1 := by omega
      have hd2 : (s - 1 - k).factorial ∣ (s - 1).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hfac : (s - 1 - k).factorial = (s - 1 - k) * (s - 1 - (k + 1)).factorial := by
        conv_lhs => rw [hsub, Nat.factorial_succ]
        rw [hsub]
      refine Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero _) ?_
      calc (s - 1).factorial / (s - 1 - k).factorial * (s - 1 - k) * (s - 1 - (k + 1)).factorial
          = (s - 1).factorial / (s - 1 - k).factorial * ((s - 1 - k) * (s - 1 - (k + 1)).factorial) := by ring
        _ = (s - 1).factorial / (s - 1 - k).factorial * (s - 1 - k).factorial := by rw [← hfac]
        _ = (s - 1).factorial := Nat.div_mul_cancel hd2
    calc s ^ k * ((s - 1).factorial / (s - 1 - k).factorial) * (s * (s - 1 - k))
        = (s ^ k * s) * ((s - 1).factorial / (s - 1 - k).factorial * (s - 1 - k)) := by ring
      _ = s ^ (k + 1) * ((s - 1).factorial / (s - 1 - (k + 1)).factorial) := by rw [← pow_succ, hdiv]

/-- Underlying undirected graph of a Pitman edge list. -/
noncomputable def pitmanGraph {s : ℕ} (l : List (Fin s × Fin s)) : SimpleGraph (Fin s) :=
  SimpleGraph.fromEdgeSet ((l.map (fun e => s(e.1, e.2))).toFinset : Set (Sym2 (Fin s)))

private lemma pitmanGraph_adj {s : ℕ} {l : List (Fin s × Fin s)} (hl : ValidPitman l)
    {a b : Fin s} :
    (pitmanGraph l).Adj a b ↔ (a, b) ∈ l ∨ (b, a) ∈ l := by
  simp only [pitmanGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨⟨u, v⟩, hmem, heq⟩, _⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨⟨(a, b), h, rfl⟩, validPitman_ne hl (a, b) h⟩
    · exact ⟨⟨(b, a), h, Sym2.eq_swap⟩, (validPitman_ne hl (b, a) h).symm⟩

/-- Every valid Pitman sequence of length `s - 1` produces a tree with a unique root. -/
private lemma pitmanGraph_isTree {s : ℕ} (hs : 1 ≤ s) {l : List (Fin s × Fin s)}
    (hl : ValidPitman l) (hlen : l.length = s - 1) :
    (pitmanGraph l).IsTree ∧ (pitmanRoots l).card = 1 := by
  have hrc := card_pitmanRoots hl
  rw [hlen] at hrc
  have hroots1 : (pitmanRoots l).card = 1 := by omega
  obtain ⟨root, hroot_eq⟩ := Finset.card_eq_one.mp hroots1
  have hroot_all : ∀ v : Fin s, rootWalk (parentOf l) s v = root := fun v => by
    have hmem : rootWalk (parentOf l) s v ∈ pitmanRoots l := by
      simp [pitmanRoots, (validPitman_rootWalk_stable hl v).2]
    rw [hroot_eq, Finset.mem_singleton] at hmem; exact hmem
  have hreach_root : ∀ v : Fin s, (pitmanGraph l).Reachable v root := by
    intro v
    have hwalk : ∀ k w, (pitmanGraph l).Reachable w (rootWalk (parentOf l) k w) := by
      intro k; induction k with
      | zero => intro w; exact SimpleGraph.Reachable.refl w
      | succ k ihk =>
        intro w; simp only [rootWalk]
        cases hp : parentOf l w with
        | none => exact SimpleGraph.Reachable.refl w
        | some u =>
          exact ((pitmanGraph_adj hl).mpr (Or.inr ((parentOf_eq_some_iff_mem hl u w).mp hp))).reachable.trans (ihk u)
    simpa [hroot_all v] using hwalk s v
  have hconn : (pitmanGraph l).Connected := by
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    exact SimpleGraph.Connected.mk fun a b => (hreach_root a).trans (hreach_root b).symm
  have hcard_le : (pitmanGraph l).edgeSet.ncard ≤ s - 1 := by
    have hsub : (pitmanGraph l).edgeSet ⊆ ((l.map (fun e => s(e.1, e.2))).toFinset : Set _) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, pitmanGraph_adj hl] at he
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        exact he.elim (fun h => ⟨(a, b), h, rfl⟩) (fun h => ⟨(b, a), h, Sym2.eq_swap⟩)
    calc (pitmanGraph l).edgeSet.ncard
        ≤ ((l.map (fun e => s(e.1, e.2))).toFinset : Set _).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (l.map (fun e => s(e.1, e.2))).toFinset.card := Set.ncard_coe_finset _
      _ ≤ (l.map (fun e => s(e.1, e.2))).length := List.toFinset_card_le _
      _ = l.length := List.length_map _
      _ = s - 1 := hlen
  have hcard_ge : s - 1 ≤ (pitmanGraph l).edgeSet.ncard := by
    classical
    obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
    have hTe := hTtree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hTe
    have hmono : T.edgeSet.ncard ≤ (pitmanGraph l).edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hTle) (Set.toFinite _)
    omega
  refine ⟨(SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hconn, ?_⟩, hroots1⟩
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Every rooted tree `(T, root)` corresponds to exactly `(s - 1)!` valid Pitman sequences. -/
private lemma card_pitman_fiber {s : ℕ} (hs : 1 ≤ s) (T : SimpleGraph (Fin s))
    (hT : T.IsTree) (root : Fin s) :
    (Finset.univ.filter (fun l : List.Vector (Fin s × Fin s) (s - 1) =>
      ValidPitman l.1 ∧ pitmanGraph l.1 = T ∧ parentOf l.1 root = none)).card =
      (s - 1).factorial := by
  classical
  have htree_dist : ∀ {a b : Fin s} (p : T.Walk a b), p.IsPath → T.dist a b = p.length := by
    intro a b p hp
    obtain ⟨q, hq_len⟩ := (hT.connected a b).exists_walk_length_eq_dist
    have hbp : q.bypass.IsPath := q.bypass_isPath
    have huniq := (hT.existsUnique_path a b).unique hbp hp
    have h1 : p.length ≤ q.length := by rw [← huniq]; exact q.length_bypass_le_length
    have h2 : T.dist a b ≤ p.length := T.dist_le p
    omega
  have hdist_step : ∀ v : Fin s, v ≠ root →
      ∃! u : Fin s, T.Adj u v ∧ T.dist u root + 1 = T.dist v root := by
    intro v hv
    obtain ⟨p, hp_path, hp_uniq⟩ := hT.existsUnique_path v root
    cases p with
    | nil => exact (hv rfl).elim
    | @cons _ u _ hadj rest =>
      have hrest_path : rest.IsPath := hp_path.of_cons
      have hdu : T.dist u root = rest.length := htree_dist rest hrest_path
      have hdv : T.dist v root = rest.length + 1 := by
        simpa [SimpleGraph.Walk.length_cons] using htree_dist (SimpleGraph.Walk.cons hadj rest) hp_path
      refine ⟨u, ⟨hadj.symm, by omega⟩, ?_⟩
      intro u' ⟨hadj', hdist'⟩
      obtain ⟨q', hq'_path⟩ := (hT.connected u' root).exists_isPath
      have hlen_q' : q'.length = T.dist u' root := (htree_dist q' hq'_path).symm
      have hv_notin : v ∉ q'.support := fun hmem => by
        have := T.dist_le (q'.dropUntil v hmem)
        have hle := SimpleGraph.Walk.length_dropUntil_le_length q' hmem
        omega
      have hc_path : (SimpleGraph.Walk.cons hadj'.symm q').IsPath :=
        SimpleGraph.Walk.IsPath.cons hq'_path hv_notin
      have heq_walk := hp_uniq (SimpleGraph.Walk.cons hadj'.symm q') hc_path
      injection heq_walk
  let treeParent : Fin s → Option (Fin s) := fun v =>
    if h : v = root then none else some (hdist_step v h).choose
  let targetEdges : Finset (Fin s × Fin s) :=
    Finset.univ.filter (fun e => e.2 ≠ root ∧ treeParent e.2 = some e.1)
  have hcard_target : targetEdges.card = s - 1 := by
    have : targetEdges.card = (Finset.univ.erase root : Finset (Fin s)).card := by
      refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
      · intro e he
        simp only [targetEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact Finset.mem_erase.mpr ⟨he.1, Finset.mem_univ _⟩
      · intro e₁ he₁ e₂ he₂ h2
        simp only [targetEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        exact Prod.ext (Option.some.inj (by rw [← he₁.2, h2, he₂.2])) h2
      · intro v hv
        have hne := Finset.ne_of_mem_erase hv
        exact ⟨((hdist_step v hne).choose, v), by simp [targetEdges, treeParent, hne], rfl⟩
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_fin]
  have hsubset_valid : ∀ l : List (Fin s × Fin s), l.Nodup → (∀ e ∈ l, e ∈ targetEdges) →
      ValidPitman l := by
    intro l hnd hsub
    have hparent_sub : ∀ (m : List (Fin s × Fin s)), (∀ e ∈ m, e ∈ targetEdges) →
        ∀ v, parentOf m v = none ∨ parentOf m v = treeParent v := by
      intro m hm
      induction m with
      | nil => intro v; exact Or.inl rfl
      | cons e rest ih =>
        intro v; simp only [parentOf]
        by_cases hve : v = e.2
        · subst hve
          have := hm e (List.mem_cons_self ..)
          simp only [targetEdges, Finset.mem_filter, Finset.mem_univ, true_and] at this
          right; simp [this.2]
        · rw [Function.update_of_ne hve]
          exact ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)) v
    have hdist_mono : ∀ (m : List (Fin s × Fin s)), (∀ e ∈ m, e ∈ targetEdges) →
        ∀ v u, parentOf m v = some u → T.dist u root < T.dist v root := by
      intro m hm v u hpu
      rcases hparent_sub m hm v with h0 | heq
      · rw [h0] at hpu; cases hpu
      · rw [heq] at hpu
        have hne : v ≠ root := fun hr => by simp [treeParent, hr] at hpu
        simp only [treeParent, hne, dite_false, Option.some.injEq] at hpu
        subst hpu
        have := (hdist_step v hne).choose_spec.1.2; omega
    have hdist_walk_le : ∀ (m : List (Fin s × Fin s)), (∀ e ∈ m, e ∈ targetEdges) →
        ∀ k v, T.dist (rootWalk (parentOf m) k v) root ≤ T.dist v root := by
      intro m hm k; induction k with
      | zero => intro v; exact le_rfl
      | succ k ihk =>
        intro v; simp only [rootWalk]
        cases hp : parentOf m v with
        | none => exact le_rfl
        | some u => exact (ihk u).trans (le_of_lt (hdist_mono m hm v u hp))
    induction l with
    | nil => exact ValidPitman.nil
    | cons e rest ih =>
      rw [List.nodup_cons] at hnd
      have hrest_sub : ∀ x ∈ rest, x ∈ targetEdges := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have hrest_val := ih hnd.2 hrest_sub
      have he_mem := hsub e (List.mem_cons_self ..)
      simp only [targetEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_mem
      have hchild_none : parentOf rest e.2 = none := by
        by_contra hne
        obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp hne
        have hm' : (u', e.2) ∈ rest := (parentOf_eq_some_iff_mem hrest_val u' e.2).mp hu'
        have ht' := hrest_sub (u', e.2) hm'
        simp only [targetEdges, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
        have hu_eq : u' = e.1 := Option.some.inj (ht'.2.symm.trans he_mem.2)
        subst hu_eq; exact hnd.1 hm'
      have hdist_lt : T.dist e.1 root < T.dist e.2 root := by
        have htp := he_mem.2
        simp only [treeParent, he_mem.1, dite_false, Option.some.injEq] at htp
        rw [← htp]
        have := (hdist_step e.2 he_mem.1).choose_spec.1.2; omega
      have hno_hit : rootWalk (parentOf rest) s e.1 ≠ e.2 := fun heq => by
        have := hdist_walk_le rest hrest_sub s e.1; rw [heq] at this; omega
      exact ValidPitman.cons hrest_val hchild_none hno_hit
  have hfiber_iff : ∀ l : List.Vector (Fin s × Fin s) (s - 1),
      (ValidPitman l.1 ∧ pitmanGraph l.1 = T ∧ parentOf l.1 root = none) ↔
      (l.1.Nodup ∧ l.1.toFinset = targetEdges) := by
    intro l
    constructor
    · rintro ⟨hval, hgraph, hroot⟩
      have hnd : l.1.Nodup := (validPitman_nodup_child hval).of_map Prod.snd
      have hrc := card_pitmanRoots hval
      rw [l.2] at hrc
      have hroots : pitmanRoots l.1 = {root} := by
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show (pitmanRoots l.1).card = 1 by omega)
        have hrm : root ∈ pitmanRoots l.1 := by simp [pitmanRoots, hroot]
        rw [hr, Finset.mem_singleton] at hrm; subst hrm; exact hr
      have hroot_all : ∀ w : Fin s, rootWalk (parentOf l.1) s w = root := fun w => by
        have hm : rootWalk (parentOf l.1) s w ∈ pitmanRoots l.1 := by
          simp [pitmanRoots, (validPitman_rootWalk_stable hval w).2]
        rw [hroots, Finset.mem_singleton] at hm; exact hm
      -- Build the simple parent-chain path from any `w` to `root` in `T`, then deduce `parentOf l.1 = treeParent`!
      have hpeq_all : ∀ w : Fin s, parentOf l.1 w = treeParent w := by
        -- Build parent-chain walk together with its support invariant in 15 lines
        have hchain : ∀ k w, rootWalk (parentOf l.1) k w = root →
            ∃ p : T.Walk w root, p.IsPath ∧
              (∀ z ∈ p.support, ∃ j ≤ k, rootWalk (parentOf l.1) j w = z) ∧
              (∀ u (hu : parentOf l.1 w = some u), ∃ q, p = SimpleGraph.Walk.cons
                (by rw [← hgraph, pitmanGraph_adj hval]; exact Or.inr ((parentOf_eq_some_iff_mem hval u w).mp hu)) q) := by
          intro k
          induction k with
          | zero =>
            intro w hw; simp only [rootWalk] at hw; subst hw
            exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil,
              fun z hz => ⟨0, le_rfl, by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz.symm⟩,
              fun u hu => by rw [hroot] at hu; cases hu⟩
          | succ k ihk =>
            intro w hw
            by_cases hwr : w = root
            · subst hwr
              exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil,
                fun z hz => ⟨0, Nat.zero_le _, by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz.symm⟩,
                fun u hu => by rw [hroot] at hu; cases hu⟩
            · have hne_none : parentOf l.1 w ≠ none := fun hn => by
                have : w ∈ pitmanRoots l.1 := by simp [pitmanRoots, hn]
                rw [hroots, Finset.mem_singleton] at this; exact hwr this
              obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne_none
              have hwk : rootWalk (parentOf l.1) k u = root := by simpa [rootWalk, hu] using hw
              obtain ⟨q, hq_path, hq_supp, _⟩ := ihk u hwk
              have hadj : T.Adj w u := by
                rw [← hgraph, pitmanGraph_adj hval]
                exact Or.inr ((parentOf_eq_some_iff_mem hval u w).mp hu)
              have hw_notin : w ∉ q.support := fun hmem => by
                obtain ⟨j, _, hj⟩ := hq_supp w hmem
                have hcycle : rootWalk (parentOf l.1) (j + 1) w = w := by simp [rootWalk, hu, hj]
                have hiter : ∀ m : ℕ, rootWalk (parentOf l.1) (m * (j + 1)) w = w := by
                  intro m; induction m with
                  | zero => simp [rootWalk]
                  | succ m ihm => rw [Nat.succ_mul, rootWalk_add, ihm, hcycle]
                have hsle : s ≤ s * (j + 1) := by nlinarith
                have hstab := (validPitman_rootWalk_stable hval w).1 (s * (j + 1)) hsle
                rw [hiter s, hroot_all w] at hstab
                exact hwr hstab
              refine ⟨SimpleGraph.Walk.cons hadj q, SimpleGraph.Walk.IsPath.cons hq_path hw_notin,
                fun z hz => ?_, fun u' hu' => by
                  have : u' = u := Option.some.inj (hu'.symm.trans hu); subst this; exact ⟨q, rfl⟩⟩
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hzq
              · exact ⟨0, Nat.zero_le _, rfl⟩
              · obtain ⟨j, hjk, hj⟩ := hq_supp z hzq
                exact ⟨j + 1, by omega, by simp [rootWalk, hu, hj]⟩
        intro w
        by_cases hwr : w = root
        · subst hwr; simp [treeParent, hroot]
        · have hne_none : parentOf l.1 w ≠ none := fun hn => by
            have : w ∈ pitmanRoots l.1 := by simp [pitmanRoots, hn]
            rw [hroots, Finset.mem_singleton] at this; exact hwr this
          obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne_none
          obtain ⟨p, hp_path, _, hp_cons⟩ := hchain s w (hroot_all w)
          obtain ⟨q, hp_eq⟩ := hp_cons u hu
          have hadj : T.Adj u w := by
            rw [← hgraph, pitmanGraph_adj hval]
            exact Or.inl ((parentOf_eq_some_iff_mem hval u w).mp hu)
          have hq_path : q.IsPath := (hp_eq ▸ hp_path).of_cons
          have hdw : T.dist w root = q.length + 1 := by
            simpa [hp_eq, SimpleGraph.Walk.length_cons] using htree_dist p hp_path
          have hdu : T.dist u root = q.length := htree_dist q hq_path
          have hu_eq : u = (hdist_step w hwr).choose :=
            (hdist_step w hwr).unique ⟨hadj, by omega⟩ (hdist_step w hwr).choose_spec.1
          simp [treeParent, hwr, hu, hu_eq]
      refine ⟨hnd, ?_⟩
      ext ⟨u, v⟩
      simp only [List.mem_toFinset, targetEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← parentOf_eq_some_iff_mem hval u v, hpeq_all v]
      exact ⟨fun h => ⟨fun hr => by subst hr; simp [treeParent] at h, h⟩, fun h => h.2⟩
    · rintro ⟨hnd, hset⟩
      have hsub : ∀ e ∈ l.1, e ∈ targetEdges := fun e he => hset ▸ List.mem_toFinset.mpr he
      have hval := hsubset_valid l.1 hnd hsub
      have hroot : parentOf l.1 root = none := by
        by_contra hne
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
        have := hsub (u, root) ((parentOf_eq_some_iff_mem hval u root).mp hu)
        simp [targetEdges] at this
      have hgraph : pitmanGraph l.1 = T := by
        ext a b
        rw [pitmanGraph_adj hval]
        constructor
        · rintro (h | h)
          · have hm := hsub (a, b) h
            simp only [targetEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            have htp := hm.2
            simp only [treeParent, hm.1, dite_false, Option.some.injEq] at htp
            rw [← htp]; exact (hdist_step b hm.1).choose_spec.1.1
          · have hm := hsub (b, a) h
            simp only [targetEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            have htp := hm.2
            simp only [treeParent, hm.1, dite_false, Option.some.injEq] at htp
            rw [← htp]; exact (hdist_step a hm.1).choose_spec.1.1.symm
        · intro hadj
          rcases hT.dist_eq_dist_add_one_of_adj root hadj with h1 | h2
          · have ha : a ≠ root := fun hr => by subst hr; rw [SimpleGraph.dist_self] at h1; omega
            rw [SimpleGraph.dist_comm (u := root) (v := a), SimpleGraph.dist_comm (u := root) (v := b)] at h1
            have := (hdist_step a ha).unique ⟨hadj.symm, h1.symm⟩ (hdist_step a ha).choose_spec.1
            right; refine List.mem_toFinset.mp (hset ▸ ?_)
            simp [targetEdges, treeParent, ha, this]
          · have hb : b ≠ root := fun hr => by subst hr; rw [SimpleGraph.dist_self] at h2; omega
            rw [SimpleGraph.dist_comm (u := root) (v := b), SimpleGraph.dist_comm (u := root) (v := a)] at h2
            have := (hdist_step b hb).unique ⟨hadj, h2.symm⟩ (hdist_step b hb).choose_spec.1
            left; refine List.mem_toFinset.mp (hset ▸ ?_)
            simp [targetEdges, treeParent, hb, this]
      exact ⟨hval, hgraph, hroot⟩
  rw [show (Finset.univ.filter (fun l : List.Vector (Fin s × Fin s) (s - 1) =>
      ValidPitman l.1 ∧ pitmanGraph l.1 = T ∧ parentOf l.1 root = none)) =
    Finset.univ.filter (fun l : List.Vector (Fin s × Fin s) (s - 1) =>
      l.1.Nodup ∧ l.1.toFinset = targetEdges) by ext l; simp [hfiber_iff]]
  let baseList := targetEdges.toList
  have hblen : baseList.length = s - 1 := by rw [Finset.length_toList, hcard_target]
  have hbnd : baseList.Nodup := targetEdges.nodup_toList
  have : (Finset.univ.filter (fun l : List.Vector (Fin s × Fin s) (s - 1) =>
      l.1.Nodup ∧ l.1.toFinset = targetEdges)).card = Fintype.card (Equiv.Perm (Fin (s - 1))) := by
    refine Finset.card_bij
      (fun l hl =>
        Equiv.ofBijective (fun i : Fin (s - 1) =>
          ⟨baseList.idxOf (l.1.get (i.cast l.2.symm)),
            lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr
              ((Finset.mem_filter.mp hl).2.2 ▸ List.mem_toFinset.mpr (List.get_mem _ _)))) hblen⟩)
          (Finite.injective_iff_bijective.mp fun i j heq => by
            have hv := congrArg Fin.val heq; dsimp at hv
            have h1 : l.1.get (i.cast l.2.symm) ∈ baseList := Finset.mem_toList.mpr
              ((Finset.mem_filter.mp hl).2.2 ▸ List.mem_toFinset.mpr (List.get_mem _ _))
            have h2 : l.1.get (j.cast l.2.symm) ∈ baseList := Finset.mem_toList.mpr
              ((Finset.mem_filter.mp hl).2.2 ▸ List.mem_toFinset.mpr (List.get_mem _ _))
            have heqe : l.1.get (i.cast l.2.symm) = l.1.get (j.cast l.2.symm) := by
              have e1 : baseList[baseList.idxOf (l.1.get (i.cast l.2.symm))]'(List.idxOf_lt_length_of_mem h1) =
                  l.1.get (i.cast l.2.symm) := List.getElem_idxOf _
              have e2 : baseList[baseList.idxOf (l.1.get (j.cast l.2.symm))]'(List.idxOf_lt_length_of_mem h2) =
                  l.1.get (j.cast l.2.symm) := List.getElem_idxOf _
              rw [← e1, ← e2]; congr 1
            have := (List.nodup_iff_injective_get.mp (Finset.mem_filter.mp hl).2.1) heqe
            exact Fin.ext (by simpa using congrArg Fin.val this)))
      (fun _ _ => Finset.mem_univ _)
      (fun l₁ hl₁ l₂ hl₂ heq => by
        apply List.Vector.eq
        apply List.ext_getElem (l₁.2.trans l₂.2.symm)
        intro n h1 h2
        have hn : n < s - 1 := lt_of_lt_of_eq h1 l₁.2
        have hfn := congrArg (fun σ : Equiv.Perm (Fin (s - 1)) => (σ ⟨n, hn⟩).1) heq
        dsimp at hfn
        have hm₁ : l₁.1[n]'h1 ∈ baseList := Finset.mem_toList.mpr
          ((Finset.mem_filter.mp hl₁).2.2 ▸ List.mem_toFinset.mpr (List.getElem_mem h1))
        have hm₂ : l₂.1[n]'h2 ∈ baseList := Finset.mem_toList.mpr
          ((Finset.mem_filter.mp hl₂).2.2 ▸ List.mem_toFinset.mpr (List.getElem_mem h2))
        have e1 : baseList[baseList.idxOf (l₁.1[n]'h1)]'(List.idxOf_lt_length_of_mem hm₁) = l₁.1[n]'h1 :=
          List.getElem_idxOf _
        have e2 : baseList[baseList.idxOf (l₂.1[n]'h2)]'(List.idxOf_lt_length_of_mem hm₂) = l₂.1[n]'h2 :=
          List.getElem_idxOf _
        rw [← e1, ← e2]; congr 1)
      (fun σ _ => by
        let l : List.Vector (Fin s × Fin s) (s - 1) :=
          ⟨List.ofFn (fun i : Fin (s - 1) => baseList[(σ i).1]'(hblen.symm ▸ (σ i).2)), by simp⟩
        have hnd : l.1.Nodup := by
          rw [List.nodup_ofFn]; intro i j heq
          have hfin : (⟨(σ i).1, hblen.symm ▸ (σ i).2⟩ : Fin baseList.length) =
              ⟨(σ j).1, hblen.symm ▸ (σ j).2⟩ :=
            hbnd.get_inj_iff.mp heq
          have hv : (σ i).1 = (σ j).1 := congrArg (fun x : Fin baseList.length => x.1) hfin
          exact σ.injective (Fin.ext hv)
        have hset' : l.1.toFinset = targetEdges := by
          ext e; simp only [List.mem_toFinset, l, List.mem_ofFn]
          constructor
          · rintro ⟨i, rfl⟩; exact Finset.mem_toList.mp (List.getElem_mem _)
          · intro he
            have hm : e ∈ baseList := Finset.mem_toList.mpr he
            let j : Fin (s - 1) := ⟨baseList.idxOf e, lt_of_lt_of_eq (List.idxOf_lt_length_of_mem hm) hblen⟩
            exact ⟨σ.symm j, by simp [j, List.getElem_idxOf]⟩
        refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd, hset'⟩, ?_⟩
        ext i; dsimp [l]
        change baseList.idxOf (List.ofFn (fun i : Fin (s - 1) =>
          baseList[(σ i).1]'(lt_of_lt_of_eq (σ i).2 hblen.symm)))[i.1] = (σ i).1
        rw [List.getElem_ofFn]
        exact hbnd.idxOf_getElem (σ i).1 (lt_of_lt_of_eq (σ i).2 hblen.symm))
  rw [this, Fintype.card_perm, Fintype.card_fin]

/-- **Cayley's formula**: the number of labeled trees on `Fin s` is `s ^ (s - 2)` for `s ≥ 1`. -/
theorem card_labeled_trees (s : ℕ) (hs : 1 ≤ s) :
    (Finset.univ.filter (fun T : SimpleGraph (Fin s) => T.IsTree)).card = s ^ (s - 2) := by
  classical
  by_cases hs1 : s = 1
  · subst hs1
    simp only [Nat.reduceSub, pow_zero]
    have : (Finset.univ.filter (fun T : SimpleGraph (Fin 1) => T.IsTree)) = {⊥} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun h => by subst h; exact SimpleGraph.IsTree.of_subsingleton⟩
    rw [this, Finset.card_singleton]
  have hs2 : 2 ≤ s := by omega
  let S_all := Finset.univ.filter (fun l : List.Vector (Fin s × Fin s) (s - 1) => ValidPitman l.1)
  have htot := card_validPitman (s := s) (k := s - 1) hs le_rfl
  rw [Nat.sub_self, Nat.factorial_zero, Nat.div_one] at htot
  let trees := Finset.univ.filter (fun T : SimpleGraph (Fin s) => T.IsTree)
  have hpart : S_all.card = ∑ T ∈ trees, ∑ root : Fin s,
      (Finset.univ.filter (fun l : List.Vector (Fin s × Fin s) (s - 1) =>
        ValidPitman l.1 ∧ pitmanGraph l.1 = T ∧ parentOf l.1 root = none)).card := by
    rw [← Finset.sum_product']
    trans ∑ pair ∈ trees ×ˢ (Finset.univ : Finset (Fin s)),
        (S_all.filter (fun l => pitmanGraph l.1 = pair.1 ∧ parentOf l.1 pair.2 = none)).card
    · have := Finset.card_eq_sum_card_fiberwise
        (f := fun l : List.Vector (Fin s × Fin s) (s - 1) =>
          (pitmanGraph l.1, rootWalk (parentOf l.1) s ⟨0, hs⟩))
        (s := S_all) (t := trees ×ˢ Finset.univ)
        (by
          intro l hl
          have hl' : ValidPitman l.1 := (Finset.mem_filter.mp hl).2
          have ⟨htree, _⟩ := pitmanGraph_isTree hs hl' l.2
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htree⟩, Finset.mem_univ _⟩)
      rw [this]
      refine Finset.sum_congr rfl fun ⟨T', r'⟩ _ => ?_
      congr 1; ext l
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hl, heq⟩
        have hl' : ValidPitman l.1 := (Finset.mem_filter.mp hl).2
        have hnone := (validPitman_rootWalk_stable hl' ⟨0, hs⟩).2
        have hsnd : rootWalk (parentOf l.1) s ⟨0, hs⟩ = r' := congrArg Prod.snd heq
        exact ⟨hl, congrArg Prod.fst heq, hsnd ▸ hnone⟩
      · rintro ⟨hl, hT, hr⟩
        have hl' : ValidPitman l.1 := (Finset.mem_filter.mp hl).2
        have ⟨_, hrc⟩ := pitmanGraph_isTree hs hl' l.2
        obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp hrc
        have hm1 : r' ∈ pitmanRoots l.1 := by simp [pitmanRoots, hr]
        have hm2 : rootWalk (parentOf l.1) s ⟨0, hs⟩ ∈ pitmanRoots l.1 := by
          simp [pitmanRoots, (validPitman_rootWalk_stable hl' ⟨0, hs⟩).2]
        rw [hr0, Finset.mem_singleton] at hm1 hm2
        exact ⟨hl, Prod.ext hT (hm2.trans hm1.symm)⟩
    · refine Finset.sum_congr rfl fun ⟨T', r'⟩ _ => ?_
      congr 1; ext l; simp [S_all]
  rw [htot] at hpart
  have hrhs : ∑ T ∈ trees, ∑ root : Fin s,
      (Finset.univ.filter (fun l : List.Vector (Fin s × Fin s) (s - 1) =>
        ValidPitman l.1 ∧ pitmanGraph l.1 = T ∧ parentOf l.1 root = none)).card =
      trees.card * (s * (s - 1).factorial) := by
    calc _ = ∑ T ∈ trees, ∑ _root : Fin s, (s - 1).factorial :=
          Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl fun root _ =>
            card_pitman_fiber hs T (Finset.mem_filter.mp hT).2 root
      _ = trees.card * (s * (s - 1).factorial) := by simp [Finset.sum_const, smul_eq_mul]
  rw [hrhs] at hpart
  have hpos : 0 < s * (s - 1).factorial := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  have hpow : s ^ (s - 1) * (s - 1).factorial = s ^ (s - 2) * (s * (s - 1).factorial) := by
    have : s ^ (s - 1) = s ^ (s - 2) * s := by
      conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, pow_succ]
    rw [this]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos (hpart.symm.trans hpow)

/-- Number of labeled trees on any finite vertex set `S` of cardinality `s ≥ 1`. -/
lemma card_labeled_trees_finset {n s : ℕ} (S : Finset (Fin n)) (hs : S.card = s) (hs1 : 1 ≤ s) :
    (Finset.univ.filter (fun T : SimpleGraph S => T.IsTree)).card = s ^ (s - 2) := by
  classical
  let e : S ≃ Fin s := Fintype.equivFinOfCardEq (by simp [hs])
  let g : SimpleGraph S ≃ SimpleGraph (Fin s) :=
    { toFun := fun T => T.map e.toEmbedding
      invFun := fun T => T.map e.symm.toEmbedding
      left_inv := fun T => by ext u v; simp
      right_inv := fun T => by ext u v; simp }
  have hiso : ∀ T : SimpleGraph S, (g T).IsTree ↔ T.IsTree := fun T => by
    let iso : T ≃g g T :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          change (T.map e.toEmbedding).Adj (e a) (e b) ↔ T.Adj a b
          constructor
          · rintro ⟨_, x, y, hxy, hx, hy⟩
            have h1 : x = a := e.injective hx
            have h2 : y = b := e.injective hy
            subst h1 h2; exact hxy
          · intro h; exact ⟨e.injective.ne (T.ne_of_adj h), a, b, h, rfl, rfl⟩ }
    exact iso.symm.isTree_iff
  rw [← card_labeled_trees s hs1]
  refine Finset.card_bij (fun T _ => g T) ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiso T).mpr (Finset.mem_filter.mp hT).2⟩
  · intro T₁ _ T₂ _ h; exact g.injective h
  · intro T' hT'
    exact ⟨g.symm T', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hiso (g.symm T')).mp (by simpa using (Finset.mem_filter.mp hT').2)⟩, g.apply_symm_apply T'⟩

end Cayley

/-! ### Part 2: Isolated-tree component probabilities, moments, and Stirling bounds -/

section TreeMoments

/-- Predicate: `S` is a connected component of `G` whose induced subgraph is a tree. -/
def IsTreeComponent {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (G.induce (S : Set (Fin n))).IsTree ∧ ∀ a ∈ S, ∀ b, b ∉ S → ¬ G.Adj a b

/-- Distinct tree components of `G` are necessarily disjoint. -/
lemma isTreeComponent_disjoint {n : ℕ} {G : SimpleGraph (Fin n)} {S₁ S₂ : Finset (Fin n)}
    (h₁ : IsTreeComponent G S₁) (h₂ : IsTreeComponent G S₂) (hne : S₁ ≠ S₂) :
    Disjoint S₁ S₂ := by
  by_contra hnd
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨v, hv₁, hv₂⟩ := hnd
  have hsub : ∀ {A B : Finset (Fin n)}, IsTreeComponent G A → IsTreeComponent G B →
      v ∈ A → v ∈ B → A ⊆ B := by
    intro A B hA hB hvA hvB w hwA
    obtain ⟨p⟩ := hA.1.connected ⟨v, hvA⟩ ⟨w, hwA⟩
    have hwalk : ∀ {x y : A} (q : (G.induce (A : Set _)).Walk x y), x.1 ∈ B → y.1 ∈ B := by
      intro x y q; induction q with
      | nil => exact id
      | cons hadj _ ih =>
        intro hxB; apply ih
        by_contra hyB
        exact hB.2 _ hxB _ hyB hadj
    exact hwalk p hvB
  exact hne (Finset.Subset.antisymm (hsub h₁ h₂ hv₁ hv₂) (hsub h₂ h₁ hv₂ hv₁))

/-- Single-tree component event: `G[S] = T` and no edges leave `S`. -/
def IsExactTreeComponent {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (T : SimpleGraph S) : Prop :=
  G.induce (S : Set (Fin n)) = T ∧ ∀ a ∈ S, ∀ b, b ∉ S → ¬ G.Adj a b

/-- Pairs strictly inside `S`. -/
noncomputable def insidePairs {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical
  exact (allPairs n).filter fun e => ∀ v ∈ e, v ∈ S

/-- Pairs crossing between `S` and `Sᶜ`. -/
noncomputable def cutPairs {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical
  exact (allPairs n).filter fun e => (∃ v ∈ e, v ∈ S) ∧ (∃ v ∈ e, v ∉ S)

/-- Pairs crossing between two disjoint sets `S₁` and `S₂`. -/
noncomputable def betweenPairs {n : ℕ} (S₁ S₂ : Finset (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical
  exact (allPairs n).filter fun e => (∃ v ∈ e, v ∈ S₁) ∧ (∃ v ∈ e, v ∈ S₂)

lemma card_insidePairs {n : ℕ} (S : Finset (Fin n)) :
    (insidePairs S).card = S.card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij
    (fun e _ => e.toFinset)
    (fun e he => by
      have hnd := mem_allPairs.mp (Finset.mem_filter.mp he).1
      have hsub := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro v hv
          rw [Sym2.mem_toFinset] at hv
          exact hsub v hv
        · rw [Sym2.toFinset_mk_eq, Finset.card_pair hne])
    (fun e₁ he₁ e₂ he₂ heq => by
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have h1 : s(a₁, b₁).toFinset = {a₁, b₁} := Sym2.toFinset_mk_eq
          have h2 : s(a₂, b₂).toFinset = {a₂, b₂} := Sym2.toFinset_mk_eq
          rw [h1, h2] at heq
          have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := by
            have := Finset.ext_iff.mp heq a₁; simp at this; exact this
          have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := by
            have := Finset.ext_iff.mp heq b₁; simp at this; exact this
          have hne₁ : a₁ ≠ b₁ := by
            simpa [Sym2.mk_isDiag_iff] using mem_allPairs.mp (Finset.mem_filter.mp he₁).1
          have hne₂ : a₂ ≠ b₂ := by
            simpa [Sym2.mk_isDiag_iff] using mem_allPairs.mp (Finset.mem_filter.mp he₂).1
          rw [Sym2.eq_iff]
          rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
          · exact (hne₁ rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hne₁ rfl).elim)
    (fun P hP => by
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP
      obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      refine ⟨s(a, b), Finset.mem_filter.mpr
        ⟨mem_allPairs.mpr (by simpa [Sym2.mk_isDiag_iff] using hne),
         fun v hv => hsub (by simp only [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp)⟩,
        Sym2.toFinset_mk_eq⟩)

lemma card_betweenPairs {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hd : Disjoint S₁ S₂) :
    (betweenPairs S₁ S₂).card = S₁.card * S₂.card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_bij (fun e he =>
      let h := (Finset.mem_filter.mp he).2
      (h.1.choose, h.2.choose))
    (fun e he => by
      have h := (Finset.mem_filter.mp he).2
      exact Finset.mem_product.mpr ⟨h.1.choose_spec.2, h.2.choose_spec.2⟩)
    (fun e₁ he₁ e₂ he₂ heq => by
      have h₁ := (Finset.mem_filter.mp he₁).2
      have h₂ := (Finset.mem_filter.mp he₂).2
      have ha : h₁.1.choose = h₂.1.choose := congrArg Prod.fst heq
      have hb : h₁.2.choose = h₂.2.choose := congrArg Prod.snd heq
      have hne₁ : h₁.1.choose ≠ h₁.2.choose := fun h =>
        Finset.disjoint_left.mp hd h₁.1.choose_spec.2 (h ▸ h₁.2.choose_spec.2)
      have hne₂ : h₂.1.choose ≠ h₂.2.choose := fun h =>
        Finset.disjoint_left.mp hd h₂.1.choose_spec.2 (h ▸ h₂.2.choose_spec.2)
      have hpair_eq : ∀ (e : Sym2 (Fin n)) (x y : Fin n), x ≠ y → x ∈ e → y ∈ e → e = s(x, y) := by
        intro e x y hxy hx hy
        induction e using Sym2.ind with
        | _ u v =>
          rw [Sym2.mem_iff] at hx hy; rw [Sym2.eq_iff]
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hxy rfl).elim
      have he₁' : e₁ = s(h₁.1.choose, h₁.2.choose) :=
        hpair_eq e₁ _ _ hne₁ h₁.1.choose_spec.1 h₁.2.choose_spec.1
      have he₂' : e₂ = s(h₂.1.choose, h₂.2.choose) :=
        hpair_eq e₂ _ _ hne₂ h₂.1.choose_spec.1 h₂.2.choose_spec.1
      rw [he₁', he₂', ha, hb])
    (fun ⟨a, b⟩ hab => by
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have hne : a ≠ b := fun h => Finset.disjoint_left.mp hd ha (h ▸ hb)
      have hmem : s(a, b) ∈ betweenPairs S₁ S₂ :=
        Finset.mem_filter.mpr ⟨mem_allPairs.mpr (by simpa [Sym2.mk_isDiag_iff] using hne),
          ⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩⟩
      refine ⟨s(a, b), hmem, ?_⟩
      have h := (Finset.mem_filter.mp hmem).2
      apply Prod.ext
      · rcases Sym2.mem_iff.mp h.1.choose_spec.1 with hx | hx
        · exact hx
        · exact (Finset.disjoint_left.mp hd (hx ▸ h.1.choose_spec.2) hb).elim
      · rcases Sym2.mem_iff.mp h.2.choose_spec.1 with hx | hx
        · exact (Finset.disjoint_left.mp hd ha (hx ▸ h.2.choose_spec.2)).elim
        · exact hx)

lemma card_cutPairs {n : ℕ} (S : Finset (Fin n)) :
    (cutPairs S).card = S.card * (n - S.card) := by
  classical
  have h : cutPairs S = betweenPairs S (Finset.univ \ S) := by
    ext e; simp [cutPairs, betweenPairs]
  rw [h, card_betweenPairs Finset.disjoint_sdiff,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- Exact single-tree component probability for a tree `T` on `S` (`|S| = s ≥ 1`). -/
lemma binomProb_exactTreeComponent {n s : ℕ} (p : unitInterval) (S : Finset (Fin n))
    (hs : S.card = s) (hs1 : 1 ≤ s) (T : SimpleGraph S) (hT : T.IsTree) :
    binomProb n p (fun G => IsExactTreeComponent G S T) =
      (p : ℝ) ^ (s - 1) * (1 - (p : ℝ)) ^ (s * (n - s) + s.choose 2 - (s - 1)) := by
  classical
  let E_in : Finset (Sym2 (Fin n)) := (edgesFinset (T.map (Function.Embedding.subtype _)))
  -- Map T.edgeSet into Sym2 (Fin n)
  let E_T : Finset (Sym2 (Fin n)) :=
    (insidePairs S).filter fun e => ∃ a b : S, e = s(a.1, b.1) ∧ T.Adj a b
  have hET_sub : E_T ⊆ insidePairs S := Finset.filter_subset _ _
  have hET_card : E_T.card = s - 1 := by
    have hTe := hT.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at hTe
    have : E_T.card = T.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun e he =>
          let h := (Finset.mem_filter.mp he).2
          s(h.choose, h.choose_spec.choose))
        (fun e he => by
          have h := (Finset.mem_filter.mp he).2
          exact Set.mem_toFinset.mpr h.choose_spec.choose_spec.2)
        (fun e₁ he₁ e₂ he₂ heq => by
          have h₁ := (Finset.mem_filter.mp he₁).2
          have h₂ := (Finset.mem_filter.mp he₂).2
          rw [h₁.choose_spec.choose_spec.1, h₂.choose_spec.choose_spec.1]
          simp only [Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩
          · exact Or.inr ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩)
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
            have h := (Finset.mem_filter.mp hm).2
            have heq := h.choose_spec.choose_spec.1
            exact Sym2.map.injective Subtype.val_injective heq.symm)
    omega
  let E_out : Finset (Sym2 (Fin n)) := (insidePairs S \ E_T) ∪ cutPairs S
  have hdisj_ic : Disjoint (insidePairs S) (cutPairs S) :=
    Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨v, hv1, hv2⟩ := (Finset.mem_filter.mp h2).2.2
      exact hv2 ((Finset.mem_filter.mp h1).2 v hv1)
  have hdisj : Disjoint E_T E_out :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.sdiff_disjoint.symm, hdisj_ic.mono_left hET_sub⟩
  have hEout_card : E_out.card = s * (n - s) + s.choose 2 - (s - 1) := by
    rw [Finset.card_union_of_disjoint (hdisj_ic.mono_left Finset.sdiff_subset),
      Finset.card_sdiff_of_subset hET_sub, card_insidePairs, card_cutPairs, hs, hET_card]
    have hle : s - 1 ≤ s.choose 2 := by
      have : E_T.card ≤ (insidePairs S).card := Finset.card_le_card hET_sub
      rwa [hET_card, card_insidePairs, hs] at this
    omega
  have hev : ∀ G : SimpleGraph (Fin n),
      IsExactTreeComponent G S T ↔ (∀ e ∈ E_T, e ∈ G.edgeSet) ∧ (∀ e ∈ E_out, e ∉ G.edgeSet) := by
    intro G; constructor
    · rintro ⟨hind, hcut⟩
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · obtain ⟨a, b, rfl, hadj⟩ := (Finset.mem_filter.mp he).2
        have := (congrArg (fun H : SimpleGraph S => H.Adj a b) hind).mpr hadj
        exact this
      · rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨hin, hnot⟩ := Finset.mem_sdiff.mp h1
          induction e using Sym2.ind with
          | _ a b =>
            intro hmem
            have ha := (Finset.mem_filter.mp hin).2 a (by simp)
            have hb := (Finset.mem_filter.mp hin).2 b (by simp)
            have hadjT : T.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
              rw [← hind]; exact hmem
            exact hnot (Finset.mem_filter.mpr ⟨hin, ⟨a, ha⟩, ⟨b, hb⟩, rfl, hadjT⟩)
        · induction e using Sym2.ind with
          | _ a b =>
            intro hmem
            obtain ⟨x, hx, hxS⟩ := (Finset.mem_filter.mp h2).2.1
            obtain ⟨y, hy, hyS⟩ := (Finset.mem_filter.mp h2).2.2
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
            · exact hyS hxS
            · exact hcut _ hxS _ hyS hmem
            · exact hcut _ hxS _ hyS hmem.symm
            · exact hyS hxS
    · rintro ⟨hin, hout⟩
      refine ⟨?_, fun a ha b hb hadj => ?_⟩
      · ext a b
        change G.Adj a.1 b.1 ↔ T.Adj a b
        constructor
        · intro hadj
          have hmem : s(a.1, b.1) ∈ insidePairs S := Finset.mem_filter.mpr
            ⟨mem_allPairs.mpr (by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj hadj),
             fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact Subtype.coe_prop _⟩
          by_contra hnt
          refine hout s(a.1, b.1) (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmem, ?_⟩)) hadj
          intro hTmem
          obtain ⟨a', b', heq, hadj'⟩ := (Finset.mem_filter.mp hTmem).2
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hnt (by convert hadj' using 1 <;> exact Subtype.ext (by assumption))
          · exact hnt (by convert hadj'.symm using 1 <;> exact Subtype.ext (by assumption))
        · intro hadj
          have hmem : s(a.1, b.1) ∈ E_T := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨mem_allPairs.mpr (by
              simpa [Sym2.mk_isDiag_iff] using fun h => T.ne_of_adj hadj (Subtype.ext h)),
              fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact Subtype.coe_prop _⟩,
             ⟨a, b, rfl, hadj⟩⟩
          exact hin s(a.1, b.1) hmem
      · have hmem : s(a, b) ∈ cutPairs S := Finset.mem_filter.mpr
          ⟨mem_allPairs.mpr (by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj hadj),
           ⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩⟩
        exact hout s(a, b) (Finset.mem_union_right _ hmem) hadj
  have h1 := binomProb_cylinder n p E_T E_out
    (hET_sub.trans (Finset.filter_subset _ _))
    (Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (Finset.filter_subset _ _))
    hdisj
  rw [hET_card, hEout_card] at h1
  convert h1 using 2; ext G; exact hev G

/-- Exact tree-component probability of a vertex set `S` of size `s ≥ 1`. -/
lemma binomProb_isTreeComponent {n s : ℕ} (p : unitInterval) (S : Finset (Fin n))
    (hs : S.card = s) (hs1 : 1 ≤ s) :
    binomProb n p (fun G => IsTreeComponent G S) =
      (s : ℝ) ^ (s - 2) * (p : ℝ) ^ (s - 1) *
        (1 - (p : ℝ)) ^ (s * (n - s) + s.choose 2 - (s - 1)) := by
  classical
  let trees := Finset.univ.filter (fun T : SimpleGraph S => T.IsTree)
  rw [binomProb_eq_sum]
  have hpart :
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => IsTreeComponent G S),
        graphWeight n p G =
      ∑ T ∈ trees, binomProb n p (fun G => IsExactTreeComponent G S T) := by
    simp_rw [binomProb_eq_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun G : SimpleGraph (Fin n) => G.induce (S : Set _))
      (fun G hG => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2.1⟩)]
    refine Finset.sum_congr rfl fun T hT => ?_
    congr 1; ext G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold IsTreeComponent IsExactTreeComponent
    constructor
    · rintro ⟨⟨_, hc⟩, heq⟩; exact ⟨heq, hc⟩
    · rintro ⟨heq, hc⟩; exact ⟨⟨heq ▸ (Finset.mem_filter.mp hT).2, hc⟩, heq⟩
  rw [hpart, Finset.sum_congr rfl fun T hT =>
    binomProb_exactTreeComponent p S hs hs1 T (Finset.mem_filter.mp hT).2]
  rw [Finset.sum_const, nsmul_eq_mul, card_labeled_trees_finset S hs hs1]
  push_cast; ring

/-- Expected number of isolated tree components of size `s` in `G(n, p)`. -/
noncomputable def treeMu (n s : ℕ) (p : ℝ) : ℝ :=
  (n.choose s : ℝ) * (s : ℝ) ^ (s - 2) * p ^ (s - 1) *
    (1 - p) ^ (s * (n - s) + s.choose 2 - (s - 1))

/-- Joint probability of two disjoint tree components `S₁, S₂` of sizes `s₁, s₂`. -/
lemma binomProb_two_treeComponents {n s₁ s₂ : ℕ} (p : unitInterval)
    {S₁ S₂ : Finset (Fin n)} (hd : Disjoint S₁ S₂)
    (hs₁ : S₁.card = s₁) (hs₂ : S₂.card = s₂) (h1 : 1 ≤ s₁) (h2 : 1 ≤ s₂) :
    binomProb n p (fun G => IsTreeComponent G S₁ ∧ IsTreeComponent G S₂) *
        (1 - (p : ℝ)) ^ (s₁ * s₂) =
      binomProb n p (fun G => IsTreeComponent G S₁) *
        binomProb n p (fun G => IsTreeComponent G S₂) := by
  classical
  let trees₁ := Finset.univ.filter (fun T : SimpleGraph S₁ => T.IsTree)
  let trees₂ := Finset.univ.filter (fun T : SimpleGraph S₂ => T.IsTree)
  have hexact : ∀ T₁ ∈ trees₁, ∀ T₂ ∈ trees₂,
      binomProb n p (fun G => IsExactTreeComponent G S₁ T₁ ∧ IsExactTreeComponent G S₂ T₂) *
        (1 - (p : ℝ)) ^ (s₁ * s₂) =
      (p : ℝ) ^ (s₁ - 1) * (1 - (p : ℝ)) ^ (s₁ * (n - s₁) + s₁.choose 2 - (s₁ - 1)) *
      ((p : ℝ) ^ (s₂ - 1) * (1 - (p : ℝ)) ^ (s₂ * (n - s₂) + s₂.choose 2 - (s₂ - 1))) := by
    intro T₁ hT₁ T₂ hT₂
    let E₁ := (insidePairs S₁).filter fun e => ∃ a b : S₁, e = s(a.1, b.1) ∧ T₁.Adj a b
    let E₂ := (insidePairs S₂).filter fun e => ∃ a b : S₂, e = s(a.1, b.1) ∧ T₂.Adj a b
    let O₁ := (insidePairs S₁ \ E₁) ∪ cutPairs S₁
    let O₂ := (insidePairs S₂ \ E₂) ∪ cutPairs S₂
    have hdisj_i : Disjoint (insidePairs S₁) (insidePairs S₂) :=
      Finset.disjoint_left.mpr fun e ha hb => by
        induction e using Sym2.ind with
        | _ u v =>
          exact Finset.disjoint_left.mp hd
            ((Finset.mem_filter.mp ‹s(u, v) ∈ insidePairs S₁›).2 u (by simp))
            ((Finset.mem_filter.mp ‹s(u, v) ∈ insidePairs S₂›).2 u (by simp))
    have hdisj_e : Disjoint E₁ E₂ := hdisj_i.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hE_card : ∀ (S : Finset (Fin n)) (s : ℕ) (T : SimpleGraph S), S.card = s → 1 ≤ s → T.IsTree →
        ((insidePairs S).filter fun e => ∃ a b : S, e = s(a.1, b.1) ∧ T.Adj a b).card = s - 1 := by
      intro S s T hs hs1 hT
      have hTe := hT.ncard_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at hTe
      have hc : ((insidePairs S).filter fun e => ∃ a b : S, e = s(a.1, b.1) ∧ T.Adj a b).card =
          T.edgeSet.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        refine Finset.card_bij (fun e he =>
            let h := (Finset.mem_filter.mp he).2
            s(h.choose, h.choose_spec.choose))
          (fun e he => Set.mem_toFinset.mpr (Finset.mem_filter.mp he).2.choose_spec.choose_spec.2)
          (fun e₁ he₁ e₂ he₂ heq => by
            have h₁ := (Finset.mem_filter.mp he₁).2
            have h₂ := (Finset.mem_filter.mp he₂).2
            rw [h₁.choose_spec.choose_spec.1, h₂.choose_spec.choose_spec.1]
            simp only [Sym2.eq_iff] at heq ⊢
            exact heq.elim (fun ⟨ha, hb⟩ => Or.inl ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩)
              (fun ⟨ha, hb⟩ => Or.inr ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩))
          (fun e he => by
            induction e using Sym2.ind with
            | _ a b =>
              have hadj : T.Adj a b := Set.mem_toFinset.mp he
              have hm : s(a.1, b.1) ∈ (insidePairs S).filter
                  (fun e => ∃ a b : S, e = s(a.1, b.1) ∧ T.Adj a b) := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨mem_allPairs.mpr (by
                  simpa [Sym2.mk_isDiag_iff] using fun h => T.ne_of_adj hadj (Subtype.ext h)),
                  fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact Subtype.coe_prop _⟩,
                 ⟨a, b, rfl, hadj⟩⟩
              refine ⟨s(a.1, b.1), hm, ?_⟩
              have heq := (Finset.mem_filter.mp hm).2.choose_spec.choose_spec.1
              exact Sym2.map.injective Subtype.val_injective heq.symm)
      omega
    have hE₁c : E₁.card = s₁ - 1 := hE_card S₁ s₁ T₁ hs₁ h1 (Finset.mem_filter.mp hT₁).2
    have hE₂c : E₂.card = s₂ - 1 := hE_card S₂ s₂ T₂ hs₂ h2 (Finset.mem_filter.mp hT₂).2
    have hinter_O : O₁ ∩ O₂ = betweenPairs S₁ S₂ := by
      ext e; simp only [Finset.mem_inter, O₁, O₂, Finset.mem_union, Finset.mem_sdiff,
        insidePairs, cutPairs, betweenPairs, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨ha, hin₁⟩, _⟩ | ⟨ha, ⟨x, hx, hx₁⟩, _⟩,
                ⟨⟨_, hin₂⟩, _⟩ | ⟨_, ⟨y, hy, hy₂⟩, _⟩⟩
        · induction e using Sym2.ind with
          | _ u v => exact (Finset.disjoint_left.mp hd (hin₁ u (by simp)) (hin₂ u (by simp))).elim
        · exact (Finset.disjoint_left.mp hd (hin₁ y hy) hy₂).elim
        · exact (Finset.disjoint_left.mp hd hx₁ (hin₂ x hx)).elim
        · exact ⟨ha, ⟨x, hx, hx₁⟩, ⟨y, hy, hy₂⟩⟩
      · rintro ⟨ha, ⟨x, hx, hx₁⟩, ⟨y, hy, hy₂⟩⟩
        exact ⟨Or.inr ⟨ha, ⟨x, hx, hx₁⟩, ⟨y, hy, Finset.disjoint_right.mp hd hy₂⟩⟩,
               Or.inr ⟨ha, ⟨y, hy, hy₂⟩, ⟨x, hx, Finset.disjoint_left.mp hd hx₁⟩⟩⟩
    have hdisj_ic₁ : Disjoint (insidePairs S₁) (cutPairs S₁) :=
      Finset.disjoint_left.mpr fun e ha hb => by
        obtain ⟨v, hv1, hv2⟩ := (Finset.mem_filter.mp hb).2.2
        exact hv2 ((Finset.mem_filter.mp ha).2 v hv1)
    have hdisj_ic₂ : Disjoint (insidePairs S₂) (cutPairs S₂) :=
      Finset.disjoint_left.mpr fun e ha hb => by
        obtain ⟨v, hv1, hv2⟩ := (Finset.mem_filter.mp hb).2.2
        exact hv2 ((Finset.mem_filter.mp ha).2 v hv1)
    have hO₁c : O₁.card = s₁ * (n - s₁) + s₁.choose 2 - (s₁ - 1) := by
      rw [Finset.card_union_of_disjoint (hdisj_ic₁.mono_left Finset.sdiff_subset),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), card_insidePairs, card_cutPairs, hs₁, hE₁c]
      have hle : s₁ - 1 ≤ s₁.choose 2 := by
        have := Finset.card_le_card (Finset.filter_subset (fun e => ∃ a b : S₁, e = s(a.1, b.1) ∧ T₁.Adj a b) (insidePairs S₁))
        rw [card_insidePairs, hs₁] at this; exact hE₁c ▸ this
      omega
    have hO₂c : O₂.card = s₂ * (n - s₂) + s₂.choose 2 - (s₂ - 1) := by
      rw [Finset.card_union_of_disjoint (hdisj_ic₂.mono_left Finset.sdiff_subset),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), card_insidePairs, card_cutPairs, hs₂, hE₂c]
      have hle : s₂ - 1 ≤ s₂.choose 2 := by
        have := Finset.card_le_card (Finset.filter_subset (fun e => ∃ a b : S₂, e = s(a.1, b.1) ∧ T₂.Adj a b) (insidePairs S₂))
        rw [card_insidePairs, hs₂] at this; exact hE₂c ▸ this
      omega
    have hO_sum : (O₁ ∪ O₂).card + s₁ * s₂ = O₁.card + O₂.card := by
      have := Finset.card_union_add_card_inter O₁ O₂
      rw [hinter_O, card_betweenPairs hd, hs₁, hs₂] at this; exact this
    have hdisj_eo : Disjoint (E₁ ∪ E₂) (O₁ ∪ O₂) := by
      have hsd₁ : Disjoint E₁ (insidePairs S₁ \ E₁) := Finset.disjoint_sdiff
      have hsd₂ : Disjoint E₂ (insidePairs S₂ \ E₂) := Finset.disjoint_sdiff
      have hE₁O₁ : Disjoint E₁ O₁ := Finset.disjoint_union_right.mpr
        ⟨hsd₁, hdisj_ic₁.mono_left (Finset.filter_subset _ _)⟩
      have hE₁O₂ : Disjoint E₁ O₂ := Finset.disjoint_union_right.mpr
        ⟨hdisj_i.mono (Finset.filter_subset _ _) Finset.sdiff_subset,
          Finset.disjoint_left.mpr fun e ha hb => by
            obtain ⟨v, hv1, hv2⟩ := (Finset.mem_filter.mp hb).2.1
            exact Finset.disjoint_left.mp hd ((Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 v hv1) hv2⟩
      have hE₂O₁ : Disjoint E₂ O₁ := Finset.disjoint_union_right.mpr
        ⟨hdisj_i.symm.mono (Finset.filter_subset _ _) Finset.sdiff_subset,
          Finset.disjoint_left.mpr fun e ha hb => by
            obtain ⟨v, hv1, hv2⟩ := (Finset.mem_filter.mp hb).2.1
            exact Finset.disjoint_right.mp hd ((Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 v hv1) hv2⟩
      have hE₂O₂ : Disjoint E₂ O₂ := Finset.disjoint_union_right.mpr
        ⟨hsd₂, hdisj_ic₂.mono_left (Finset.filter_subset _ _)⟩
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hE₁O₁, hE₁O₂⟩,
         Finset.disjoint_union_right.mpr ⟨hE₂O₁, hE₂O₂⟩⟩
    have hev : ∀ G : SimpleGraph (Fin n),
        (IsExactTreeComponent G S₁ T₁ ∧ IsExactTreeComponent G S₂ T₂) ↔
        (∀ e ∈ E₁ ∪ E₂, e ∈ G.edgeSet) ∧ (∀ e ∈ O₁ ∪ O₂, e ∉ G.edgeSet) := by
      intro G
      have hsingle : ∀ (S : Finset (Fin n)) (T : SimpleGraph S)
          (E O : Finset (Sym2 (Fin n))),
          E = (insidePairs S).filter (fun e => ∃ a b : S, e = s(a.1, b.1) ∧ T.Adj a b) →
          O = (insidePairs S \ E) ∪ cutPairs S →
          (IsExactTreeComponent G S T ↔ (∀ e ∈ E, e ∈ G.edgeSet) ∧ (∀ e ∈ O, e ∉ G.edgeSet)) := by
        intro S T E O hE hO; subst hE hO; constructor
        · rintro ⟨hind, hcut⟩
          refine ⟨fun e he => ?_, fun e he => ?_⟩
          · obtain ⟨a, b, rfl, hadj⟩ := (Finset.mem_filter.mp he).2
            exact (congrArg (fun H : SimpleGraph S => H.Adj a b) hind).mpr hadj
          · rcases Finset.mem_union.mp he with h1' | h2'
            · obtain ⟨hin, hnot⟩ := Finset.mem_sdiff.mp h1'
              induction e using Sym2.ind with
              | _ a b =>
                intro hm
                have ha := (Finset.mem_filter.mp hin).2 a (by simp)
                have hb := (Finset.mem_filter.mp hin).2 b (by simp)
                exact hnot (Finset.mem_filter.mpr ⟨hin, ⟨a, ha⟩, ⟨b, hb⟩, rfl, by rw [← hind]; exact hm⟩)
            · induction e using Sym2.ind with
              | _ a b =>
                intro hm
                obtain ⟨x, hx, hxS⟩ := (Finset.mem_filter.mp h2').2.1
                obtain ⟨y, hy, hyS⟩ := (Finset.mem_filter.mp h2').2.2
                rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
                · exact hyS hxS
                · exact hcut _ hxS _ hyS hm
                · exact hcut _ hxS _ hyS hm.symm
                · exact hyS hxS
        · rintro ⟨hin, hout⟩
          refine ⟨?_, fun a ha b hb hadj =>
            hout s(a, b) (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨mem_allPairs.mpr (by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj hadj),
               ⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩⟩)) hadj⟩
          ext a b; change G.Adj a.1 b.1 ↔ T.Adj a b; constructor
          · intro hadj
            have hmem : s(a.1, b.1) ∈ insidePairs S := Finset.mem_filter.mpr
              ⟨mem_allPairs.mpr (by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj hadj),
               fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact Subtype.coe_prop _⟩
            by_contra hnt
            refine hout s(a.1, b.1) (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmem, fun hTm => ?_⟩)) hadj
            obtain ⟨a', b', heq, hadj'⟩ := (Finset.mem_filter.mp hTm).2
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
            · exact hnt (by convert hadj' using 1 <;> exact Subtype.ext (by assumption))
            · exact hnt (by convert hadj'.symm using 1 <;> exact Subtype.ext (by assumption))
          · intro hadj
            exact hin s(a.1, b.1) (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨mem_allPairs.mpr (by
                simpa [Sym2.mk_isDiag_iff] using fun h => T.ne_of_adj hadj (Subtype.ext h)),
                fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact Subtype.coe_prop _⟩,
               ⟨a, b, rfl, hadj⟩⟩)
      rw [hsingle S₁ T₁ E₁ O₁ rfl rfl, hsingle S₂ T₂ E₂ O₂ rfl rfl]
      simp only [Finset.mem_union, or_imp, forall_and]
      tauto
    have hcyl := binomProb_cylinder n p (E₁ ∪ E₂) (O₁ ∪ O₂)
      (Finset.union_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      (Finset.union_subset
        (Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (Finset.filter_subset _ _))
        (Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (Finset.filter_subset _ _)))
      hdisj_eo
    rw [show binomProb n p (fun G => IsExactTreeComponent G S₁ T₁ ∧ IsExactTreeComponent G S₂ T₂) =
        (p : ℝ) ^ (E₁ ∪ E₂).card * (1 - (p : ℝ)) ^ (O₁ ∪ O₂).card by
      convert hcyl using 2; ext G; exact hev G]
    rw [Finset.card_union_of_disjoint hdisj_e, mul_assoc, ← pow_add, hO_sum,
      hE₁c, hE₂c, hO₁c, hO₂c, pow_add, pow_add]
    ring
  rw [binomProb_isTreeComponent p S₁ hs₁ h1, binomProb_isTreeComponent p S₂ hs₂ h2]
  rw [binomProb_eq_sum]
  have hpart :
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          IsTreeComponent G S₁ ∧ IsTreeComponent G S₂), graphWeight n p G =
      ∑ T₁ ∈ trees₁, ∑ T₂ ∈ trees₂,
        binomProb n p (fun G => IsExactTreeComponent G S₁ T₁ ∧ IsExactTreeComponent G S₂ T₂) := by
    simp_rw [binomProb_eq_sum]
    rw [← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun G : SimpleGraph (Fin n) => (G.induce (S₁ : Set _), G.induce (S₂ : Set _)))
      (fun G hG => Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2.1.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2.2.1⟩⟩)]
    refine Finset.sum_congr rfl fun ⟨T₁, T₂⟩ hp => ?_
    congr 1; ext G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Prod.mk.injEq] at hp ⊢
    unfold IsTreeComponent IsExactTreeComponent
    constructor
    · rintro ⟨⟨⟨_, c₁⟩, ⟨_, c₂⟩⟩, e₁, e₂⟩; exact ⟨⟨e₁, c₁⟩, ⟨e₂, c₂⟩⟩
    · rintro ⟨⟨e₁, c₁⟩, ⟨e₂, c₂⟩⟩
      exact ⟨⟨⟨by rw [e₁]; exact (Finset.mem_filter.mp hp.1).2, c₁⟩,
        ⟨by rw [e₂]; exact (Finset.mem_filter.mp hp.2).2, c₂⟩⟩, e₁, e₂⟩
  rw [hpart, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  calc ∑ T₁ ∈ trees₁, ∑ T₂ ∈ trees₂,
        binomProb n p (fun G => IsExactTreeComponent G S₁ T₁ ∧ IsExactTreeComponent G S₂ T₂) *
          (1 - (p : ℝ)) ^ (s₁ * s₂)
      = ∑ _T₁ ∈ trees₁, ∑ _T₂ ∈ trees₂,
          ((p : ℝ) ^ (s₁ - 1) * (1 - (p : ℝ)) ^ (s₁ * (n - s₁) + s₁.choose 2 - (s₁ - 1)) *
          ((p : ℝ) ^ (s₂ - 1) * (1 - (p : ℝ)) ^ (s₂ * (n - s₂) + s₂.choose 2 - (s₂ - 1)))) :=
        Finset.sum_congr rfl fun T₁ hT₁ => Finset.sum_congr rfl fun T₂ hT₂ => hexact T₁ hT₁ T₂ hT₂
    _ = _ := by
        rw [Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_const, nsmul_eq_mul, card_labeled_trees_finset S₂ hs₂ h2]]
        rw [Finset.sum_const, nsmul_eq_mul, card_labeled_trees_finset S₁ hs₁ h1]
        push_cast; ring

/-- Count of isolated tree components of size in `[k, l]`. -/
noncomputable def countTrees {n : ℕ} (k l : ℕ) (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Finset (Fin n))).filter fun S =>
    k ≤ S.card ∧ S.card ≤ l ∧ IsTreeComponent G S).card : ℝ)

lemma two_le_countTrees_imp_le_secondLargest {n k l : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 1 ≤ k) (h : 2 ≤ countTrees k l G) : k ≤ secondLargestComponentOrder G := by
  classical
  unfold countTrees at h
  have hc : 2 ≤ ((Finset.univ : Finset (Finset (Fin n))).filter fun S =>
      k ≤ S.card ∧ S.card ≤ l ∧ IsTreeComponent G S).card := by
    exact_mod_cast h
  obtain ⟨S₁, hS₁, S₂, hS₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hc)
  obtain ⟨hk₁, _, ht₁⟩ := (Finset.mem_filter.mp hS₁).2
  obtain ⟨hk₂, _, ht₂⟩ := (Finset.mem_filter.mp hS₂).2
  have hdisj := isTreeComponent_disjoint ht₁ ht₂ hne
  have hne₁ : S₁.Nonempty := Finset.card_pos.mp (by omega)
  have hne₂ : S₂.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₁, hv₁⟩ := hne₁
  obtain ⟨v₂, hv₂⟩ := hne₂
  have hsupp : ∀ (S : Finset (Fin n)) (v : Fin n), IsTreeComponent G S → v ∈ S →
      (G.connectedComponentMk v).supp = (S : Set (Fin n)) := by
    intro S v ht hv; ext w
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Finset.mem_coe]
    constructor
    · intro hw
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hw.symm
      have hwlk : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ S → b ∈ S := by
        intro a b q; induction q with
        | nil => exact id
        | cons hadj _ ih =>
          intro ha; apply ih; by_contra hb; exact ht.2 _ ha _ hb hadj
      exact hwlk p hv
    · intro hw
      obtain ⟨p⟩ := ht.1.connected ⟨v, hv⟩ ⟨w, hw⟩
      have hr : G.Reachable v w := ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
      exact (SimpleGraph.ConnectedComponent.eq.mpr hr).symm
  have hCne : G.connectedComponentMk v₁ ≠ G.connectedComponentMk v₂ := fun heq => by
    have hv₂' : v₂ ∈ (G.connectedComponentMk v₁).supp := by
      rw [heq]; exact rfl
    rw [hsupp S₁ v₁ ht₁ hv₁] at hv₂'
    exact Finset.disjoint_left.mp hdisj hv₂' hv₂
  exact le_secondLargestComponentOrder_of_two G k _ _ hCne
    (by rw [hsupp S₁ v₁ ht₁ hv₁, Set.ncard_coe_finset]; exact hk₁)
    (by rw [hsupp S₂ v₂ ht₂ hv₂, Set.ncard_coe_finset]; exact hk₂)

/-- Exact first moment of `countTrees k l`. -/
lemma exp_countTrees {n k l : ℕ} (hk : 1 ≤ k) (p : unitInterval) :
    ∑ G : SimpleGraph (Fin n), graphWeight n p G * countTrees k l G =
      ∑ s ∈ Finset.Icc k l, treeMu n s (p : ℝ) := by
  classical
  let fam := (Finset.univ : Finset (Finset (Fin n))).filter fun S => k ≤ S.card ∧ S.card ≤ l
  have hrewrite : ∀ G : SimpleGraph (Fin n),
      countTrees k l G = ∑ S ∈ fam, if IsTreeComponent G S then (1 : ℝ) else 0 := by
    intro G; unfold countTrees
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext S; simp [fam, and_assoc]
  simp_rw [hrewrite, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ S ∈ fam,
      ∑ G : SimpleGraph (Fin n), graphWeight n p G * (if IsTreeComponent G S then (1 : ℝ) else 0) =
      binomProb n p (fun G => IsTreeComponent G S) := by
    intro S _; rw [binomProb_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun G _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc k l)
    (fun S hS => Finset.mem_Icc.mpr (Finset.mem_filter.mp hS).2)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs1 : 1 ≤ s := hk.trans (Finset.mem_Icc.mp hs).1
  rw [Finset.sum_congr rfl fun S hS =>
    binomProb_isTreeComponent p S (Finset.mem_filter.mp hS).2 hs1]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (fam.filter fun S => S.card = s).card = n.choose s := by
    have : fam.filter (fun S => S.card = s) = (Finset.univ : Finset (Fin n)).powersetCard s := by
      ext S; simp [fam, Finset.mem_powersetCard]
      intro h; subst h; exact Finset.mem_Icc.mp hs
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]; unfold treeMu; ring

/-- Master Chebyshev lower bound for `L₂ ≥ k` via isolated trees of sizes in `[k, l]`.
Notice the factor `ρ` satisfies `(1 - s₁/n) / (1 - p)^s₁ ≤ ρ` for all `s₁ ∈ [k, l]`,
so `ρ = 1` works **exactly** at `p = 1/n`, and `ρ = exp(2 λ l / n)` works at `p = λ/n`! -/
lemma prob_lt_two_trees_le {n k l : ℕ} (hk : 1 ≤ k) (_hln : l ≤ n)
    (p : unitInterval) (hp1 : (p : ℝ) < 1)
    {ρ : ℝ} (hρ_ge : 1 ≤ ρ)
    (hρ : ∀ s₁ ∈ Finset.Icc k l, ∀ s₂ ∈ Finset.Icc k l,
      ((n - s₁).choose s₂ : ℝ) ≤ ρ ^ s₂ * (n.choose s₂ : ℝ) * (1 - (p : ℝ)) ^ (s₁ * s₂))
    (hμ_gt : 2 < ∑ s ∈ Finset.Icc k l, treeMu n s (p : ℝ)) :
    binomProb n p (fun G => secondLargestComponentOrder G < k) ≤
      ((ρ ^ l - 1) * (∑ s ∈ Finset.Icc k l, treeMu n s (p : ℝ)) ^ 2 +
        (∑ s ∈ Finset.Icc k l, treeMu n s (p : ℝ))) /
      ((∑ s ∈ Finset.Icc k l, treeMu n s (p : ℝ)) - 2) ^ 2 := by
  classical
  let μ := ∑ s ∈ Finset.Icc k l, treeMu n s (p : ℝ)
  let fam := (Finset.univ : Finset (Finset (Fin n))).filter fun S => k ≤ S.card ∧ S.card ≤ l
  have hmean : ∑ G : SimpleGraph (Fin n), graphWeight n p G * countTrees k l G = μ :=
    exp_countTrees hk p
  -- Second moment E[M(M-1)] ≤ ρ^l * μ^2
  have hpair_exp :
      ∑ G : SimpleGraph (Fin n), graphWeight n p G * (countTrees k l G * (countTrees k l G - 1)) ≤
      ρ ^ l * μ ^ 2 := by
    have hexpand : ∀ G : SimpleGraph (Fin n),
        countTrees k l G * (countTrees k l G - 1) =
        ∑ S₁ ∈ fam, ∑ S₂ ∈ fam.erase S₁,
          if IsTreeComponent G S₁ ∧ IsTreeComponent G S₂ then (1 : ℝ) else 0 := by
      intro G
      have hcnt : countTrees k l G = ∑ S ∈ fam, if IsTreeComponent G S then (1 : ℝ) else 0 := by
        unfold countTrees; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext S; simp [fam, and_assoc]
      rw [hcnt]
      calc (∑ S₁ ∈ fam, if IsTreeComponent G S₁ then (1 : ℝ) else 0) *
              ((∑ S₂ ∈ fam, if IsTreeComponent G S₂ then (1 : ℝ) else 0) - 1)
          = ∑ S₁ ∈ fam, (if IsTreeComponent G S₁ then (1 : ℝ) else 0) *
              ((∑ S₂ ∈ fam, if IsTreeComponent G S₂ then (1 : ℝ) else 0) - 1) := Finset.sum_mul ..
        _ = ∑ S₁ ∈ fam, ∑ S₂ ∈ fam.erase S₁,
              if IsTreeComponent G S₁ ∧ IsTreeComponent G S₂ then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
            have := Finset.add_sum_erase fam (fun S₂ => if IsTreeComponent G S₂ then (1 : ℝ) else 0) hS₁
            by_cases h1 : IsTreeComponent G S₁
            · simp only [h1, ite_true, one_mul, true_and] at this ⊢
              linarith
            · simp [h1]
    simp_rw [hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        ∑ S₁ ∈ fam, ∑ G : SimpleGraph (Fin n), ∑ S₂ ∈ fam.erase S₁,
          graphWeight n p G * (if IsTreeComponent G S₁ ∧ IsTreeComponent G S₂ then (1 : ℝ) else 0) =
        ∑ S₁ ∈ fam, ∑ S₂ ∈ fam.erase S₁,
          binomProb n p (fun G => IsTreeComponent G S₁ ∧ IsTreeComponent G S₂) := by
      refine Finset.sum_congr rfl fun S₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S₂ _ => ?_
      rw [binomProb_eq_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun G _ => by split_ifs <;> ring
    rw [hswap]
    have hbound_S1 : ∀ S₁ ∈ fam,
        ∑ S₂ ∈ fam.erase S₁,
          binomProb n p (fun G => IsTreeComponent G S₁ ∧ IsTreeComponent G S₂) ≤
        binomProb n p (fun G => IsTreeComponent G S₁) * (ρ ^ l * μ) := by
      intro S₁ hS₁
      have hs₁_mem : S₁.card ∈ Finset.Icc k l := Finset.mem_Icc.mpr (Finset.mem_filter.mp hS₁).2
      have hdisj_sum :
          ∑ S₂ ∈ fam.erase S₁,
            binomProb n p (fun G => IsTreeComponent G S₁ ∧ IsTreeComponent G S₂) =
          ∑ S₂ ∈ fam.filter (fun S₂ => Disjoint S₁ S₂),
            binomProb n p (fun G => IsTreeComponent G S₁ ∧ IsTreeComponent G S₂) := by
        symm
        refine Finset.sum_subset (fun S₂ hS₂ => ?_) (fun S₂ hS₂ hnd => ?_)
        · obtain ⟨hf, hd⟩ := Finset.mem_filter.mp hS₂
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, hf⟩
          subst heq
          have hne : Finset.Nonempty S₂ := Finset.card_pos.mp (by
            have := hk.trans (Finset.mem_Icc.mp hs₁_mem).1; omega)
          obtain ⟨v, hv⟩ := hne
          exact Finset.disjoint_left.mp hd hv hv
        · have hne : S₂ ≠ S₁ := (Finset.mem_erase.mp hS₂).1
          have hnd' : ¬ Disjoint S₁ S₂ := fun hd => hnd (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hS₂).2, hd⟩)
          have hemp : binomProb n p (fun G => IsTreeComponent G S₁ ∧ IsTreeComponent G S₂) = 0 := by
            rw [binomProb_eq_sum]
            refine Finset.sum_eq_zero fun G hG => ?_
            have ⟨ht₁, ht₂⟩ := (Finset.mem_filter.mp hG).2
            exact (hnd' (isTreeComponent_disjoint ht₁ ht₂ hne.symm)).elim
          exact hemp
      rw [hdisj_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc k l)
        (fun S₂ hS₂ => Finset.mem_Icc.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2)]
      calc ∑ s₂ ∈ Finset.Icc k l,
            ∑ S₂ ∈ (fam.filter (Disjoint S₁)).filter (fun S₂ => S₂.card = s₂),
              binomProb n p (fun G => IsTreeComponent G S₁ ∧ IsTreeComponent G S₂)
          ≤ ∑ s₂ ∈ Finset.Icc k l,
              binomProb n p (fun G => IsTreeComponent G S₁) * (ρ ^ l * treeMu n s₂ (p : ℝ)) := by
            refine Finset.sum_le_sum fun s₂ hs₂ => ?_
            have h1 : 1 ≤ S₁.card := hk.trans (Finset.mem_Icc.mp hs₁_mem).1
            have h2 : 1 ≤ s₂ := hk.trans (Finset.mem_Icc.mp hs₂).1
            have hterm : ∀ S₂ ∈ (fam.filter (Disjoint S₁)).filter (fun S₂ => S₂.card = s₂),
                binomProb n p (fun G => IsTreeComponent G S₁ ∧ IsTreeComponent G S₂) =
                binomProb n p (fun G => IsTreeComponent G S₁) *
                  ((s₂ : ℝ) ^ (s₂ - 2) * (p : ℝ) ^ (s₂ - 1) *
                    (1 - (p : ℝ)) ^ (s₂ * (n - s₂) + s₂.choose 2 - (s₂ - 1))) /
                  (1 - (p : ℝ)) ^ (S₁.card * s₂) := by
              intro S₂ hS₂
              have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2
              have hc₂ := (Finset.mem_filter.mp hS₂).2
              have hpos : 0 < (1 - (p : ℝ)) ^ (S₁.card * s₂) := pow_pos (sub_pos.mpr hp1) _
              rw [eq_div_iff (ne_of_gt hpos)]
              have hj := binomProb_two_treeComponents p hd rfl hc₂ h1 h2
              rw [binomProb_isTreeComponent p S₂ hc₂ h2] at hj
              exact hj.trans (by ring)
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
            have hcard : ((fam.filter (Disjoint S₁)).filter (fun S₂ => S₂.card = s₂)).card =
                (n - S₁.card).choose s₂ := by
              have : (fam.filter (Disjoint S₁)).filter (fun S₂ => S₂.card = s₂) =
                  (Finset.univ \ S₁).powersetCard s₂ := by
                ext S₂; simp only [Finset.mem_filter, fam, Finset.mem_univ, true_and,
                  Finset.mem_powersetCard, Finset.subset_sdiff, Finset.subset_univ]
                constructor
                · rintro ⟨⟨_, hd⟩, hc⟩; exact ⟨hd.symm, hc⟩
                · rintro ⟨hd, hc⟩; exact ⟨⟨⟨hc ▸ (Finset.mem_Icc.mp hs₂).1, hc ▸ (Finset.mem_Icc.mp hs₂).2⟩, hd.symm⟩, hc⟩
              rw [this, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                Finset.card_univ, Fintype.card_fin]
            rw [hcard]
            have hpos : 0 < (1 - (p : ℝ)) ^ (S₁.card * s₂) := pow_pos (sub_pos.mpr hp1) _
            have hρ_le : ((n - S₁.card).choose s₂ : ℝ) / (1 - (p : ℝ)) ^ (S₁.card * s₂) ≤
                ρ ^ l * (n.choose s₂ : ℝ) := by
              rw [div_le_iff₀ hpos]
              have h1' := hρ S₁.card hs₁_mem s₂ hs₂
              have hρ_mono : ρ ^ s₂ ≤ ρ ^ l := pow_le_pow_right₀ hρ_ge (Finset.mem_Icc.mp hs₂).2
              exact h1'.trans (by
                have hnn : 0 ≤ (n.choose s₂ : ℝ) * (1 - (p : ℝ)) ^ (S₁.card * s₂) := by
                  have := sub_nonneg.mpr (le_of_lt hp1); positivity
                calc ρ ^ s₂ * (n.choose s₂ : ℝ) * (1 - (p : ℝ)) ^ (S₁.card * s₂)
                    = ρ ^ s₂ * ((n.choose s₂ : ℝ) * (1 - (p : ℝ)) ^ (S₁.card * s₂)) := by ring
                  _ ≤ ρ ^ l * ((n.choose s₂ : ℝ) * (1 - (p : ℝ)) ^ (S₁.card * s₂)) :=
                      mul_le_mul_of_nonneg_right hρ_mono hnn
                  _ = _ := by ring)
            have htail_nn : 0 ≤ binomProb n p (fun G => IsTreeComponent G S₁) *
                ((s₂ : ℝ) ^ (s₂ - 2) * (p : ℝ) ^ (s₂ - 1) *
                  (1 - (p : ℝ)) ^ (s₂ * (n - s₂) + s₂.choose 2 - (s₂ - 1))) := by
              have h1p := sub_nonneg.mpr (le_of_lt hp1)
              have hp0 := p.2.1
              have hb := binomProb_nonneg n p (fun G => IsTreeComponent G S₁)
              positivity
            calc ((n - S₁.card).choose s₂ : ℝ) *
                  (binomProb n p (fun G => IsTreeComponent G S₁) *
                    ((s₂ : ℝ) ^ (s₂ - 2) * (p : ℝ) ^ (s₂ - 1) *
                      (1 - (p : ℝ)) ^ (s₂ * (n - s₂) + s₂.choose 2 - (s₂ - 1))) /
                    (1 - (p : ℝ)) ^ (S₁.card * s₂))
                = (((n - S₁.card).choose s₂ : ℝ) / (1 - (p : ℝ)) ^ (S₁.card * s₂)) *
                    (binomProb n p (fun G => IsTreeComponent G S₁) *
                      ((s₂ : ℝ) ^ (s₂ - 2) * (p : ℝ) ^ (s₂ - 1) *
                        (1 - (p : ℝ)) ^ (s₂ * (n - s₂) + s₂.choose 2 - (s₂ - 1)))) := by ring
              _ ≤ (ρ ^ l * (n.choose s₂ : ℝ)) *
                    (binomProb n p (fun G => IsTreeComponent G S₁) *
                      ((s₂ : ℝ) ^ (s₂ - 2) * (p : ℝ) ^ (s₂ - 1) *
                        (1 - (p : ℝ)) ^ (s₂ * (n - s₂) + s₂.choose 2 - (s₂ - 1)))) :=
                  mul_le_mul_of_nonneg_right hρ_le htail_nn
              _ = binomProb n p (fun G => IsTreeComponent G S₁) * (ρ ^ l * treeMu n s₂ (p : ℝ)) := by
                  unfold treeMu; ring
        _ = binomProb n p (fun G => IsTreeComponent G S₁) * (ρ ^ l * μ) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc ∑ S₁ ∈ fam, ∑ S₂ ∈ fam.erase S₁,
            binomProb n p (fun G => IsTreeComponent G S₁ ∧ IsTreeComponent G S₂)
        ≤ ∑ S₁ ∈ fam, binomProb n p (fun G => IsTreeComponent G S₁) * (ρ ^ l * μ) :=
          Finset.sum_le_sum hbound_S1
      _ = (∑ S₁ ∈ fam, binomProb n p (fun G => IsTreeComponent G S₁)) * (ρ ^ l * μ) :=
          (Finset.sum_mul ..).symm
      _ = μ * (ρ ^ l * μ) := by
          congr 1
          rw [← hmean]
          have hrewrite : ∀ G : SimpleGraph (Fin n),
              countTrees k l G = ∑ S ∈ fam, if IsTreeComponent G S then (1 : ℝ) else 0 := by
            intro G; unfold countTrees; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext S; simp [fam, and_assoc]
          simp_rw [hrewrite, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [binomProb_eq_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun G _ => by split_ifs <;> ring
      _ = ρ ^ l * μ ^ 2 := by ring
  -- Apply Chebyshev: (μ - 2)^2 * 1_{M < 2} ≤ (M - μ)^2
  have hvar : ∑ G : SimpleGraph (Fin n), graphWeight n p G * (countTrees k l G - μ) ^ 2 ≤
      (ρ ^ l - 1) * μ ^ 2 + μ := by
    have hsq : ∑ G : SimpleGraph (Fin n), graphWeight n p G * (countTrees k l G - μ) ^ 2 =
        (∑ G, graphWeight n p G * (countTrees k l G * (countTrees k l G - 1))) + μ - μ ^ 2 := by
      have h1 : ∀ G : SimpleGraph (Fin n),
          graphWeight n p G * (countTrees k l G - μ) ^ 2 =
          graphWeight n p G * (countTrees k l G * (countTrees k l G - 1)) +
          (1 - 2 * μ) * (graphWeight n p G * countTrees k l G) +
          μ ^ 2 * graphWeight n p G := fun G => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hmean, sum_graphWeight_eq_one]
      ring
    linarith
  have hgap : 0 < μ - 2 := sub_pos.mpr hμ_gt
  rw [le_div_iff₀ (pow_pos hgap 2)]
  calc binomProb n p (fun G => secondLargestComponentOrder G < k) * (μ - 2) ^ 2
      ≤ binomProb n p (fun G => countTrees k l G < 2) * (μ - 2) ^ 2 := by
        refine mul_le_mul_of_nonneg_right (binomProb_mono fun G hlt => ?_) (sq_nonneg _)
        by_contra hge
        exact (not_lt_of_ge (two_le_countTrees_imp_le_secondLargest hk (le_of_not_gt hge))) hlt
    _ = ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => countTrees k l G < 2),
          graphWeight n p G * (μ - 2) ^ 2 := by
        rw [binomProb_eq_sum, Finset.sum_mul]
    _ ≤ ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => countTrees k l G < 2),
          graphWeight n p G * (countTrees k l G - μ) ^ 2 := by
        refine Finset.sum_le_sum fun G hG => mul_le_mul_of_nonneg_left ?_ (graphWeight_nonneg n p G)
        have hlt2 : countTrees k l G < 2 := (Finset.mem_filter.mp hG).2
        nlinarith
    _ ≤ ∑ G : SimpleGraph (Fin n), graphWeight n p G * (countTrees k l G - μ) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun G => mul_nonneg (graphWeight_nonneg n p G) (sq_nonneg _)
    _ ≤ (ρ ^ l - 1) * μ ^ 2 + μ := hvar

/-! ### Part 3: Elementary Stirling and `treeMu` bounds -/

/-- Upper Stirling bound `s! ≤ e * √s * (s/e)^s` for `s ≥ 1` (from Mathlib's `stirlingSeq'_antitone`). -/
lemma factorial_le_exp_mul_sqrt (s : ℕ) (hs : 1 ≤ s) :
    (s.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt s * ((s : ℝ) / Real.exp 1) ^ s := by
  have hs0 : s ≠ 0 := by omega
  have hmono : Stirling.stirlingSeq s ≤ Stirling.stirlingSeq 1 := by
    have := Stirling.stirlingSeq'_antitone (show 0 ≤ s - 1 by omega)
    simpa [Nat.sub_add_cancel hs] using this
  rw [Stirling.stirlingSeq_one] at hmono
  unfold Stirling.stirlingSeq at hmono
  have hden : 0 < Real.sqrt (2 * (s : ℝ)) * ((s : ℝ) / Real.exp 1) ^ s := by positivity
  rw [div_le_iff₀ hden] at hmono
  have hsqrt : Real.sqrt (2 * (s : ℝ)) = Real.sqrt 2 * Real.sqrt s :=
    Real.sqrt_mul (by norm_num) (s : ℝ)
  rw [hsqrt] at hmono
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  calc (s.factorial : ℝ)
      ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt s * ((s : ℝ) / Real.exp 1) ^ s) := hmono
    _ = Real.exp 1 * Real.sqrt s * ((s : ℝ) / Real.exp 1) ^ s := by field_simp

/-- Elementary inequality `log (1 - x) ≥ -x - x^2` for `0 ≤ x ≤ 1/2`. -/
lemma neg_sub_sq_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [← Real.exp_le_exp, Real.exp_log hpos]
  have h2 : Real.exp (x + x ^ 2) ≥ 1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2 := by
    have := Real.sum_le_exp_of_nonneg (show 0 ≤ x + x ^ 2 by positivity) 3
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  have hmul : (1 - x) * (1 + x + x ^ 2) = 1 - x ^ 3 := by ring
  have hge1 : 1 ≤ (1 - x) * Real.exp (x + x ^ 2) := by
    have hpoly : 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by
      have hid : (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) - 1 =
          x ^ 2 * (1 - x - x ^ 2 - x ^ 3) / 2 := by ring
      have hnonneg : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by nlinarith
      nlinarith [sq_nonneg x]
    exact hpoly.trans (mul_le_mul_of_nonneg_left h2 (le_of_lt hpos))
  have hexp : Real.exp (-x - x ^ 2) = (Real.exp (x + x ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)

/-- `exp (-x - x^2) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
lemma exp_neg_sub_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  have h := neg_sub_sq_le_log_one_sub hx0 hx1
  have hpos : 0 < 1 - x := by linarith
  rwa [← Real.exp_le_exp, Real.exp_log hpos] at h

/-- Upper bound on `treeMu n s p` for any `1 ≤ s ≤ n` and `0 < p ≤ 1`. -/
lemma treeMu_le {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    treeMu n s p ≤
      (n : ℝ) / (p * (n : ℝ) * Real.sqrt (2 * Real.pi) * (s : ℝ) ^ (5 / 2 : ℝ)) *
        ((p * (n : ℝ) * Real.exp (1 - p * (n : ℝ))) ^ s) *
        Real.exp (p * (s : ℝ) ^ 2 / 2 + 3 * p * (s : ℝ) / 2) := by
  unfold treeMu
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hs.trans hsn)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hch_le : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos s))]
    have := Nat.descFactorial_eq_factorial_mul_choose n s
    have hdesc := Nat.descFactorial_le_pow n s
    exact_mod_cast (by linarith [this, hdesc] : n.choose s * s.factorial ≤ n ^ s)
  have hst := Stirling.le_factorial_stirling s
  have hfac_lb : 0 < Real.sqrt (2 * Real.pi * s) * ((s : ℝ) / Real.exp 1) ^ s := by positivity
  have hch_st : (n.choose s : ℝ) ≤
      (n : ℝ) ^ s / (Real.sqrt (2 * Real.pi * s) * ((s : ℝ) / Real.exp 1) ^ s) :=
    hch_le.trans (div_le_div_of_nonneg_left (by positivity) hfac_lb hst)
  have hexp_le : (1 - p) ^ (s * (n - s) + s.choose 2 - (s - 1)) ≤
      Real.exp (-p * ((s * (n - s) + s.choose 2 - (s - 1) : ℕ) : ℝ)) := by
    calc (1 - p) ^ (s * (n - s) + s.choose 2 - (s - 1))
        ≤ (Real.exp (-p)) ^ (s * (n - s) + s.choose 2 - (s - 1)) :=
          pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = Real.exp (-p * ((s * (n - s) + s.choose 2 - (s - 1) : ℕ) : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hnat_ge : (s : ℝ) * n - (s : ℝ) ^ 2 / 2 - 3 * (s : ℝ) / 2 ≤
      ((s * (n - s) + s.choose 2 - (s - 1) : ℕ) : ℝ) := by
    have hsub_le : s - 1 ≤ s * (n - s) + s.choose 2 := by
      by_cases hs1 : s = 1
      · subst hs1; simp
      · have h2 : 2 ≤ s := by omega
        have : s - 1 ≤ s.choose 2 := by
          rw [Nat.choose_two_right]
          have : 2 * (s - 1) ≤ s * (s - 1) := Nat.mul_le_mul_right _ h2
          omega
        omega
    have hch2 : ((s.choose 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ s * (s - 1) := Nat.even_mul_pred_self s |>.two_dvd
      have hcast : ((s * (s - 1) / 2 : ℕ) : ℝ) * 2 = ((s * (s - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hs1' : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
      rw [Nat.cast_mul, hs1'] at hcast; linarith
    rw [Nat.cast_sub hsub_le, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsn, hch2, Nat.cast_sub hs]
    push_cast; linarith
  have hexp_bound : Real.exp (-p * ((s * (n - s) + s.choose 2 - (s - 1) : ℕ) : ℝ)) ≤
      Real.exp (-(p * n) * s) * Real.exp (p * s ^ 2 / 2 + 3 * p * s / 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith
  have hcomb :
      (n.choose s : ℝ) * (s : ℝ) ^ (s - 2) * p ^ (s - 1) *
        (1 - p) ^ (s * (n - s) + s.choose 2 - (s - 1)) ≤
      ((n : ℝ) ^ s / (Real.sqrt (2 * Real.pi * s) * ((s : ℝ) / Real.exp 1) ^ s)) *
        (s : ℝ) ^ (s - 2) * p ^ (s - 1) *
        (Real.exp (-(p * n) * s) * Real.exp (p * s ^ 2 / 2 + 3 * p * s / 2)) := by
    have h1 := mul_le_mul_of_nonneg_right hch_st (show 0 ≤ (s : ℝ) ^ (s - 2) * p ^ (s - 1) by positivity)
    have h2 := mul_le_mul h1 (hexp_le.trans hexp_bound)
      (pow_nonneg (sub_nonneg.mpr hp1) _) (by positivity)
    linarith
  refine hcomb.trans_eq ?_
  have hs_pow : (s : ℝ) ^ s = (s : ℝ) ^ (s - 2) * (s : ℝ) ^ 2 ∨ s = 1 := by
    by_cases hs1 : s = 1
    · exact Or.inr hs1
    · left; have heq : s = (s - 2) + 2 := by omega
      calc (s : ℝ) ^ s = (s : ℝ) ^ ((s - 2) + 2) := by rw [← heq]
        _ = (s : ℝ) ^ (s - 2) * (s : ℝ) ^ 2 := pow_add ..
  have hp_pow : p ^ (s - 1) = p ^ s / p := by
    conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    field_simp
  have hsq : Real.sqrt (2 * Real.pi * s) = Real.sqrt (2 * Real.pi) * Real.sqrt s :=
    Real.sqrt_mul (by positivity) (s : ℝ)
  have hrpow : (s : ℝ) ^ (5 / 2 : ℝ) = (s : ℝ) ^ 2 * Real.sqrt s := by
    rw [Real.sqrt_eq_rpow, show (s : ℝ) ^ 2 = (s : ℝ) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_add hs_pos]
    norm_num
  have hexp_s : Real.exp (-(p * n) * s) * (Real.exp 1) ^ s = (Real.exp (1 - p * n)) ^ s := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  have hmul_pow : (p * n * Real.exp (1 - p * n)) ^ s =
      p ^ s * (n : ℝ) ^ s * (Real.exp (1 - p * n)) ^ s := by
    rw [mul_pow, mul_pow]
  rw [hsq, hrpow, hp_pow, hmul_pow, ← hexp_s]
  rcases hs_pow with hsp | hs1
  · rw [div_pow, hsp]
    have hsp_ne : (s : ℝ) ^ (s - 2) ≠ 0 := by positivity
    have hes_ne : (Real.exp 1) ^ s ≠ 0 := by positivity
    field_simp
  · subst hs1
    simp only [Nat.cast_one, Nat.reduceSub, pow_zero, one_pow, pow_one, Real.sqrt_one, mul_one]
    field_simp

/-- Lower bound on `treeMu n s p` for `1 ≤ s`, `2 * s ≤ n`, `0 < p ≤ 1/2`. -/
lemma treeMu_ge {n s : ℕ} (hs : 1 ≤ s) (hsn : 2 * s ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    (n : ℝ) / (p * (n : ℝ) * Real.exp 1 * (s : ℝ) ^ (5 / 2 : ℝ)) *
        ((p * (n : ℝ) * Real.exp (1 - p * (n : ℝ))) ^ s) *
        Real.exp (-((s : ℝ) ^ 2 / (2 * (n : ℝ))) + p * (s : ℝ) ^ 2 / 2 -
          (s : ℝ) ^ 3 / (n : ℝ) ^ 2 - p ^ 2 * (s : ℝ) * (n : ℝ)) ≤
      treeMu n s p := by
  unfold treeMu
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hch_ge : (n : ℝ) ^ s / (s.factorial : ℝ) * Real.exp (-((s : ℝ) ^ 2 / (2 * n)) - (s : ℝ) ^ 3 / n ^ 2) ≤
      (n.choose s : ℝ) := by
    have hdesc : (n.choose s : ℝ) * (s.factorial : ℝ) = ∏ j ∈ Finset.range s, ((n : ℝ) - j) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n s
      have h2 := Nat.descFactorial_eq_prod_range n s
      have hnat : n.choose s * s.factorial = ∏ j ∈ Finset.range s, (n - j) := by linarith
      rw [← Nat.cast_mul, hnat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact_mod_cast Nat.cast_sub (by omega : j ≤ n)
    have hprod_lb : (n : ℝ) ^ s * Real.exp (-((s : ℝ) ^ 2 / (2 * n)) - (s : ℝ) ^ 3 / n ^ 2) ≤
        ∏ j ∈ Finset.range s, ((n : ℝ) - j) := by
      have hfact : ∏ j ∈ Finset.range s, ((n : ℝ) - j) =
          (n : ℝ) ^ s * ∏ j ∈ Finset.range s, (1 - (j : ℝ) / n) := by
        rw [show (n : ℝ) ^ s = ∏ _j ∈ Finset.range s, (n : ℝ) by simp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by field_simp
      rw [hfact]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc Real.exp (-((s : ℝ) ^ 2 / (2 * n)) - (s : ℝ) ^ 3 / n ^ 2)
          ≤ Real.exp (∑ j ∈ Finset.range s, (-(j : ℝ) / n - ((j : ℝ) / n) ^ 2)) := by
            refine Real.exp_le_exp.mpr ?_
            rw [Finset.sum_sub_distrib]
            have hs1' : ∑ j ∈ Finset.range s, (-(j : ℝ) / n) ≥ -((s : ℝ) ^ 2 / (2 * n)) := by
              rw [show ∑ j ∈ Finset.range s, (-(j : ℝ) / n) = -(∑ j ∈ Finset.range s, (j : ℝ)) / n by
                rw [← Finset.sum_neg_distrib, ← Finset.sum_div]]
              have hsum : ∑ j ∈ Finset.range s, (j : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
                have := Finset.sum_range_id s
                have hd : 2 ∣ s * (s - 1) := (Nat.even_mul_pred_self s).two_dvd
                have hcast : ((s * (s - 1) / 2 : ℕ) : ℝ) * 2 = ((s * (s - 1) : ℕ) : ℝ) := by
                  exact_mod_cast Nat.div_mul_cancel hd
                rw [Nat.cast_mul, Nat.cast_sub hs] at hcast
                have hsumN : (∑ j ∈ Finset.range s, (j : ℝ)) = ((∑ j ∈ Finset.range s, j : ℕ) : ℝ) := by
                  push_cast; rfl
                rw [hsumN, this]; push_cast at hcast ⊢; linarith
              rw [hsum]; have : 0 ≤ (s : ℝ) / (2 * n) := by positivity
              have : (s : ℝ) * ((s : ℝ) - 1) / 2 ≤ (s : ℝ) ^ 2 / 2 := by nlinarith
              have hle_div : (s : ℝ) * ((s : ℝ) - 1) / 2 / n ≤ (s : ℝ) ^ 2 / (2 * n) := by
                have := div_le_div_of_nonneg_right this (le_of_lt hn_pos)
                simpa [div_div] using this
              rw [neg_div]; linarith
            have hs2' : ∑ j ∈ Finset.range s, ((j : ℝ) / n) ^ 2 ≤ (s : ℝ) ^ 3 / n ^ 2 := by
              calc ∑ j ∈ Finset.range s, ((j : ℝ) / n) ^ 2
                  ≤ ∑ _j ∈ Finset.range s, ((s : ℝ) / n) ^ 2 :=
                    Finset.sum_le_sum fun j hj => by
                      rw [Finset.mem_range] at hj
                      gcongr
                _ = (s : ℝ) * ((s : ℝ) / n) ^ 2 := by simp
                _ = (s : ℝ) ^ 3 / n ^ 2 := by ring
            linarith
        _ = ∏ j ∈ Finset.range s, Real.exp (-(j : ℝ) / n - ((j : ℝ) / n) ^ 2) := Real.exp_sum ..
        _ ≤ ∏ j ∈ Finset.range s, (1 - (j : ℝ) / n) := by
            have hstep : ∀ j ∈ Finset.range s,
                Real.exp (-(j : ℝ) / n - ((j : ℝ) / n) ^ 2) ≤ 1 - (j : ℝ) / n := fun j hj => by
              rw [Finset.mem_range] at hj
              have hx1 : (j : ℝ) / n ≤ 1 / 2 := by
                rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
                have : (j : ℝ) ≤ s := by exact_mod_cast le_of_lt hj
                have : 2 * (s : ℝ) ≤ n := by exact_mod_cast hsn
                linarith
              simpa [neg_div] using exp_neg_sub_sq_le_one_sub (by positivity) hx1
            have hind : ∀ S : Finset ℕ, S ⊆ Finset.range s →
                ∏ j ∈ S, Real.exp (-(j : ℝ) / n - ((j : ℝ) / n) ^ 2) ≤
                ∏ j ∈ S, (1 - (j : ℝ) / n) := by
              intro S; induction S using Finset.induction_on with
              | empty => intro _; simp
              | @insert j S hj ih =>
                intro hsub
                rw [Finset.prod_insert hj, Finset.prod_insert hj]
                have hjs : j ∈ Finset.range s := hsub (Finset.mem_insert_self j S)
                have hSsub : S ⊆ Finset.range s := (Finset.subset_insert j S).trans hsub
                refine mul_le_mul (hstep j hjs) (ih hSsub)
                  (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) ?_
                have hx1 : (j : ℝ) / n ≤ 1 / 2 := by
                  rw [Finset.mem_range] at hjs
                  rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
                  have : (j : ℝ) ≤ s := by exact_mod_cast le_of_lt hjs
                  have : 2 * (s : ℝ) ≤ n := by exact_mod_cast hsn
                  linarith
                linarith
            exact hind (Finset.range s) Finset.Subset.rfl
    rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos s))]
    linarith [hdesc, hprod_lb]
  have hfac_ub := factorial_le_exp_mul_sqrt s hs
  have hch_lb : (n : ℝ) ^ s / (Real.exp 1 * Real.sqrt s * ((s : ℝ) / Real.exp 1) ^ s) *
      Real.exp (-((s : ℝ) ^ 2 / (2 * n)) - (s : ℝ) ^ 3 / n ^ 2) ≤ (n.choose s : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))) hch_ge
    exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos s)) hfac_ub
  have hexp_ge : Real.exp ((-p - p ^ 2) * (s * n - s ^ 2 / 2)) ≤
      (1 - p) ^ (s * (n - s) + s.choose 2 - (s - 1)) := by
    have hpow : Real.exp ((-p - p ^ 2) * ((s * (n - s) + s.choose 2 - (s - 1) : ℕ) : ℝ)) ≤
        (1 - p) ^ (s * (n - s) + s.choose 2 - (s - 1)) := by
      calc Real.exp ((-p - p ^ 2) * ((s * (n - s) + s.choose 2 - (s - 1) : ℕ) : ℝ))
          = (Real.exp (-p - p ^ 2)) ^ (s * (n - s) + s.choose 2 - (s - 1)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - p) ^ (s * (n - s) + s.choose 2 - (s - 1)) :=
            pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (exp_neg_sub_sq_le_one_sub (le_of_lt hp0) hp1) _
    refine le_trans (Real.exp_le_exp.mpr ?_) hpow
    have hnat_le : ((s * (n - s) + s.choose 2 - (s - 1) : ℕ) : ℝ) ≤ s * n - s ^ 2 / 2 := by
      have hsub_le : s - 1 ≤ s * (n - s) + s.choose 2 := by
        by_cases hs1 : s = 1
        · subst hs1; simp
        · have : s - 1 ≤ s.choose 2 := by
            rw [Nat.choose_two_right]
            have : 2 * (s - 1) ≤ s * (s - 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          omega
      have hch2 : ((s.choose 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right]
        have hd : 2 ∣ s * (s - 1) := (Nat.even_mul_pred_self s).two_dvd
        have hcast : ((s * (s - 1) / 2 : ℕ) : ℝ) * 2 = ((s * (s - 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hd
        rw [Nat.cast_mul, Nat.cast_sub hs] at hcast; linarith
      rw [Nat.cast_sub hsub_le, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : s ≤ n),
        hch2, Nat.cast_sub hs]
      push_cast; nlinarith
    nlinarith
  have hmain : (n : ℝ) ^ s / (Real.exp 1 * Real.sqrt s * ((s : ℝ) / Real.exp 1) ^ s) *
      Real.exp (-((s : ℝ) ^ 2 / (2 * n)) - (s : ℝ) ^ 3 / n ^ 2) *
      ((s : ℝ) ^ (s - 2) * p ^ (s - 1)) *
      Real.exp ((-p - p ^ 2) * (s * n - s ^ 2 / 2)) ≤
      (n.choose s : ℝ) * (s : ℝ) ^ (s - 2) * p ^ (s - 1) *
        (1 - p) ^ (s * (n - s) + s.choose 2 - (s - 1)) := by
    have h1 := mul_le_mul_of_nonneg_right hch_lb (show 0 ≤ (s : ℝ) ^ (s - 2) * p ^ (s - 1) by positivity)
    have h2 := mul_le_mul h1 hexp_ge (le_of_lt (Real.exp_pos _)) (by positivity)
    linarith
  refine le_trans ?_ hmain
  have hcomb_exp :
      Real.exp (-((s : ℝ) ^ 2 / (2 * n)) - (s : ℝ) ^ 3 / n ^ 2) *
      Real.exp ((-p - p ^ 2) * (s * n - s ^ 2 / 2)) ≥
      Real.exp (-(p * n) * s) *
        Real.exp (-((s : ℝ) ^ 2 / (2 * (n : ℝ))) + p * (s : ℝ) ^ 2 / 2 -
          (s : ℝ) ^ 3 / (n : ℝ) ^ 2 - p ^ 2 * (s : ℝ) * (n : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ p ^ 2 * (s : ℝ) ^ 2 / 2 := by positivity
    linarith
  have hrpow : (s : ℝ) ^ (5 / 2 : ℝ) = (s : ℝ) ^ 2 * Real.sqrt s := by
    rw [Real.sqrt_eq_rpow, show (s : ℝ) ^ 2 = (s : ℝ) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_add hs_pos]; norm_num
  have hp_pow : p ^ (s - 1) = p ^ s / p := by
    conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    field_simp
  have hexp_s : Real.exp (-(p * n) * s) * (Real.exp 1) ^ s = (Real.exp (1 - p * n)) ^ s := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  have hmul_pow : (p * n * Real.exp (1 - p * n)) ^ s =
      p ^ s * (n : ℝ) ^ s * (Real.exp (1 - p * n)) ^ s := by rw [mul_pow, mul_pow]
  calc (n : ℝ) / (p * n * Real.exp 1 * (s : ℝ) ^ (5 / 2 : ℝ)) *
        ((p * n * Real.exp (1 - p * n)) ^ s) *
        Real.exp (-((s : ℝ) ^ 2 / (2 * (n : ℝ))) + p * (s : ℝ) ^ 2 / 2 -
          (s : ℝ) ^ 3 / (n : ℝ) ^ 2 - p ^ 2 * (s : ℝ) * (n : ℝ))
      = ((n : ℝ) ^ s / (Real.exp 1 * Real.sqrt s * ((s : ℝ) / Real.exp 1) ^ s)) *
        ((s : ℝ) ^ (s - 2) * p ^ (s - 1)) *
        (Real.exp (-(p * n) * s) *
          Real.exp (-((s : ℝ) ^ 2 / (2 * (n : ℝ))) + p * (s : ℝ) ^ 2 / 2 -
            (s : ℝ) ^ 3 / (n : ℝ) ^ 2 - p ^ 2 * (s : ℝ) * (n : ℝ))) := by
        rw [hrpow, hp_pow, hmul_pow, ← hexp_s]
        by_cases hs1 : s = 1
        · subst hs1; simp; field_simp
        · have hsp : (s : ℝ) ^ s = (s : ℝ) ^ (s - 2) * (s : ℝ) ^ 2 := by
            have heq : s = (s - 2) + 2 := by omega
            calc (s : ℝ) ^ s = (s : ℝ) ^ ((s - 2) + 2) := by rw [← heq]
              _ = (s : ℝ) ^ (s - 2) * (s : ℝ) ^ 2 := pow_add ..
          rw [div_pow, hsp]
          have : (s : ℝ) ^ (s - 2) ≠ 0 := by positivity
          have : (Real.exp 1) ^ s ≠ 0 := by positivity
          field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left hcomb_exp (by positivity) |>.trans_eq (by ring)

end TreeMoments

end JSP000613
