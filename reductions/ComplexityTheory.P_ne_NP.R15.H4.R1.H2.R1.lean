import OMAReductions.R_ComplexityTheory_P_ne_NP_R15_H4_R1
import Mathlib

-- Credit: @Zauberio

/-!
# Mathon's Reduction (1979): `Graph Automorphism (GA) ∉ P` implies `Graph Non-Isomorphism (GNI) ∉ P`

This reduction formalizes the classical Turing reduction from Simple Undirected Graph Automorphism
(`GA`, deciding whether a simple undirected graph admits a nontrivial automorphism `σ ≠ 1`) to
Directed Graph Non-Isomorphism (`GNI`, `OMA.R_ComplexityTheory_P_ne_NP_R15_H4_R1.H2`), via
vertex individualization (Mathon 1979; Köbler–Schöning–Torán 1993).

An instance `x : List Bool` of `GA` encodes a vertex count `n ≥ 2` in unary (`1^n ++ [false]`)
followed by the `n × n` adjacency bit-matrix `A` of a simple undirected graph (loopless and
symmetric).

## Proof of `main`

Suppose `D := GNI ∈ P` decides non-isomorphism of `n`-vertex directed graphs.
1. For any simple (loopless) graph `G` with adjacency matrix `A` on `n ≥ 2` vertices and any
   vertex `u < n`, individualize `u` by adding a single self-loop at `(u, u)`:
   `A_u := A.set (u * n + u) true`.
2. Because `G` is loopless, `u` is the unique vertex with a self-loop in `G_u`, and `v` is the
   unique vertex with a self-loop in `G_v`. Hence any directed graph isomorphism `e : G_u ≅ G_v`
   must satisfy `e u = v` and restrict to an automorphism `e ∈ Aut(G)` (and conversely).
3. A graph `G` admits a nontrivial automorphism `σ ≠ 1` if and only if some vertex `a` is moved
   (`σ a ≠ a`), which by passing to `σ` or `σ⁻¹` holds iff there exist `0 ≤ v < u < n` and
   `σ ∈ Aut(G)` with `σ u = v`, equivalently `!D (1^n ++ [false] ++ A_u ++ A_v) = true`.
4. Applying `H1` (polynomial-time oracle-loop closure) places `GA ∈ P`, contradicting `H2`
   (`GA ∉ P`).

* `H1` (true, TM closure): given a polynomial-time decider `D`, verifying `2 ≤ n`, `|A| = n²`,
  looplessness, symmetry, and looping over all `0 ≤ v < u < n` to query `!D (encUnary n ++ A_u ++ A_v)`
  preserves `IsPolyTime`.
* `H2` (open core, `GA ∉ P`): no polynomial-time algorithm decides whether a simple undirected
  graph has a nontrivial automorphism.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R15_H4_R1_H2_R1

open ComplexityTheory

/-- Polynomial-time oracle-loop closure for Mathon's `GA ≤_T^p GNI` reduction: given any
polynomial-time decision problem `D`, validating a simple undirected graph `(n, A)` with `n ≥ 2`
and checking whether `!D (1^n ++ [false] ++ A_u ++ A_v)` holds for some `0 ≤ v < u < n` preserves
`IsPolyTime`. -/
def H1 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let encUnary : ℕ → List Bool := fun k => List.replicate k true ++ [false]
  let isSimple : ℕ → List Bool → Bool := fun n A =>
    (List.range n).all (fun i => !(A[i * n + i]?.getD false)) &&
    (List.range n).all (fun i => (List.range i).all fun j =>
      A[i * n + j]?.getD false == A[j * n + i]?.getD false)
  ∀ D : DecisionProblem, IsPolyTime D →
    IsPolyTime (fun x =>
      match unary x with
      | none => false
      | some (n, A) =>
        if decide (2 ≤ n ∧ A.length = n * n) && isSimple n A then
          (List.range n).any fun u =>
            (List.range u).any fun v =>
              !D (encUnary n ++ A.set (u * n + u) true ++ A.set (v * n + v) true)
        else false)

/-- Simple Undirected Graph Automorphism (`GA ∉ P`): no polynomial-time algorithm decides whether
an `n`-vertex simple undirected graph (`n ≥ 2`, loopless, symmetric `n × n` adjacency matrix)
admits a nontrivial automorphism `σ ≠ 1`. -/
def H2 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  ∀ L : DecisionProblem,
    (∀ x : List Bool, L x = true ↔
      match unary x with
      | none => False
      | some (n, A) =>
        2 ≤ n ∧ A.length = n * n ∧
        (∀ i : Fin n, A[i.1 * n + i.1]? = some false) ∧
        (∀ i j : Fin n, A[i.1 * n + j.1]? = A[j.1 * n + i.1]?) ∧
        ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧
          ∀ i j : Fin n, A[i.1 * n + j.1]? = A[(σ i).1 * n + (σ j).1]?) →
    L ∉ P

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R15_H4_R1.H2 := by
  intro hOracle hGA hGNI_in_P
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let encUnary : ℕ → List Bool := fun k => List.replicate k true ++ [false]
  let isSimple : ℕ → List Bool → Bool := fun n A =>
    (List.range n).all (fun i => !(A[i * n + i]?.getD false)) &&
    (List.range n).all (fun i => (List.range i).all fun j =>
      A[i * n + j]?.getD false == A[j * n + i]?.getD false)
  let D : DecisionProblem := fun x =>
    match unary x with
    | none => false
    | some (n, bs) =>
      decide (2 ≤ n ∧ bs.length = 2 * n * n ∧
        ¬ ∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n,
          bs[i.1 * n + j.1]? = bs[n * n + (e i).1 * n + (e j).1]?)
  have hD : IsPolyTime D := hGNI_in_P
  let L : DecisionProblem := fun x =>
    match unary x with
    | none => false
    | some (n, A) =>
      if decide (2 ≤ n ∧ A.length = n * n) && isSimple n A then
        (List.range n).any fun u =>
          (List.range u).any fun v =>
            !D (encUnary n ++ A.set (u * n + u) true ++ A.set (v * n + v) true)
      else false
  have hL_poly : IsPolyTime L := hOracle D hD
  have hunary_enc : ∀ n bs, unary (encUnary n ++ bs) = some (n, bs) := by
    intro n; induction n with
    | zero => intro bs; rfl
    | succ n ih =>
      intro bs
      change (unary (encUnary n ++ bs)).map (fun p => (p.1 + 1, p.2)) = some (n + 1, bs)
      rw [ih bs]; rfl
  have hidx_lt : ∀ {n : ℕ} (i j : Fin n), i.1 * n + j.1 < n * n := by
    intro n i j
    have h1 : (i.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.2
    have h2 : (i.1 + 1) * n = i.1 * n + n := by ring
    omega
  have hidx_inj : ∀ {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n),
      i₁.1 * n + j₁.1 = i₂.1 * n + j₂.1 → i₁ = i₂ ∧ j₁ = j₂ := by
    intro n i₁ j₁ i₂ j₂ heq
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i₁)
    have hmod : j₁.1 = j₂.1 := by
      have h1 : (i₁.1 * n + j₁.1) % n = j₁.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.2]
      have h2 : (i₂.1 * n + j₂.1) % n = j₂.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.2]
      rw [← h1, heq, h2]
    have hdiv : i₁.1 = i₂.1 := by
      have h1 : (i₁.1 * n + j₁.1) / n = i₁.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j₁.2, add_zero]
      have h2 : (i₂.1 * n + j₂.1) / n = i₂.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j₂.2, add_zero]
      rw [← h1, heq, h2]
    exact ⟨Fin.ext hdiv, Fin.ext hmod⟩
  have hget_some_eq : ∀ {A : List Bool} {p q : ℕ} (hp : p < A.length) (hq : q < A.length),
      (A[p]?.getD false == A[q]?.getD false) = true ↔ A[p]? = A[q]? := by
    intro A p q hp hq
    rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq]
    simp
  have hsimple_iff : ∀ (n : ℕ) (A : List Bool), A.length = n * n →
      (isSimple n A = true ↔
        (∀ i : Fin n, A[i.1 * n + i.1]? = some false) ∧
        (∀ i j : Fin n, A[i.1 * n + j.1]? = A[j.1 * n + i.1]?)) := by
    intro n A hlen
    dsimp only [isSimple]
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · have hi := h1 i.1 (List.mem_range.mpr i.2)
        have hlt : i.1 * n + i.1 < A.length := hlen ▸ hidx_lt i i
        rw [List.getElem?_eq_getElem hlt] at hi ⊢
        simpa using hi
      · rcases lt_trichotomy i.1 j.1 with hij | hij | hji
        · have hj := h2 j.1 (List.mem_range.mpr j.2)
          rw [List.all_eq_true] at hj
          have hji' := hj i.1 (List.mem_range.mpr hij)
          exact ((hget_some_eq (hlen ▸ hidx_lt j i) (hlen ▸ hidx_lt i j)).mp hji').symm
        · have : i = j := Fin.ext hij
          subst this; rfl
        · have hi := h2 i.1 (List.mem_range.mpr i.2)
          rw [List.all_eq_true] at hi
          have hij' := hi j.1 (List.mem_range.mpr hji)
          exact (hget_some_eq (hlen ▸ hidx_lt i j) (hlen ▸ hidx_lt j i)).mp hij'
    · rintro ⟨hloop, hsym⟩
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi' : i < n := List.mem_range.mp hi
        have hl := hloop ⟨i, hi'⟩
        simp [hl]
      · rw [List.all_eq_true]
        intro j hj
        have hi' : i < n := List.mem_range.mp hi
        have hji : j < i := List.mem_range.mp hj
        have hj' : j < n := Nat.lt_trans hji hi'
        have hs := hsym ⟨i, hi'⟩ ⟨j, hj'⟩
        exact (hget_some_eq (hlen ▸ hidx_lt ⟨i, hi'⟩ ⟨j, hj'⟩)
          (hlen ▸ hidx_lt ⟨j, hj'⟩ ⟨i, hi'⟩)).mpr hs
  have hsetDiag_get : ∀ (n : ℕ) (A : List Bool), A.length = n * n →
      ∀ (u i j : Fin n),
        (A.set (u.1 * n + u.1) true)[i.1 * n + j.1]? =
          if i = u ∧ j = u then some true else A[i.1 * n + j.1]? := by
    intro n A hlen u i j
    by_cases hiu : i = u ∧ j = u
    · rcases hiu with ⟨h1, h2⟩
      rw [h1, h2, if_pos ⟨rfl, rfl⟩, List.getElem?_set_self (hlen ▸ hidx_lt u u)]
    · rw [if_neg hiu]
      have hne : u.1 * n + u.1 ≠ i.1 * n + j.1 := by
        intro heq
        obtain ⟨h1, h2⟩ := hidx_inj u u i j heq
        exact hiu ⟨h1.symm, h2.symm⟩
      exact List.getElem?_set_ne hne
  have hGNI_query : ∀ (n : ℕ) (A : List Bool), 2 ≤ n → A.length = n * n →
      ∀ (u v : Fin n),
        ((!D (encUnary n ++ A.set (u.1 * n + u.1) true ++ A.set (v.1 * n + v.1) true)) = true) ↔
        ∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n,
          (A.set (u.1 * n + u.1) true)[i.1 * n + j.1]? =
          (A.set (v.1 * n + v.1) true)[(e i).1 * n + (e j).1]? := by
    intro n A hn2 hlen u v
    set Au := A.set (u.1 * n + u.1) true
    set Av := A.set (v.1 * n + v.1) true
    have hAu_len : Au.length = n * n := by simp [Au, hlen]
    have hAv_len : Av.length = n * n := by simp [Av, hlen]
    have hcat_len : (Au ++ Av).length = 2 * n * n := by
      rw [List.length_append, hAu_len, hAv_len]; ring
    have hD_val : D (encUnary n ++ Au ++ Av) =
        decide (2 ≤ n ∧ (Au ++ Av).length = 2 * n * n ∧
          ¬ ∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n,
            (Au ++ Av)[i.1 * n + j.1]? = (Au ++ Av)[n * n + (e i).1 * n + (e j).1]?) := by
      dsimp only [D]
      rw [List.append_assoc, hunary_enc]
    rw [hD_val]
    have hget_equiv : ∀ e : Equiv.Perm (Fin n),
        (∀ i j : Fin n, (Au ++ Av)[i.1 * n + j.1]? = (Au ++ Av)[n * n + (e i).1 * n + (e j).1]?) ↔
        (∀ i j : Fin n, Au[i.1 * n + j.1]? = Av[(e i).1 * n + (e j).1]?) := by
      intro e
      refine forall₂_congr fun i j => ?_
      have hL : (Au ++ Av)[i.1 * n + j.1]? = Au[i.1 * n + j.1]? :=
        List.getElem?_append_left (hAu_len ▸ hidx_lt i j)
      have hR : (Au ++ Av)[n * n + (e i).1 * n + (e j).1]? = Av[(e i).1 * n + (e j).1]? := by
        rw [List.getElem?_append_right (by omega)]
        congr 1; omega
      rw [hL, hR]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, hn2, hcat_len, true_and, hget_equiv,
      not_not]
  have hindiv_iff : ∀ (n : ℕ) (A : List Bool), A.length = n * n →
      (∀ i : Fin n, A[i.1 * n + i.1]? = some false) →
      ∀ (u v : Fin n),
        (∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n,
          (A.set (u.1 * n + u.1) true)[i.1 * n + j.1]? =
          (A.set (v.1 * n + v.1) true)[(e i).1 * n + (e j).1]?) ↔
        (∃ σ : Equiv.Perm (Fin n), σ u = v ∧
          ∀ i j : Fin n, A[i.1 * n + j.1]? = A[(σ i).1 * n + (σ j).1]?) := by
    intro n A hlen hloop u v
    constructor
    · rintro ⟨e, he⟩
      have heu : e u = v := by
        have h1 := he u u
        rw [hsetDiag_get n A hlen u u u, hsetDiag_get n A hlen v (e u) (e u),
          if_pos ⟨rfl, rfl⟩] at h1
        by_contra hne
        rw [if_neg (fun h => hne h.1), hloop (e u)] at h1
        cases h1
      refine ⟨e, heu, fun i j => ?_⟩
      by_cases hij : i = u ∧ j = u
      · rcases hij with ⟨h1, h2⟩
        rw [h1, h2, heu, hloop u, hloop v]
      · have hij' : ¬ (e i = v ∧ e j = v) := by
          rintro ⟨h1, h2⟩
          exact hij ⟨e.injective (h1.trans heu.symm), e.injective (h2.trans heu.symm)⟩
        have h1 := he i j
        rw [hsetDiag_get n A hlen u i j, hsetDiag_get n A hlen v (e i) (e j),
          if_neg hij, if_neg hij'] at h1
        exact h1
    · rintro ⟨σ, hσu, hσ⟩
      refine ⟨σ, fun i j => ?_⟩
      rw [hsetDiag_get n A hlen u i j, hsetDiag_get n A hlen v (σ i) (σ j)]
      by_cases hij : i = u ∧ j = u
      · rcases hij with ⟨rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨hσu, hσu⟩]
      · have hij' : ¬ (σ i = v ∧ σ j = v) := by
          rintro ⟨h1, h2⟩
          exact hij ⟨σ.injective (h1.trans hσu.symm), σ.injective (h2.trans hσu.symm)⟩
        rw [if_neg hij, if_neg hij']
        exact hσ i j
  refine hGA L (fun x => ?_) hL_poly
  change L x = true ↔
      match unary x with
      | none => False
      | some (n, A) =>
        2 ≤ n ∧ A.length = n * n ∧
        (∀ i : Fin n, A[i.1 * n + i.1]? = some false) ∧
        (∀ i j : Fin n, A[i.1 * n + j.1]? = A[j.1 * n + i.1]?) ∧
        ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧
          ∀ i j : Fin n, A[i.1 * n + j.1]? = A[(σ i).1 * n + (σ j).1]?
  dsimp only [L]
  cases hu : unary x with
  | none => simp
  | some p =>
    rcases p with ⟨n, A⟩
    dsimp only
    by_cases hvalid : (decide (2 ≤ n ∧ A.length = n * n) && isSimple n A) = true
    · rw [if_pos hvalid]
      rw [Bool.and_eq_true, decide_eq_true_eq] at hvalid
      rcases hvalid with ⟨⟨hn2, hlen⟩, hsimp⟩
      obtain ⟨hloop, hsym⟩ := (hsimple_iff n A hlen).mp hsimp
      simp only [hn2, hlen, hloop, hsym, implies_true, true_and]
      rw [List.any_eq_true]
      constructor
      · rintro ⟨u, hu_mem, hv_any⟩
        have hu_lt : u < n := List.mem_range.mp hu_mem
        rw [List.any_eq_true] at hv_any
        rcases hv_any with ⟨v, hv_mem, hq⟩
        have hv_lt_u : v < u := List.mem_range.mp hv_mem
        have hv_lt : v < n := Nat.lt_trans hv_lt_u hu_lt
        have hiso := (hGNI_query n A hn2 hlen ⟨u, hu_lt⟩ ⟨v, hv_lt⟩).mp hq
        obtain ⟨σ, hσu, hσ⟩ := (hindiv_iff n A hlen hloop ⟨u, hu_lt⟩ ⟨v, hv_lt⟩).mp hiso
        refine ⟨σ, ?_, hσ⟩
        intro h1
        rw [h1] at hσu
        have : u = v := congrArg Fin.val hσu
        omega
      · rintro ⟨σ, hne1, hσ⟩
        have hex : ∃ a : Fin n, σ a ≠ a := by
          by_contra hall
          push Not at hall
          exact hne1 (Equiv.ext hall)
        rcases hex with ⟨a, ha⟩
        have hval_ne : (σ a).1 ≠ a.1 := fun h => ha (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · refine ⟨a.1, List.mem_range.mpr a.2, ?_⟩
          rw [List.any_eq_true]
          refine ⟨(σ a).1, List.mem_range.mpr hlt, ?_⟩
          refine (hGNI_query n A hn2 hlen a (σ a)).mpr ?_
          exact (hindiv_iff n A hlen hloop a (σ a)).mpr ⟨σ, rfl, hσ⟩
        · refine ⟨(σ a).1, List.mem_range.mpr (σ a).2, ?_⟩
          rw [List.any_eq_true]
          refine ⟨a.1, List.mem_range.mpr hgt, ?_⟩
          refine (hGNI_query n A hn2 hlen (σ a) a).mpr ?_
          refine (hindiv_iff n A hlen hloop (σ a) a).mpr ⟨σ.symm, σ.symm_apply_apply a, ?_⟩
          intro i j
          have h1 := hσ (σ.symm i) (σ.symm j)
          simp only [Equiv.apply_symm_apply] at h1
          exact h1.symm
    · rw [if_neg hvalid]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨hn2, hlen, hloop, hsym, _⟩
      apply hvalid
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hn2, hlen⟩, (hsimple_iff n A hlen).mpr ⟨hloop, hsym⟩⟩

end OMA.R_ComplexityTheory_P_ne_NP_R15_H4_R1_H2_R1
