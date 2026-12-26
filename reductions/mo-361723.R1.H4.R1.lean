import OMAReductions.R_mo_361723_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction R1 for mo-361723.R1.H4 (Whitehead simple-contractibility of contractible finite clique complexes).

This reduction proves two core components directly in Lean:
1. Algebraic Whitehead group vanishing Wh(1) = 0: every matrix A in GL_r(Z) reduces to the identity
   matrix via finite sequences of elementary +-1 column transvections and column sign flips.
2. Combinatorial collapse of the standard identity attaching model K(n+2, S0, f0) to a single 0-simplex
   via an explicit two-stage expansion-collapse sequence through the cone over the ordered mapping cylinders.

The remaining three hypotheses split the topological/simplicial heart of Cohen's proof:
- H1: Cell trading to a 2-stage (n, n+1)-simplicial attaching complex with invertible degree matrix A in GL_r(Z).
- H2: Simplicial handle slides and orientation flips realizing elementary column operations on A.
- H3: Homotopy invariance for the identity degree matrix (n >= 2), connecting any A = I_r model to the standard model.
-/

open CategoryTheory AlgebraicTopology OMA.S_mo_361723 Finset Sum Matrix Function

namespace OMA.R_mo_361723_R1_H4_R1

open Classical

/-! ### Part 1: GL_r(Z) elementary column reduction (Wh(1) = 0) -/

private def IsElemColOp {r : ℕ} (E : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  (∃ j k : Fin r, j ≠ k ∧ ∃ s : Bool, E = transvection j k (if s then 1 else -1)) ∨
  ∃ j : Fin r, E = diagonal (update 1 j (-1))

private def ColStep {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ E, IsElemColOp E ∧ B = A * E

private abbrev ColEquiv {r : ℕ} : Matrix (Fin r) (Fin r) ℤ → Matrix (Fin r) (Fin r) ℤ → Prop :=
  Relation.ReflTransGen ColStep

private lemma colStep_transvection_pm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {j k : Fin r} (hjk : j ≠ k) (s : Bool) :
    ColStep A (A * transvection j k (if s then 1 else -1)) :=
  ⟨_, Or.inl ⟨j, k, hjk, s, rfl⟩, rfl⟩

private lemma colStep_negCol {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) :
    ColStep A (A * diagonal (update 1 j (-1))) :=
  ⟨_, Or.inr ⟨j, rfl⟩, rfl⟩

private lemma isUnit_det_of_isElemColOp {r : ℕ} {E : Matrix (Fin r) (Fin r) ℤ}
    (hE : IsElemColOp E) : IsUnit E.det := by
  rcases hE with ⟨j, k, hjk, s, rfl⟩ | ⟨j, rfl⟩
  · rw [det_transvection_of_ne _ _ hjk]
    exact isUnit_one
  · rw [det_diagonal]
    have hprod : ∏ i : Fin r, update (1 : Fin r → ℤ) j (-1) i = -1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [update_self]
      have hrest : ∏ i ∈ Finset.univ.erase j, update (1 : Fin r → ℤ) j (-1) i = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        rw [update_of_ne (Finset.ne_of_mem_erase hi)]
        rfl
      rw [hrest, mul_one]
    rw [hprod]
    exact isUnit_one.neg

private lemma isUnit_det_of_colStep {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℤ}
    (h : ColStep A B) (hA : IsUnit A.det) : IsUnit B.det := by
  rcases h with ⟨E, hE, rfl⟩
  rw [det_mul]
  exact hA.mul (isUnit_det_of_isElemColOp hE)

private lemma isUnit_det_of_colEquiv {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℤ}
    (h : ColEquiv A B) (hA : IsUnit A.det) : IsUnit B.det := by
  induction h with
  | refl => exact hA
  | tail _ hstep ih => exact isUnit_det_of_colStep hstep ih

private lemma transvection_add_mul {r : ℕ} {j k : Fin r} (hjk : j ≠ k) (a b : ℤ) :
    transvection j k a * transvection j k b = transvection j k (a + b) := by
  have hmul : Matrix.single j k a * Matrix.single j k b = 0 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxk : k = x
    · subst hxk; simp [hjk]
    · simp [hxk]
  simp only [transvection, add_mul, mul_add, one_mul, mul_one, hmul, add_zero, add_assoc]
  ext p q
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> ring

private lemma colEquiv_transvection {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {j k : Fin r} (hjk : j ≠ k) (c : ℤ) :
    ColEquiv A (A * transvection j k c) := by
  have hnat : ∀ n : ℕ, ColEquiv A (A * transvection j k (n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, transvection_zero, mul_one]
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      have hstep : ColStep (A * transvection j k (n : ℤ))
          (A * transvection j k (n : ℤ) * transvection j k 1) :=
        colStep_transvection_pm _ hjk true
      rw [Matrix.mul_assoc, transvection_add_mul hjk] at hstep
      exact ih.tail (by simpa [Nat.cast_succ] using hstep)
  have hneg : ∀ n : ℕ, ColEquiv A (A * transvection j k (-(n : ℤ))) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, transvection_zero, mul_one]
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      have hstep : ColStep (A * transvection j k (-(n : ℤ)))
          (A * transvection j k (-(n : ℤ)) * transvection j k (-1)) :=
        colStep_transvection_pm _ hjk false
      rw [Matrix.mul_assoc, transvection_add_mul hjk] at hstep
      have heq : -(n : ℤ) + -1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq] at hstep
      exact ih.tail hstep
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · exact hnat n
  · exact hneg n

private lemma mul_transvection_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {j k : Fin r} (_hjk : j ≠ k) (c : ℤ) (a b : Fin r) :
    (A * transvection j k c) a b = if b = k then A a k + c * A a j else A a b := by
  rw [transvection, Matrix.mul_add, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
  by_cases hbk : b = k
  · subst hbk
    rw [if_pos rfl, Finset.sum_eq_single j]
    · simp; ring
    · intro x _ hxj; simp [hxj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [if_neg hbk, Finset.sum_eq_zero]
    · ring
    · intro x _; simp [Ne.symm hbk]

private lemma mul_negCol_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (j a b : Fin r) :
    (A * diagonal (update (1 : Fin r → ℤ) j (-1))) a b = if b = j then -A a j else A a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp only [diagonal_apply_eq, Function.update_apply]
    split_ifs with hbj
    · subst hbj; ring
    · simp [Pi.one_apply]
  · intro x _ hxb
    rw [diagonal_apply_ne _ hxb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma colEquiv_swap {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {j k : Fin r} (hjk : j ≠ k) :
    ColEquiv A (A.submatrix id (Equiv.swap j k)) := by
  let A1 := A * transvection j k 1
  let A2 := A1 * transvection k j (-1)
  let A3 := A2 * transvection j k 1
  let A4 := A3 * diagonal (update 1 j (-1))
  have h1 : ColStep A A1 := colStep_transvection_pm A hjk true
  have h2 : ColStep A1 A2 := colStep_transvection_pm A1 hjk.symm false
  have h3 : ColStep A2 A3 := colStep_transvection_pm A2 hjk true
  have h4 : ColStep A3 A4 := colStep_negCol A3 j
  have heq : A4 = A.submatrix id (Equiv.swap j k) := by
    ext a b
    dsimp only [A4, A3, A2, A1, submatrix_apply, id_eq]
    rw [mul_negCol_apply]
    by_cases hbj : b = j
    · subst hbj
      rw [if_pos rfl, Equiv.swap_apply_left]
      rw [mul_transvection_apply _ hjk, if_neg hjk]
      rw [mul_transvection_apply _ hjk.symm, if_pos rfl]
      rw [mul_transvection_apply _ hjk, if_neg hjk]
      rw [mul_transvection_apply _ hjk, if_pos rfl]
      ring
    · by_cases hbk : b = k
      · subst hbk
        rw [if_neg hjk.symm, Equiv.swap_apply_right]
        rw [mul_transvection_apply _ hjk, if_pos rfl]
        rw [mul_transvection_apply _ hjk.symm, if_neg hjk.symm]
        rw [mul_transvection_apply _ hjk.symm, if_pos rfl]
        rw [mul_transvection_apply _ hjk, if_pos rfl]
        rw [mul_transvection_apply _ hjk, if_neg hjk]
        ring
      · rw [if_neg hbj, Equiv.swap_apply_of_ne_of_ne hbj hbk]
        rw [mul_transvection_apply _ hjk, if_neg hbk]
        rw [mul_transvection_apply _ hjk.symm, if_neg hbj]
        rw [mul_transvection_apply _ hjk, if_neg hbk]
  rw [← heq]
  exact (((Relation.ReflTransGen.single h1).tail h2).tail h3).tail h4

private lemma reduce_row0_aux {r : ℕ} :
    ∀ n : ℕ, ∀ A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
      ∑ j : Fin (r + 1), (A 0 j).natAbs = n →
      ∃ B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
        ColEquiv A B ∧ ∀ j k : Fin (r + 1), B 0 j ≠ 0 → B 0 k ≠ 0 → j = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hsum
    by_cases huniq : ∀ j k : Fin (r + 1), A 0 j ≠ 0 → A 0 k ≠ 0 → j = k
    · exact ⟨A, Relation.ReflTransGen.refl, huniq⟩
    · push Not at huniq
      obtain ⟨j, k, hj, hk, hjk⟩ := huniq
      have hex : ∃ p q : Fin (r + 1), p ≠ q ∧ A 0 p ≠ 0 ∧ A 0 q ≠ 0 ∧
          (A 0 p).natAbs ≤ (A 0 q).natAbs := by
        by_cases hle : (A 0 j).natAbs ≤ (A 0 k).natAbs
        · exact ⟨j, k, hjk, hj, hk, hle⟩
        · exact ⟨k, j, hjk.symm, hk, hj, Nat.le_of_not_le hle⟩
      obtain ⟨p, q, hpq, hp, hq, hle⟩ := hex
      have hsign : ∃ s : Bool, (A 0 q + (if s then 1 else -1) * A 0 p).natAbs < (A 0 q).natAbs := by
        by_cases hsame : (0 < A 0 q ∧ 0 < A 0 p) ∨ (A 0 q < 0 ∧ A 0 p < 0)
        · refine ⟨false, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
          omega
        · refine ⟨true, ?_⟩
          simp only [↓reduceIte, one_mul]
          omega
      obtain ⟨s, hlt⟩ := hsign
      let A' := A * transvection p q (if s then 1 else -1)
      have hstep : ColStep A A' := colStep_transvection_pm A hpq s
      have hsum' : ∑ i : Fin (r + 1), (A' 0 i).natAbs < n := by
        rw [← hsum]
        apply Finset.sum_lt_sum
        · intro i _
          dsimp only [A']
          rw [mul_transvection_apply _ hpq]
          by_cases hiq : i = q
          · subst hiq; rw [if_pos rfl]; exact Nat.le_of_lt hlt
          · rw [if_neg hiq]
        · refine ⟨q, Finset.mem_univ q, ?_⟩
          dsimp only [A']
          rw [mul_transvection_apply _ hpq, if_pos rfl]
          exact hlt
      obtain ⟨B, hAB, hB⟩ := ih _ hsum' A' rfl
      exact ⟨B, Relation.ReflTransGen.head hstep hAB, hB⟩

private lemma colEquiv_lift_succ {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℤ}
    (h : ColEquiv A B) :
    ∀ M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
      M 0 0 = 1 → (∀ j : Fin r, M 0 j.succ = 0) →
      M.submatrix Fin.succ Fin.succ = A →
      ∃ N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
        ColEquiv M N ∧ N 0 0 = 1 ∧ (∀ j : Fin r, N 0 j.succ = 0) ∧
        N.submatrix Fin.succ Fin.succ = B := by
  induction h with
  | refl =>
    intro M h00 h0s hsub
    exact ⟨M, Relation.ReflTransGen.refl, h00, h0s, hsub⟩
  | @tail B C _ hstep ih =>
    intro M h00 h0s hsub
    obtain ⟨N, hMN, hN00, hN0s, hNsub⟩ := ih M h00 h0s hsub
    rcases hstep with ⟨E, hE, rfl⟩
    rcases hE with ⟨j, k, hjk, s, rfl⟩ | ⟨j, rfl⟩
    · let N' := N * transvection j.succ k.succ (if s then 1 else -1)
      have hjs : j.succ ≠ k.succ := Fin.succ_injective _ |>.ne hjk
      refine ⟨N', hMN.tail (colStep_transvection_pm N hjs s), ?_, ?_, ?_⟩
      · dsimp only [N']
        rw [mul_transvection_apply _ hjs, if_neg (Fin.succ_ne_zero k).symm]
        exact hN00
      · intro i
        dsimp only [N']
        rw [mul_transvection_apply _ hjs]
        by_cases hik : i.succ = k.succ
        · rw [if_pos hik, hN0s k, hN0s j]; ring
        · rw [if_neg hik]; exact hN0s i
      · ext a b
        dsimp only [N', submatrix_apply]
        rw [mul_transvection_apply _ hjs, ← hNsub, mul_transvection_apply _ hjk]
        by_cases hbk : b = k
        · subst hbk; simp [submatrix_apply]
        · have hbs : b.succ ≠ k.succ := Fin.succ_injective _ |>.ne hbk
          simp [hbk, hbs, submatrix_apply]
    · let N' := N * diagonal (update 1 j.succ (-1))
      refine ⟨N', hMN.tail (colStep_negCol N j.succ), ?_, ?_, ?_⟩
      · dsimp only [N']
        rw [mul_negCol_apply, if_neg (Fin.succ_ne_zero j).symm]
        exact hN00
      · intro i
        dsimp only [N']
        rw [mul_negCol_apply]
        split_ifs with hij
        · rw [hN0s j]; ring
        · exact hN0s i
      · ext a b
        dsimp only [N', submatrix_apply]
        rw [mul_negCol_apply, ← hNsub, mul_negCol_apply]
        by_cases hbj : b = j
        · subst hbj; simp [submatrix_apply]
        · have hbs : b.succ ≠ j.succ := Fin.succ_injective _ |>.ne hbj
          simp [hbj, hbs, submatrix_apply]

private lemma colEquiv_clear_col0_aux {r : ℕ} :
    ∀ m : ℕ, ∀ k : ℕ, k ≤ r → r - k = m →
      ∀ M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
        M 0 0 = 1 → (∀ j : Fin r, M 0 j.succ = 0) →
        M.submatrix Fin.succ Fin.succ = 1 →
        (∀ i : Fin r, i.1 < k → M i.succ 0 = 0) →
        ColEquiv M 1 := by
  intro m
  induction m with
  | zero =>
    intro k hkr hsub0 M h00 h0s hsub hzero
    have hdone : k = r := by omega
    subst hdone
    have hMeq : M = 1 := by
      ext a b
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp [h00]
        | succ b' => simp [h0s b', one_apply, (Fin.succ_ne_zero b').symm]
      | succ a' =>
        cases b using Fin.cases with
        | zero => simp [hzero a' a'.2, one_apply, Fin.succ_ne_zero a']
        | succ b' =>
          have := congrFun (congrFun hsub a') b'
          simpa [submatrix_apply, one_apply] using this
    rw [hMeq]
  | succ m ih =>
    intro k hkr hsubm M h00 h0s hsub hzero
    have hklt : k < r := by omega
    let idx : Fin r := ⟨k, hklt⟩
    let M' := M * transvection idx.succ 0 (-M idx.succ 0)
    have hstep : ColEquiv M M' := colEquiv_transvection M (Fin.succ_ne_zero idx) (-M idx.succ 0)
    have hM'00 : M' 0 0 = 1 := by
      dsimp only [M']
      rw [mul_transvection_apply _ (Fin.succ_ne_zero idx), if_pos rfl, h00, h0s idx]
      ring
    have hM'0s : ∀ j : Fin r, M' 0 j.succ = 0 := by
      intro j
      dsimp only [M']
      rw [mul_transvection_apply _ (Fin.succ_ne_zero idx), if_neg (Fin.succ_ne_zero j)]
      exact h0s j
    have hM'sub : M'.submatrix Fin.succ Fin.succ = 1 := by
      ext a b
      dsimp only [M', submatrix_apply]
      rw [mul_transvection_apply _ (Fin.succ_ne_zero idx), if_neg (Fin.succ_ne_zero b)]
      exact congrFun (congrFun hsub a) b
    have hM'zero : ∀ i : Fin r, i.1 < k + 1 → M' i.succ 0 = 0 := by
      intro i hi
      dsimp only [M']
      rw [mul_transvection_apply _ (Fin.succ_ne_zero idx), if_pos rfl]
      have hsub_val : M i.succ idx.succ = if i = idx then 1 else 0 := by
        have := congrFun (congrFun hsub i) idx
        simpa [submatrix_apply, one_apply] using this
      rw [hsub_val]
      by_cases hie : i = idx
      · subst hie; simp
      · rw [if_neg hie, mul_zero, add_zero]
        have hilt : i.1 < k := by
          have hne : i.1 ≠ k := fun h => hie (Fin.ext h)
          omega
        exact hzero i hilt
    exact hstep.trans (ih (k + 1) (by omega) (by omega) M' hM'00 hM'0s hM'sub hM'zero)

private theorem colEquiv_one_of_isUnit_det :
    ∀ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ), IsUnit A.det → ColEquiv A 1 := by
  intro r
  induction r with
  | zero =>
    intro A _
    have : A = 1 := Subsingleton.elim A 1
    rw [this]
  | succ r ih =>
    intro A hA
    obtain ⟨B, hAB, hBuniq⟩ := reduce_row0_aux (∑ j : Fin (r + 1), (A 0 j).natAbs) A rfl
    have hBdet : IsUnit B.det := isUnit_det_of_colEquiv hAB hA
    have hex0 : ∃ j₀ : Fin (r + 1), B 0 j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : B.det = 0 := by
        rw [det_succ_row_zero]
        apply Finset.sum_eq_zero
        intro j _
        rw [hall j]
        ring
      rw [hzero] at hBdet
      exact not_isUnit_zero hBdet
    obtain ⟨j₀, hj₀⟩ := hex0
    have hBC : ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
        ColEquiv B C ∧ C 0 0 ≠ 0 ∧ ∀ j : Fin r, C 0 j.succ = 0 := by
      by_cases h0 : j₀ = 0
      · subst h0
        refine ⟨B, Relation.ReflTransGen.refl, hj₀, ?_⟩
        intro j
        by_contra hne
        exact Fin.succ_ne_zero j (hBuniq j.succ 0 hne hj₀)
      · refine ⟨B.submatrix id (Equiv.swap 0 j₀), colEquiv_swap B (Ne.symm h0), ?_, ?_⟩
        · simpa [submatrix_apply, Equiv.swap_apply_left] using hj₀
        · intro j
          simp only [submatrix_apply, id_eq]
          by_cases hje : j.succ = j₀
          · rw [hje, Equiv.swap_apply_right]
            by_contra hne
            exact h0 (hBuniq j₀ 0 hj₀ hne)
          · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hje]
            by_contra hne
            exact hje (hBuniq j.succ j₀ hne hj₀)
    obtain ⟨C, hBC, hC00, hC0s⟩ := hBC
    have hCdet : IsUnit C.det := isUnit_det_of_colEquiv hBC hBdet
    have hdet_eq : C.det = C 0 0 * (C.submatrix Fin.succ Fin.succ).det := by
      rw [det_succ_row_zero, Finset.sum_eq_single (0 : Fin (r + 1))]
      · simp [Fin.succAbove_zero]
      · intro j _ hj
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
        rw [hC0s j']
        ring
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdet_eq] at hCdet
    have hunit00 : IsUnit (C 0 0) := isUnit_of_mul_isUnit_left hCdet
    have hunitSub : IsUnit (C.submatrix Fin.succ Fin.succ).det := isUnit_of_mul_isUnit_right hCdet
    have hC00_pm : C 0 0 = 1 ∨ C 0 0 = -1 := Int.isUnit_iff.mp hunit00
    have hCD : ∃ D : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
        ColEquiv C D ∧ D 0 0 = 1 ∧ (∀ j : Fin r, D 0 j.succ = 0) ∧
        IsUnit (D.submatrix Fin.succ Fin.succ).det := by
      rcases hC00_pm with h1 | hm1
      · exact ⟨C, Relation.ReflTransGen.refl, h1, hC0s, hunitSub⟩
      · let D := C * diagonal (update 1 0 (-1))
        refine ⟨D, Relation.ReflTransGen.single (colStep_negCol C 0), ?_, ?_, ?_⟩
        · dsimp only [D]; rw [mul_negCol_apply, if_pos rfl, hm1]; ring
        · intro j; dsimp only [D]; rw [mul_negCol_apply, if_neg (Fin.succ_ne_zero j)]; exact hC0s j
        · have hsub_eq : D.submatrix Fin.succ Fin.succ = C.submatrix Fin.succ Fin.succ := by
            ext a b
            dsimp only [D, submatrix_apply]
            rw [mul_negCol_apply, if_neg (Fin.succ_ne_zero b)]
          rw [hsub_eq]
          exact hunitSub
    obtain ⟨D, hCD, hD00, hD0s, hDsub⟩ := hCD
    have hSubRed : ColEquiv (D.submatrix Fin.succ Fin.succ) 1 := ih _ hDsub
    obtain ⟨M, hDM, hM00, hM0s, hMsub⟩ := colEquiv_lift_succ hSubRed D hD00 hD0s rfl
    have hM1 : ColEquiv M 1 := colEquiv_clear_col0_aux r 0 (Nat.zero_le r) (Nat.sub_zero r) M hM00 hM0s hMsub
      (fun i hi => absurd hi (Nat.not_lt_zero _))
    exact (((hAB.trans hBC).trans hCD).trans hDM).trans hM1

/-! ### Part 2: Batch-collapse lemma and collapse of standard model K(n+2, S0, f0) -/

private def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private lemma isSimpComplex_collapse {Z : Type} [DecidableEq Z] {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hτ : τ ∈ C) (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    IsSimpComplex ((C.erase σ).erase τ) := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hC s hs''.2).1, fun t hts ht => ?_⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hC s hs''.2).2 t hts ht⟩⟩
  · intro htτ
    subst htτ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs'.1 rfl
    · exact hs''.1 (hfree s hs''.2 hss)
  · intro htσ
    subst htσ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs''.1 rfl
    · exact hss.ne' (hfree s hs''.2 (hτσ.trans hss))

private lemma batch_collapse {Z : Type} [DecidableEq Z]
    (P : Finset (Finset Z) → Prop)
    (hcol : ∀ {C : Finset (Finset Z)} (σ τ : Finset Z), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    ∀ k : ℕ, ∀ (C S : Finset (Finset Z)) (x : Z),
      S.card = k → IsSimpComplex C → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      (P C ↔ P (C \ (S ∪ S.image (insert x)))) := by
  intro k
  induction k with
  | zero =>
    intro C S x hk _ _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    simp
  | succ k ih =>
    intro C S x hk hC hSC hpair hclosed
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨τ, hτS, hτmax⟩ := Finset.exists_max_image S Finset.card hSne
    let σ := insert x τ
    have hxτ : x ∉ τ := (hpair τ hτS).1
    have hσC : σ ∈ C := (hpair τ hτS).2.1
    have hτC : τ ∈ C := hSC hτS
    have hτσ : τ ⊂ σ := Finset.ssubset_insert hxτ
    have hcard : σ.card = τ.card + 1 := Finset.card_insert_of_notMem hxτ
    have hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ := by
      intro ρ hρC hτρ
      rcases hclosed τ hτS ρ hρC hτρ with hρS | hρT
      · exfalso
        have hle := hτmax ρ hρS
        have hlt := Finset.card_lt_card hτρ
        omega
      · obtain ⟨τ', hτ'S, rfl⟩ := Finset.mem_image.mp hρT
        have hτsub : τ ⊆ τ' := by
          intro a ha
          have ha' := hτρ.1 ha
          rcases Finset.mem_insert.mp ha' with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
        have hle := hτmax τ' hτ'S
        have heq : τ = τ' := Finset.eq_of_subset_of_card_le hτsub hle
        rw [← heq]
    have hstep : P C ↔ P ((C.erase σ).erase τ) := hcol σ τ hC hσC hτC hτσ hcard hfree
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτC hτσ hfree
    have hS'card : S'.card = k := by
      rw [Finset.card_erase_of_mem hτS, hk]; simp
    have hS'C' : S' ⊆ C' := by
      intro s hs
      have hs' := Finset.mem_erase.mp hs
      refine Finset.mem_erase.mpr ⟨hs'.1, Finset.mem_erase.mpr ⟨?_, hSC hs'.2⟩⟩
      intro hsσ
      subst hsσ
      exact (hpair τ hτS).2.2 hs'.2
    have hpair' : ∀ t ∈ S', x ∉ t ∧ insert x t ∈ C' ∧ insert x t ∉ S' := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have hp := hpair t ht'.2
      refine ⟨hp.1, ?_, fun h => hp.2.2 (Finset.mem_of_mem_erase h)⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hp.2.1⟩⟩
      · intro h; exact hxτ (h ▸ Finset.mem_insert_self x t)
      · intro h
        dsimp only [σ] at h
        apply ht'.1
        ext a
        constructor
        · intro ha
          have : a ∈ insert x τ := h ▸ Finset.mem_insert_of_mem ha
          rcases Finset.mem_insert.mp this with rfl | haτ
          · exact absurd ha hp.1
          · exact haτ
        · intro ha
          have : a ∈ insert x t := h.symm ▸ Finset.mem_insert_of_mem ha
          rcases Finset.mem_insert.mp this with rfl | hat
          · exact absurd ha hxτ
          · exact hat
    have hclosed' : ∀ t ∈ S', ∀ ρ ∈ C', t ⊂ ρ → ρ ∈ S' ∨ ρ ∈ S'.image (insert x) := by
      intro t ht ρ hρ htρ
      have ht' := Finset.mem_erase.mp ht
      have hρ' := Finset.mem_erase.mp hρ
      have hρ'' := Finset.mem_erase.mp hρ'.2
      rcases hclosed t ht'.2 ρ hρ''.2 htρ with hρS | hρT
      · left; exact Finset.mem_erase.mpr ⟨hρ'.1, hρS⟩
      · right
        obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hρT
        refine Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨?_, huS⟩, rfl⟩
        intro huτ
        subst huτ
        exact hρ''.1 rfl
    have hrec := ih C' S' x hS'card hC' hS'C' hpair' hclosed'
    have hset : C' \ (S' ∪ S'.image (insert x)) = C \ (S ∪ S.image (insert x)) := by
      ext s
      simp only [C', S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsτ, hsσ, hsC⟩, hnot⟩
        refine ⟨hsC, ?_⟩
        rintro (hsS | ⟨u, huS, rfl⟩)
        · exact hnot (Or.inl ⟨hsτ, hsS⟩)
        · by_cases huτ : u = τ
          · subst huτ; exact hsσ rfl
          · exact hnot (Or.inr ⟨u, ⟨huτ, huS⟩, rfl⟩)
      · rintro ⟨hsC, hnot⟩
        have hsτ : s ≠ τ := fun h => hnot (Or.inl (h ▸ hτS))
        have hsσ : s ≠ σ := fun h => hnot (Or.inr ⟨τ, hτS, h.symm⟩)
        refine ⟨⟨hsτ, hsσ, hsC⟩, ?_⟩
        rintro (⟨_, hsS⟩ | ⟨u, ⟨_, huS⟩, rfl⟩)
        · exact hnot (Or.inl hsS)
        · exact hnot (Or.inr ⟨u, huS, rfl⟩)
    rw [hset] at hrec
    exact hstep.trans hrec

private abbrev StdV (n r : ℕ) := Option (Fin r × Fin (n + 1))
private abbrev StdU (n r : ℕ) := StdV n r ⊕ Fin r × Option (Fin (n + 2))

private noncomputable def stdW (n r : ℕ) : Finset (Finset (StdV n r)) :=
  univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

private noncomputable def stdS0 (n r : ℕ) : Fin r → Finset (Finset (Fin (n + 2))) :=
  fun _ => univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1

private def stdf0 (n r : ℕ) : Fin r → Fin (n + 2) → StdV n r :=
  fun j => Fin.cases (motive := fun _ => StdV n r) none fun k => some (j, k)

private lemma stdf0_injective (n r : ℕ) (j : Fin r) : Function.Injective (stdf0 n r j) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rfl
    | succ b' => simp [stdf0] at hab
  | succ a' =>
    cases b using Fin.cases with
    | zero => simp [stdf0] at hab
    | succ b' =>
      simp only [stdf0, Fin.cases_succ, Option.some.injEq, Prod.mk.injEq] at hab
      exact congrArg Fin.succ hab.2

private noncomputable def stdK (n r : ℕ) : Finset (Finset (StdU n r)) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ (stdW n r).image (image inl) ∨ ∃ j, ∃ σ ∈ stdS0 n r j,
      let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ stdf0 n r j))

private noncomputable def stdKHatLayer (n r : ℕ) (jmax : ℕ) : Finset (Finset (StdU n r)) :=
  univ.filter fun s => s.Nonempty ∧
    (s = {inl none} ∨ ∃ j : Fin r, j.1 < jmax ∧ ∃ σ ∈ stdS0 n r j, ∃ k : Fin (n + 2),
      s ⊆ insert (inr (j, none))
        ((σ.filter (· ≤ k)).image (fun u => inr (j, some u)) ∪
         (σ.filter (k ≤ ·)).image (inl ∘ stdf0 n r j)))

private lemma isSimpComplex_stdKHatLayer (n r jmax : ℕ) :
    IsSimpComplex (stdKHatLayer n r jmax) := by
  intro s hs
  rw [stdKHatLayer, Finset.mem_filter] at hs
  refine ⟨hs.2.1, fun t hts ht => ?_⟩
  rw [stdKHatLayer, Finset.mem_filter]
  refine ⟨Finset.mem_univ t, ht, ?_⟩
  rcases hs.2.2 with rfl | ⟨j, hj, σ, hσ, k, hsub⟩
  · left
    exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
  · right
    exact ⟨j, hj, σ, hσ, k, hts.trans hsub⟩

private lemma mem_stdKHatLayer_of_mem_stdK (n r : ℕ) {s : Finset (StdU n r)}
    (hs : s ∈ stdK n r) : s ∈ stdKHatLayer n r r := by
  rw [stdK, Finset.mem_filter] at hs
  rw [stdKHatLayer, Finset.mem_filter]
  refine ⟨Finset.mem_univ s, hs.2.1, ?_⟩
  rcases hs.2.2 with hW | ⟨j, σ, hσ, hcone | ⟨k, hcyl⟩⟩
  · obtain ⟨t, htW, rfl⟩ := Finset.mem_image.mp hW
    rw [stdW, Finset.mem_filter] at htW
    by_cases hnone : t = {none}
    · left; subst hnone; simp
    · have hex : ∃ a, some a ∈ t := by
        by_contra hno
        push Not at hno
        apply hnone
        refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨htW.2.1, fun x hx => ?_⟩
        cases x with
        | none => rfl
        | some a => exact absurd hx (hno a)
      obtain ⟨⟨j, k0⟩, hjk0⟩ := hex
      right
      let σ : Finset (Fin (n + 2)) := univ.filter fun u => stdf0 n r j u ∈ t
      have hσ_img : σ.image (stdf0 n r j) = t := by
        ext v
        simp only [Finset.mem_image, σ, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hv
          cases v with
          | none => exact ⟨0, by simpa [stdf0] using hv, rfl⟩
          | some b =>
            have hbj : b.1 = j := htW.2.2.2 b (j, k0) hv hjk0
            cases b with
            | mk bi bk =>
              dsimp only at hbj
              subst hbj
              exact ⟨bk.succ, by simpa [stdf0] using hv, rfl⟩
      have hσ_mem : σ ∈ stdS0 n r j := by
        rw [stdS0, Finset.mem_filter]
        refine ⟨Finset.mem_univ σ, ?_, ?_⟩
        · exact ⟨k0.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [stdf0] using hjk0⟩⟩
        · rw [← Finset.card_image_of_injective σ (stdf0_injective n r j), hσ_img]
          exact htW.2.2.1
      refine ⟨j, j.2, σ, hσ_mem, 0, ?_⟩
      intro x hx
      rw [← hσ_img, Finset.image_image] at hx
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      simpa using hx
  · right
    refine ⟨j, j.2, σ, hσ, Fin.last (n + 1), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp (hcone hx) with rfl | hx'
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
      have hfilt : σ.filter (· ≤ Fin.last (n + 1)) = σ := by
        ext u; simp [Fin.le_last]
      rw [hfilt]; exact hx'
  · right
    exact ⟨j, j.2, σ, hσ, k, hcyl.trans (Finset.subset_insert _ _)⟩

private noncomputable def stdKMid (n r : ℕ) (j0 : ℕ) (v0 : ℕ) : Finset (Finset (StdU n r)) :=
  (stdKHatLayer n r r).filter fun s =>
    s ∈ stdK n r ∨
    ∃ j : Fin r, inr (j, none) ∈ s ∧
      (j0 < j.1 ∨ (j.1 = j0 ∧ ∀ u : Fin (n + 2), u.1 < v0 → inl (stdf0 n r j u) ∉ s))

private lemma stdKMid_init (n r : ℕ) : stdKMid n r 0 0 = stdKHatLayer n r r := by
  ext s
  simp only [stdKMid, Finset.mem_filter, and_iff_left_iff_imp]
  intro hs
  by_cases hsK : s ∈ stdK n r
  · exact Or.inl hsK
  · right
    rw [stdKHatLayer, Finset.mem_filter] at hs
    rcases hs.2.2 with rfl | ⟨j, _, σ, hσ, k, hsub⟩
    · exfalso
      apply hsK
      rw [stdK, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.singleton_nonempty _, Or.inl ?_⟩
      refine Finset.mem_image.mpr ⟨{none}, ?_, by simp⟩
      rw [stdW, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp, by simp⟩
    · have hapex : inr (j, none) ∈ s := by
        by_contra hno
        apply hsK
        rw [stdK, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hs.2.1, Or.inr ⟨j, σ, hσ, Or.inr ⟨k, ?_⟩⟩⟩
        intro x hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
        · exact absurd hx hno
        · exact hx'
      refine ⟨j, hapex, ?_⟩
      by_cases hj0 : j.1 = 0
      · exact Or.inr ⟨hj0, fun u hu => absurd hu (Nat.not_lt_zero _)⟩
      · exact Or.inl (Nat.pos_of_ne_zero hj0)

private lemma stdKMid_end (n r : ℕ) : stdKMid n r r 0 = stdK n r := by
  ext s
  simp only [stdKMid, Finset.mem_filter]
  constructor
  · rintro ⟨_, hsK | ⟨j, _, hj | ⟨hj, _⟩⟩⟩
    · exact hsK
    · omega
    · omega
  · intro hsK
    exact ⟨mem_stdKHatLayer_of_mem_stdK n r hsK, Or.inl hsK⟩

private lemma stdKMid_step_j (n r : ℕ) (j0 : ℕ) :
    stdKMid n r j0 (n + 2) = stdKMid n r (j0 + 1) 0 := by
  ext s
  simp only [stdKMid, Finset.mem_filter, and_congr_right_iff]
  intro hs
  constructor
  · rintro (hsK | ⟨j, hapex, hgt | ⟨heq, hno⟩⟩)
    · exact Or.inl hsK
    · right
      by_cases hj1 : j.1 = j0 + 1
      · exact ⟨j, hapex, Or.inr ⟨hj1, fun u hu => absurd hu (Nat.not_lt_zero _)⟩⟩
      · exact ⟨j, hapex, Or.inl (by omega)⟩
    · left
      rw [stdKHatLayer, Finset.mem_filter] at hs
      rcases hs.2.2 with rfl | ⟨j', _, σ, hσ, k, hsub⟩
      · simp at hapex
      · have hjj : j' = j := by
          rcases Finset.mem_insert.mp (hsub hapex) with h | h
          · injection h with h; injection h with h; exact h.symm
          · rcases Finset.mem_union.mp h with h1 | h2
            · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
            · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
        subst hjj
        rw [stdK, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hs.2.1, Or.inr ⟨j', σ, hσ, Or.inl ?_⟩⟩
        intro x hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hmem
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_union.mp hmem with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, (Finset.mem_filter.mp hu).1, rfl⟩)
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
            exact absurd hx (hno u u.2)
  · rintro (hsK | ⟨j, hapex, hgt | ⟨heq, _⟩⟩)
    · exact Or.inl hsK
    · exact Or.inr ⟨j, hapex, Or.inl (by omega)⟩
    · exact Or.inr ⟨j, hapex, Or.inl (by omega)⟩

private lemma isSimpComplex_stdKMid (n r j0 v0 : ℕ) :
    IsSimpComplex (stdKMid n r j0 v0) := by
  intro s hs
  rw [stdKMid, Finset.mem_filter] at hs
  have hhat := isSimpComplex_stdKHatLayer n r r s hs.1
  refine ⟨hhat.1, fun t hts ht => ?_⟩
  rw [stdKMid, Finset.mem_filter]
  refine ⟨hhat.2 t hts ht, ?_⟩
  rcases hs.2 with hsK | ⟨j, hapex, hcond⟩
  · left
    rw [stdK, Finset.mem_filter] at hsK ⊢
    refine ⟨Finset.mem_univ t, ht, ?_⟩
    rcases hsK.2.2 with hW | ⟨j, σ, hσ, h1 | ⟨k, h2⟩⟩
    · left
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hW
      rw [stdW, Finset.mem_filter] at hw
      let w' := w.filter fun v => inl v ∈ t
      have hw'img : w'.image inl = t := by
        ext x
        simp only [Finset.mem_image, w', Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
        · intro hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hx)
          exact ⟨v, ⟨hv, hx⟩, rfl⟩
      refine Finset.mem_image.mpr ⟨w', ?_, hw'img⟩
      rw [stdW, Finset.mem_filter]
      have hw'sub : w' ⊆ w := Finset.filter_subset _ _
      refine ⟨Finset.mem_univ _, ?_, (Finset.card_le_card hw'sub).trans hw.2.2.1,
        fun a b ha hb => hw.2.2.2 a b (hw'sub ha) (hw'sub hb)⟩
      obtain ⟨x, hx⟩ := ht
      rw [← hw'img] at hx
      obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx
      exact ⟨v, hv⟩
    · exact Or.inr ⟨j, σ, hσ, Or.inl (hts.trans h1)⟩
    · exact Or.inr ⟨j, σ, hσ, Or.inr ⟨k, hts.trans h2⟩⟩
  · by_cases ht_apex : inr (j, none) ∈ t
    · right
      refine ⟨j, ht_apex, ?_⟩
      rcases hcond with hgt | ⟨heq, hno⟩
      · exact Or.inl hgt
      · exact Or.inr ⟨heq, fun u hu hmem => hno u hu (hts hmem)⟩
    · left
      have hhat_s := hs.1
      rw [stdKHatLayer, Finset.mem_filter] at hhat_s
      rcases hhat_s.2.2 with rfl | ⟨j', _, σ, hσ, k, hsub⟩
      · simp at hapex
      · have hjj : j' = j := by
          rcases Finset.mem_insert.mp (hsub hapex) with h | h
          · injection h with h; injection h with h; exact h.symm
          · rcases Finset.mem_union.mp h with h1 | h2
            · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
            · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
        subst hjj
        rw [stdK, Finset.mem_filter]
        refine ⟨Finset.mem_univ t, ht, Or.inr ⟨j', σ, hσ, Or.inr ⟨k, ?_⟩⟩⟩
        intro x hx
        rcases Finset.mem_insert.mp (hsub (hts hx)) with rfl | hmem
        · exact absurd hx ht_apex
        · exact hmem

private lemma stdKMid_step_v (n r : ℕ)
    (P : Finset (Finset (StdU n r)) → Prop)
    (hcol : ∀ {C : Finset (Finset (StdU n r))} (σ τ), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ)))
    (j : Fin r) (v : Fin (n + 2)) :
    P (stdKMid n r j.1 v.1) ↔ P (stdKMid n r j.1 (v.1 + 1)) := by
  let C := stdKMid n r j.1 v.1
  let x : StdU n r := inr (j, some v)
  let S := C.filter fun s =>
    inr (j, none) ∈ s ∧ inl (stdf0 n r j v) ∈ s ∧ x ∉ s
  have hSC : S ⊆ C := Finset.filter_subset _ _
  have hmem_iff : ∀ s ∈ C, s ∈ stdKMid n r j.1 (v.1 + 1) ↔
      s ∉ S ∧ s ∉ S.image (insert x) := by
    intro s hsC
    have hsC' := hsC
    dsimp only [C] at hsC'
    rw [stdKMid, Finset.mem_filter] at hsC'
    constructor
    · intro hsNext
      have hsNext0 := hsNext
      rw [stdKMid, Finset.mem_filter] at hsNext
      have hnotS : s ∉ S := by
        intro hsS
        have hsS' := (Finset.mem_filter.mp hsS).2
        rcases hsNext.2 with hsK | ⟨j', hapex', hgt | ⟨heq, hno⟩⟩
        · rw [stdK, Finset.mem_filter] at hsK
          rcases hsK.2.2 with hW | ⟨j', σ, _, h1 | ⟨k, h2⟩⟩
          · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hW
            rw [← hw] at hsS'
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp hsS'.1
            simp at h
          · have hjj : j' = j := by
              rcases Finset.mem_insert.mp (h1 hsS'.1) with h | h
              · injection h with h; injection h with h; exact h.symm
              · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
            subst hjj
            rcases Finset.mem_insert.mp (h1 hsS'.2.1) with h | h
            · simp at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
          · rcases Finset.mem_union.mp (h2 hsS'.1) with h | h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        · have hhat := hsC'.1
          rw [stdKHatLayer, Finset.mem_filter] at hhat
          rcases hhat.2.2 with rfl | ⟨j2, _, σ, _, k, hsub⟩
          · simp at hapex'
          · have hj1 : j2 = j := by
              rcases Finset.mem_insert.mp (hsub hsS'.1) with h | h
              · injection h with h; injection h with h; exact h.symm
              · rcases Finset.mem_union.mp h with h1 | h2
                · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
                · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
            have hj2 : j2 = j' := by
              rcases Finset.mem_insert.mp (hsub hapex') with h | h
              · injection h with h; injection h with h; exact h.symm
              · rcases Finset.mem_union.mp h with h1 | h2
                · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
                · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
            have : j = j' := hj1.symm.trans hj2
            subst this; omega
        · have hhat := hsC'.1
          rw [stdKHatLayer, Finset.mem_filter] at hhat
          rcases hhat.2.2 with rfl | ⟨j2, _, σ, _, k, hsub⟩
          · simp at hapex'
          · have hj1 : j2 = j := by
              rcases Finset.mem_insert.mp (hsub hsS'.1) with h | h
              · injection h with h; injection h with h; exact h.symm
              · rcases Finset.mem_union.mp h with h1 | h2
                · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
                · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
            have hj2 : j2 = j' := by
              rcases Finset.mem_insert.mp (hsub hapex') with h | h
              · injection h with h; injection h with h; exact h.symm
              · rcases Finset.mem_union.mp h with h1 | h2
                · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
                · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
            have : j' = j := hj2.symm.trans hj1
            subst this
            exact hno v (Nat.lt_succ_self _) hsS'.2.1
      refine ⟨hnotS, ?_⟩
      intro hsT
      obtain ⟨τ, hτS, rfl⟩ := Finset.mem_image.mp hsT
      have hτS' := (Finset.mem_filter.mp hτS).2
      have hnext_τ : τ ∈ stdKMid n r j.1 (v.1 + 1) :=
        (isSimpComplex_stdKMid n r j.1 (v.1 + 1) _ hsNext0).2 τ (Finset.subset_insert _ _)
          ⟨inr (j, none), hτS'.1⟩
      -- same contradiction for τ
      rw [stdKMid, Finset.mem_filter] at hnext_τ
      rcases hnext_τ.2 with hsK | ⟨j', hapex', hgt | ⟨heq, hno⟩⟩
      · rw [stdK, Finset.mem_filter] at hsK
        rcases hsK.2.2 with hW | ⟨j', σ, _, h1 | ⟨k, h2⟩⟩
        · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hW
          rw [← hw] at hτS'
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp hτS'.1; simp at h
        · have hjj : j' = j := by
            rcases Finset.mem_insert.mp (h1 hτS'.1) with h | h
            · injection h with h; injection h with h; exact h.symm
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
          subst hjj
          rcases Finset.mem_insert.mp (h1 hτS'.2.1) with h | h
          · simp at h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        · rcases Finset.mem_union.mp (h2 hτS'.1) with h | h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
      · have hhat := hnext_τ.1
        rw [stdKHatLayer, Finset.mem_filter] at hhat
        rcases hhat.2.2 with rfl | ⟨j2, _, σ, _, k, hsub⟩
        · simp at hapex'
        · have hj1 : j2 = j := by
            rcases Finset.mem_insert.mp (hsub hτS'.1) with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          have hj2 : j2 = j' := by
            rcases Finset.mem_insert.mp (hsub hapex') with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          have : j = j' := hj1.symm.trans hj2
          subst this; omega
      · have hhat := hnext_τ.1
        rw [stdKHatLayer, Finset.mem_filter] at hhat
        rcases hhat.2.2 with rfl | ⟨j2, _, σ, _, k, hsub⟩
        · simp at hapex'
        · have hj1 : j2 = j := by
            rcases Finset.mem_insert.mp (hsub hτS'.1) with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          have hj2 : j2 = j' := by
            rcases Finset.mem_insert.mp (hsub hapex') with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          have : j' = j := hj2.symm.trans hj1
          subst this
          exact hno v (Nat.lt_succ_self _) hτS'.2.1
    · rintro ⟨hnotS, hnotT⟩
      rw [stdKMid, Finset.mem_filter]
      refine ⟨hsC'.1, ?_⟩
      rcases hsC'.2 with hsK | ⟨j', hapex', hgt | ⟨heq, hno⟩⟩
      · exact Or.inl hsK
      · exact Or.inr ⟨j', hapex', Or.inl hgt⟩
      · have hjj : j' = j := Fin.ext heq
        subst hjj
        refine Or.inr ⟨j', hapex', Or.inr ⟨rfl, fun u hu hmem => ?_⟩⟩
        by_cases huv : u.1 = v.1
        · have hu_eq : u = v := Fin.ext huv
          subst hu_eq
          by_cases hxs : x ∈ s
          · apply hnotT
            refine Finset.mem_image.mpr ⟨s.erase x, ?_, Finset.insert_erase hxs⟩
            rw [Finset.mem_filter]
            have hne : (s.erase x).Nonempty := ⟨inr (j', none), Finset.mem_erase.mpr ⟨by simp [x], hapex'⟩⟩
            have herC : s.erase x ∈ C := (isSimpComplex_stdKMid n r j'.1 u.1 s hsC).2 _ (Finset.erase_subset _ _) hne
            exact ⟨herC, Finset.mem_erase.mpr ⟨by simp [x], hapex'⟩,
              Finset.mem_erase.mpr ⟨by simp [x], hmem⟩, Finset.notMem_erase _ _⟩
          · exact hnotS (Finset.mem_filter.mpr ⟨hsC, hapex', hmem, hxs⟩)
        · exact hno u (by omega) hmem
  have hpair : ∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S := by
    intro τ hτS
    have hτS' := Finset.mem_filter.mp hτS
    refine ⟨hτS'.2.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2.2 (Finset.mem_insert_self x τ)⟩
    have hτC := hτS'.1
    dsimp only [C] at hτC
    rw [stdKMid, Finset.mem_filter] at hτC
    have hτhat := hτC.1
    rw [stdKHatLayer, Finset.mem_filter] at hτhat
    rcases hτhat.2.2 with rfl | ⟨j', _, σ, hσ, k, hsub⟩
    · have := hτS'.2.1; simp at this
    · have hjj : j' = j := by
        rcases Finset.mem_insert.mp (hsub hτS'.2.1) with h | h
        · injection h with h; injection h with h; exact h.symm
        · rcases Finset.mem_union.mp h with h1 | h2
          · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
          · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
      subst hjj
      -- v ∈ σ and k ≤ v because inl (stdf0 n r j' v) ∈ τ
      have hv_in : v ∈ σ ∧ k ≤ v := by
        rcases Finset.mem_insert.mp (hsub hτS'.2.2.1) with h | h
        · simp at h
        · rcases Finset.mem_union.mp h with h1 | h2
          · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
          · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
            have huf : stdf0 n r j' u = stdf0 n r j' v := inl.inj hu_eq
            have hueq : u = v := stdf0_injective n r j' huf
            subst hueq
            exact Finset.mem_filter.mp hu
      -- no u < v has inl (stdf0 n r j' u) ∈ τ
      have hno_lt : ∀ u : Fin (n + 2), u.1 < v.1 → inl (stdf0 n r j' u) ∉ τ := by
        rcases hτC.2 with hτK | ⟨j2, hapex2, hgt | ⟨heq, hno⟩⟩
        · exfalso
          rw [stdK, Finset.mem_filter] at hτK
          rcases hτK.2.2 with hW | ⟨j2, σ2, _, h1 | ⟨k2, h2⟩⟩
          · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hW
            rw [← hw] at hτS'
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp hτS'.2.1; simp at h
          · have h2j : j2 = j' := by
              rcases Finset.mem_insert.mp (h1 hτS'.2.1) with h | h
              · injection h with h; injection h with h; exact h.symm
              · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
            subst h2j
            rcases Finset.mem_insert.mp (h1 hτS'.2.2.1) with h | h
            · simp at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
          · rcases Finset.mem_union.mp (h2 hτS'.2.1) with h | h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        · exfalso
          have h2j : j' = j2 := by
            rcases Finset.mem_insert.mp (hsub hapex2) with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          subst h2j; omega
        · have h2j : j' = j2 := by
            rcases Finset.mem_insert.mp (hsub hapex2) with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          subst h2j; exact hno
      dsimp only [C]
      rw [stdKMid, Finset.mem_filter]
      refine ⟨?_, Or.inr ⟨j', Finset.mem_insert_of_mem hτS'.2.1, Or.inr ⟨rfl, fun u hu hmem => ?_⟩⟩⟩
      · rw [stdKHatLayer, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, Or.inr ⟨j', j'.2, σ, hσ, v, ?_⟩⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyτ
        · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
          exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_in.1, le_rfl⟩, rfl⟩
        · rcases Finset.mem_insert.mp (hsub hyτ) with rfl | hmem
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_union.mp hmem with h1 | h2
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
              have hu' := Finset.mem_filter.mp hu
              refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
              exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu'.1, hu'.2.trans hv_in.2⟩, rfl⟩
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
              have hu' := Finset.mem_filter.mp hu
              have hvu : v ≤ u := by
                by_contra hlt
                exact hno_lt u (Nat.lt_of_not_le hlt) hyτ
              refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
              exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu'.1, hvu⟩, rfl⟩
      · rcases Finset.mem_insert.mp hmem with h | h
        · simp [x] at h
        · exact hno_lt u hu h
  have hclosed : ∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x) := by
    intro τ hτS ρ hρC hτρ
    have hτS' := (Finset.mem_filter.mp hτS).2
    by_cases hxρ : x ∈ ρ
    · right
      refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
      rw [Finset.mem_filter]
      have hne : (ρ.erase x).Nonempty := ⟨inr (j, none), Finset.mem_erase.mpr ⟨by simp [x], hτρ.1 hτS'.1⟩⟩
      have herC : ρ.erase x ∈ C := (isSimpComplex_stdKMid n r j.1 v.1 ρ hρC).2 _ (Finset.erase_subset _ _) hne
      exact ⟨herC, Finset.mem_erase.mpr ⟨by simp [x], hτρ.1 hτS'.1⟩,
        Finset.mem_erase.mpr ⟨by simp [x], hτρ.1 hτS'.2.1⟩, Finset.notMem_erase _ _⟩
    · left
      exact Finset.mem_filter.mpr ⟨hρC, hτρ.1 hτS'.1, hτρ.1 hτS'.2.1, hxρ⟩
  have hbatch := batch_collapse P hcol S.card C S x rfl (isSimpComplex_stdKMid n r j.1 v.1) hSC hpair hclosed
  have hset : C \ (S ∪ S.image (insert x)) = stdKMid n r j.1 (v.1 + 1) := by
    ext s
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hsC, hnot⟩
      exact (hmem_iff s hsC).mpr hnot
    · intro hsNext
      have hsC : s ∈ C := by
        dsimp only [C]
        rw [stdKMid, Finset.mem_filter] at hsNext ⊢
        refine ⟨hsNext.1, ?_⟩
        rcases hsNext.2 with hsK | ⟨j', hapex', hgt | ⟨heq, hno⟩⟩
        · exact Or.inl hsK
        · exact Or.inr ⟨j', hapex', Or.inl hgt⟩
        · exact Or.inr ⟨j', hapex', Or.inr ⟨heq, fun u hu => hno u (Nat.lt_succ_of_lt hu)⟩⟩
      exact ⟨hsC, (hmem_iff s hsC).mp hsNext⟩
  rw [hset] at hbatch
  exact hbatch

private lemma P_stdKHat_iff_stdK (n r : ℕ)
    (P : Finset (Finset (StdU n r)) → Prop)
    (hcol : ∀ {C : Finset (Finset (StdU n r))} (σ τ), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    P (stdKHatLayer n r r) ↔ P (stdK n r) := by
  rw [← stdKMid_init n r, ← stdKMid_end n r]
  have hstep_j : ∀ j0 : ℕ, j0 < r → (P (stdKMid n r j0 0) ↔ P (stdKMid n r (j0 + 1) 0)) := by
    intro j0 hj0
    rw [← stdKMid_step_j n r j0]
    have hstep_v : ∀ v : ℕ, v ≤ n + 2 → (P (stdKMid n r j0 0) ↔ P (stdKMid n r j0 v)) := by
      intro v
      induction v with
      | zero => intro _; exact Iff.rfl
      | succ v ih =>
        intro hv
        exact (ih (by omega)).trans (stdKMid_step_v n r P hcol ⟨j0, hj0⟩ ⟨v, hv⟩)
    exact hstep_v (n + 2) le_rfl
  have hwalk : ∀ j0 : ℕ, j0 ≤ r → (P (stdKMid n r 0 0) ↔ P (stdKMid n r j0 0)) := by
    intro j0
    induction j0 with
    | zero => intro _; exact Iff.rfl
    | succ j0 ih =>
      intro hj0
      exact (ih (by omega)).trans (hstep_j j0 hj0)
  exact hwalk r le_rfl

private lemma P_stdKHatLayer_step (n r : ℕ)
    (P : Finset (Finset (StdU n r)) → Prop)
    (hcol : ∀ {C : Finset (Finset (StdU n r))} (σ τ), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ)))
    (j : Fin r) :
    P (stdKHatLayer n r (j.1 + 1)) ↔ P (stdKHatLayer n r j.1) := by
  let C := stdKHatLayer n r (j.1 + 1)
  let x : StdU n r := inr (j, none)
  let pS : Finset (StdU n r) → Prop := fun s =>
    x ∉ s ∧ s ≠ {inl none} ∧
    ∃ σ ∈ stdS0 n r j, ∃ k : Fin (n + 2),
      s ⊆ (σ.filter (· ≤ k)).image (fun u => inr (j, some u)) ∪
          (σ.filter (k ≤ ·)).image (inl ∘ stdf0 n r j)
  let S := C.filter pS
  have hmemS : ∀ s, s ∈ S ↔ s ∈ C ∧ pS s := fun s => by
    dsimp only [S]
    exact Finset.mem_filter
  have hSC : S ⊆ C := fun s hs => ((hmemS s).mp hs).1
  have hpair : ∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S := by
    intro τ hτS
    have hτS' := ((hmemS τ).mp hτS).2
    refine ⟨hτS'.1, ?_, fun h => ((hmemS _).mp h).2.1 (Finset.mem_insert_self x τ)⟩
    obtain ⟨σ, hσ, k, hsub⟩ := hτS'.2.2
    dsimp only [C]
    rw [stdKHatLayer, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, Or.inr ⟨j, Nat.lt_succ_self _, σ, hσ, k, ?_⟩⟩
    exact Finset.insert_subset_insert x hsub
  have hclosed : ∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x) := by
    intro τ hτS ρ hρC hτρ
    have hτS' := ((hmemS τ).mp hτS).2
    have hτne : τ.Nonempty := (isSimpComplex_stdKHatLayer n r (j.1 + 1) τ (hSC hτS)).1
    have hτhas_j : ∃ y ∈ τ, (∃ u, y = inr (j, some u)) ∨ (∃ k, y = inl (some (j, k))) := by
      by_contra hno
      push Not at hno
      apply hτS'.2.1
      refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hτne, fun y hy => ?_⟩
      obtain ⟨σ, _, k, hsub⟩ := hτS'.2.2
      rcases Finset.mem_union.mp (hsub hy) with h1 | h2
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
        exact absurd rfl ((hno _ hy).1 u)
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
        cases u using Fin.cases with
        | zero => simp [stdf0]
        | succ k' => exact absurd (by simp [stdf0]) ((hno _ hy).2 k')
    obtain ⟨y, hyτ, hyj⟩ := hτhas_j
    have hyρ : y ∈ ρ := hτρ.1 hyτ
    have hρhat := hρC
    dsimp only [C] at hρhat
    rw [stdKHatLayer, Finset.mem_filter] at hρhat
    rcases hρhat.2.2 with rfl | ⟨j', _, σ, hσ, k, hsub⟩
    · rcases hyj with ⟨u, rfl⟩ | ⟨k, rfl⟩ <;> simp at hyρ
    · have hjj : j' = j := by
        rcases Finset.mem_insert.mp (hsub hyρ) with h | h
        · rcases hyj with ⟨u, rfl⟩ | ⟨k, rfl⟩ <;> simp at h
        · rcases Finset.mem_union.mp h with h1 | h2
          · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h1
            rcases hyj with ⟨u', rfl⟩ | ⟨k', rfl⟩
            · exact (Prod.mk.inj (inr.inj hu)).1
            · simp at hu
          · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h2
            rcases hyj with ⟨u', rfl⟩ | ⟨k', rfl⟩
            · simp at hu
            · cases u using Fin.cases with
              | zero => simp [stdf0] at hu
              | succ k2 =>
                simp only [Function.comp_apply, stdf0, Fin.cases_succ, inl.injEq,
                  Option.some.injEq, Prod.mk.injEq] at hu
                exact hu.1
      subst hjj
      by_cases hxρ : x ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
        rw [hmemS]
        have hyer : y ∈ ρ.erase x := Finset.mem_erase.mpr ⟨by rcases hyj with ⟨u, rfl⟩ | ⟨k, rfl⟩ <;> simp [x], hyρ⟩
        have herC : ρ.erase x ∈ C := (isSimpComplex_stdKHatLayer n r (j'.1 + 1) ρ hρC).2 _ (Finset.erase_subset _ _) ⟨y, hyer⟩
        refine ⟨herC, Finset.notMem_erase _ _, ?_, σ, hσ, k, ?_⟩
        · intro heq; rw [heq] at hyer; rcases hyj with ⟨u, rfl⟩ | ⟨k, rfl⟩ <;> simp at hyer
        · intro z hz
          have hz' := Finset.mem_erase.mp hz
          rcases Finset.mem_insert.mp (hsub hz'.2) with h | h
          · exact absurd h hz'.1
          · exact h
      · left
        refine (hmemS ρ).mpr ⟨hρC, hxρ, ?_, σ, hσ, k, ?_⟩
        · intro heq; rw [heq] at hyρ; rcases hyj with ⟨u, rfl⟩ | ⟨k, rfl⟩ <;> simp at hyρ
        · intro z hz
          rcases Finset.mem_insert.mp (hsub hz) with rfl | h
          · exact absurd hz hxρ
          · exact h
  have hbatch := batch_collapse P hcol S.card C S x rfl (isSimpComplex_stdKHatLayer n r (j.1 + 1)) hSC hpair hclosed
  let C1 := C \ (S ∪ S.image (insert x))
  have hC1_eq : C1 = insert {x, inl none} (insert {x} (stdKHatLayer n r j.1)) := by
    ext s
    simp only [C1, Finset.mem_sdiff, Finset.mem_union, not_or, Finset.mem_insert]
    constructor
    · rintro ⟨hsC, hnotS, hnotT⟩
      have hsC' := hsC
      dsimp only [C] at hsC'
      rw [stdKHatLayer, Finset.mem_filter] at hsC'
      rcases hsC'.2.2 with rfl | ⟨j', hj', σ, hσ, k, hsub⟩
      · right; right
        rw [stdKHatLayer, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, Or.inl rfl⟩
      · by_cases hlt : j'.1 < j.1
        · right; right
          rw [stdKHatLayer, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hsC'.2.1, Or.inr ⟨j', hlt, σ, hσ, k, hsub⟩⟩
        · have hjj : j' = j := Fin.ext (by omega)
          subst hjj
          by_cases hxs : x ∈ s
          · by_cases honly : s = {x}
            · right; left; exact honly
            · by_cases hpair2 : s = {x, inl none}
              · left; exact hpair2
              · exfalso
                apply hnotT
                refine Finset.mem_image.mpr ⟨s.erase x, ?_, Finset.insert_erase hxs⟩
                have hne : (s.erase x).Nonempty := by
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty] at hemp
                  apply honly
                  rw [← Finset.insert_erase hxs, hemp]
                  simp
                have herne : s.erase x ≠ {inl none} := by
                  intro heq
                  apply hpair2
                  rw [← Finset.insert_erase hxs, heq]
                have herC : s.erase x ∈ C :=
                  (isSimpComplex_stdKHatLayer n r (j'.1 + 1) s hsC).2 _ (Finset.erase_subset _ _) hne
                refine (hmemS _).mpr ⟨herC, Finset.notMem_erase _ _, herne, σ, hσ, k, ?_⟩
                intro z hz
                have hz' := Finset.mem_erase.mp hz
                rcases Finset.mem_insert.mp (hsub hz'.2) with h | h
                · exact absurd h hz'.1
                · exact h
          · by_cases hbase : s = {inl none}
            · right; right
              rw [stdKHatLayer, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hbase ▸ Finset.singleton_nonempty _, Or.inl hbase⟩
            · exfalso
              apply hnotS
              refine (hmemS s).mpr ⟨hsC, hxs, hbase, σ, hσ, k, ?_⟩
              intro z hz
              rcases Finset.mem_insert.mp (hsub hz) with rfl | h
              · exact absurd hz hxs
              · exact h
    · rintro (rfl | rfl | hsPrev)
      · have hmem : ({x, inl none} : Finset (StdU n r)) ∈ C := by
          dsimp only [C]
          rw [stdKHatLayer, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, Or.inr ⟨j, Nat.lt_succ_self _, {0}, ?_, 0, ?_⟩⟩
          · rw [stdS0, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hz']
              refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
              exact Finset.mem_image.mpr ⟨0, by simp, by simp [stdf0]⟩
        refine ⟨hmem, fun h => ((hmemS _).mp h).2.1 (Finset.mem_insert_self _ _), ?_⟩
        intro hT
        obtain ⟨τ, hτS, heq⟩ := Finset.mem_image.mp hT
        have hτS' := ((hmemS τ).mp hτS).2
        apply hτS'.2.1
        ext z
        constructor
        · intro hz
          have : z ∈ ({x, inl none} : Finset (StdU n r)) := heq ▸ Finset.mem_insert_of_mem hz
          rcases Finset.mem_insert.mp this with rfl | hz'
          · exact absurd hz hτS'.1
          · exact hz'
        · intro hz
          rw [Finset.mem_singleton.mp hz]
          have : inl none ∈ insert x τ := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp this with h | h
          · simp [x] at h
          · exact h
      · have hmem : ({x} : Finset (StdU n r)) ∈ C := by
          dsimp only [C]
          rw [stdKHatLayer, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.singleton_nonempty _, Or.inr ⟨j, Nat.lt_succ_self _, {0}, ?_, 0, ?_⟩⟩
          · rw [stdS0, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp⟩
          · intro z hz; rw [Finset.mem_singleton.mp hz]; exact Finset.mem_insert_self _ _
        refine ⟨hmem, fun h => ((hmemS _).mp h).2.1 (Finset.mem_singleton_self _), ?_⟩
        intro hT
        obtain ⟨τ, hτS, heq⟩ := Finset.mem_image.mp hT
        have hτne : τ.Nonempty := (isSimpComplex_stdKHatLayer n r (j.1 + 1) τ (hSC hτS)).1
        obtain ⟨z, hz⟩ := hτne
        have : z ∈ ({x} : Finset (StdU n r)) := heq ▸ Finset.mem_insert_of_mem hz
        rw [Finset.mem_singleton.mp this] at hz
        exact ((hmemS τ).mp hτS).2.1 hz
      · have hsC : s ∈ C := by
          dsimp only [C]
          rw [stdKHatLayer, Finset.mem_filter] at hsPrev ⊢
          refine ⟨Finset.mem_univ _, hsPrev.2.1, ?_⟩
          rcases hsPrev.2.2 with rfl | ⟨j', hj', σ, hσ, k, hsub⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨j', Nat.lt_succ_of_lt hj', σ, hσ, k, hsub⟩
        have hxns : x ∉ s := by
          rw [stdKHatLayer, Finset.mem_filter] at hsPrev
          intro hxs
          rcases hsPrev.2.2 with rfl | ⟨j', hj', σ, _, k, hsub⟩
          · simp [x] at hxs
          · rcases Finset.mem_insert.mp (hsub hxs) with h | h
            · injection h with h; injection h with h; omega
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp [x] at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp [x] at h2
        refine ⟨hsC, ?_, fun hT => ?_⟩
        · intro hsS
          have hsS' := ((hmemS s).mp hsS).2
          rw [stdKHatLayer, Finset.mem_filter] at hsPrev
          rcases hsPrev.2.2 with rfl | ⟨j', hj', σ', _, k', hsub'⟩
          · exact hsS'.2.1 rfl
          · obtain ⟨σ, _, k, hsub⟩ := hsS'.2.2
            have hne := hsPrev.2.1
            have : s = {inl none} := by
              refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, fun z hz => ?_⟩
              rcases Finset.mem_union.mp (hsub hz) with h1 | h2
              · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
                rcases Finset.mem_insert.mp (hsub' hz) with h | h
                · simp at h
                · rcases Finset.mem_union.mp h with h1' | h2'
                  · obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1'
                    injection h1' with h1'; injection h1' with h1'; omega
                  · obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2'; simp at h2'
              · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
                cases u using Fin.cases with
                | zero => simp [stdf0]
                | succ k2 =>
                  rcases Finset.mem_insert.mp (hsub' hz) with h | h
                  · simp at h
                  · rcases Finset.mem_union.mp h with h1' | h2'
                    · obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1'; simp at h1'
                    · obtain ⟨u', _, h2'⟩ := Finset.mem_image.mp h2'
                      cases u' using Fin.cases with
                      | zero => simp [stdf0] at h2'
                      | succ k3 =>
                        simp only [Function.comp_apply, stdf0, Fin.cases_succ, inl.injEq,
                          Option.some.injEq, Prod.mk.injEq] at h2'
                        omega
            exact hsS'.2.1 this
        · obtain ⟨τ, _, heq⟩ := Finset.mem_image.mp hT
          exact hxns (heq ▸ Finset.mem_insert_self x τ)
  -- Final single collapse ({x, inl none}, {x}) on C1
  have hC1_simp : IsSimpComplex C1 := by
    rw [hC1_eq]
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs1
    · refine ⟨Finset.insert_nonempty _ _, fun t hts ht => ?_⟩
      simp only [Finset.mem_insert]
      by_cases hxt : x ∈ t
      · by_cases hnt : inl none ∈ t
        · left
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hz => by simpa using hts hz, by rintro (rfl | rfl); exacts [hxt, hnt]⟩
        · right; left
          refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun z hz => ?_⟩
          rcases Finset.mem_insert.mp (hts hz) with rfl | hz'
          · rfl
          · exact absurd (Finset.mem_singleton.mp hz' ▸ hz) hnt
      · right; right
        have ht_eq : t = {inl none} := by
          refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun z hz => ?_⟩
          rcases Finset.mem_insert.mp (hts hz) with rfl | hz'
          · exact absurd hz hxt
          · exact Finset.mem_singleton.mp hz'
        rw [ht_eq, stdKHatLayer, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, Or.inl rfl⟩
    · rcases Finset.mem_insert.mp hs1 with rfl | hs2
      · refine ⟨Finset.singleton_nonempty _, fun t hts ht => ?_⟩
        simp only [Finset.mem_insert]
        right; left
        exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
          ⟨ht, fun z hz => Finset.mem_singleton.mp (hts hz)⟩
      · have hprev := isSimpComplex_stdKHatLayer n r j.1 s hs2
        exact ⟨hprev.1, fun t hts ht => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hprev.2 t hts ht))⟩
  have hfinal : P C1 ↔ P (stdKHatLayer n r j.1) := by
    have hnot_prev : ∀ s ∈ stdKHatLayer n r j.1, x ∉ s := by
      intro s hs hxs
      rw [stdKHatLayer, Finset.mem_filter] at hs
      rcases hs.2.2 with rfl | ⟨j', hj', _, _, _, hsub⟩
      · simp [x] at hxs
      · rcases Finset.mem_insert.mp (hsub hxs) with h | h
        · injection h with h; injection h with h; omega
        · rcases Finset.mem_union.mp h with h1 | h2
          · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp [x] at h1
          · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp [x] at h2
    have hstep := hcol {x, inl none} {x} hC1_simp
      (by rw [hC1_eq]; exact Finset.mem_insert_self _ _)
      (by rw [hC1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨by intro z hz; rw [Finset.mem_singleton.mp hz]; exact Finset.mem_insert_self _ _, ?_⟩
        intro h
        have : inl none ∈ ({x} : Finset (StdU n r)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp [x] at this)
      (by rw [Finset.card_pair (by simp [x]), Finset.card_singleton])
      (by
        intro ρ hρ hss
        rw [hC1_eq] at hρ
        rcases Finset.mem_insert.mp hρ with rfl | hρ1
        · rfl
        · rcases Finset.mem_insert.mp hρ1 with rfl | hρ2
          · exact absurd rfl hss.ne
          · exfalso
            exact hnot_prev ρ hρ2 (hss.1 (Finset.mem_singleton_self x)))
    have her : (C1.erase {x, inl none}).erase {x} = stdKHatLayer n r j.1 := by
      ext s
      rw [hC1_eq]
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2, rfl | rfl | hs⟩
        · exact absurd rfl h2
        · exact absurd rfl h1
        · exact hs
      · intro hs
        refine ⟨fun h => hnot_prev s hs (h ▸ Finset.mem_singleton_self x),
          fun h => hnot_prev s hs (h ▸ Finset.mem_insert_self _ _), Or.inr (Or.inr hs)⟩
    rw [her] at hstep
    exact hstep
  exact hbatch.trans hfinal

private lemma P_stdK_of_point (n r : ℕ)
    (P : Finset (Finset (StdU n r)) → Prop)
    (hpt : P ({{inl none}} : Finset (Finset (StdU n r))))
    (hcol : ∀ {C : Finset (Finset (StdU n r))} (σ τ), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    P (stdK n r) := by
  rw [← P_stdKHat_iff_stdK n r P hcol]
  have hbase : stdKHatLayer n r 0 = {{inl none}} := by
    ext s
    simp only [stdKHatLayer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | ⟨j, hj, _⟩⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Finset.singleton_nonempty _, Or.inl rfl⟩
  have hind : ∀ k : ℕ, k ≤ r → P (stdKHatLayer n r k) := by
    intro k
    induction k with
    | zero => intro _; rw [hbase]; exact hpt
    | succ k ih =>
      intro hk
      exact (P_stdKHatLayer_step n r P hcol ⟨k, hk⟩).mpr (ih (by omega))
  exact hind r le_rfl

/-! ### Part 3: The three hypotheses and main reduction theorem -/

def H1 : Prop :=
  ∀ {X : Type} [Fintype X] (G : SimpleGraph X) (F : Finset (Finset X)),
  (∀ s, s ∈ F ↔ s.Nonempty ∧ G.IsClique (s : Set X)) → ContractibleSpace ↥(cliqueRealization G) →
  ∃ (n r m : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (S : Fin r → Finset (Finset (Fin m)))
    (f : Fin r → Fin m → Option (Fin r × Fin (n + 1))), 2 ≤ n ∧ IsUnit A.det ∧
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let K := univ.filter fun s : Finset (V ⊕ Fin r × Option (Fin m)) => s.Nonempty ∧
    (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let R j := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
  let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
  (∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W) ∧
  (∃ (ψ : Fin r → Fin m → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : ∀ i j, C(↥(R j), ↥B)),
    (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧ (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
    (∀ j, Bijective (hΨ j)) ∧ (∀ i j x, let q k := ∑ u with f j u = some (i, k), x.1 u
      (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
    ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = A i j • Hn.map (TopCat.ofHom (hΨ j))) ∧
  ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
    (∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
      (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
    (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) → P K → P F

def H2 : Prop :=
  ∀ n r : ℕ, 2 ≤ n →
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let F m := Fin r → Finset (Finset (Fin m)); let Fm m := Fin r → Fin m → V
  let K m (S : F m) (f : Fm m) := univ.filter fun s : Finset (V ⊕ Fin r × Option (Fin m)) =>
    s.Nonempty ∧ (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
    s ⊆ insert (inr (j, none)) (σ.image g) ∨ ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
  let Q m (M : Matrix (Fin r) (Fin r) ℤ) (S : F m) (f : Fm m) :=
    let R j := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
    (∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W) ∧
    ∃ (ψ : Fin r → Fin m → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : ∀ i j, C(↥(R j), ↥B)),
    (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧ (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
    (∀ j, Bijective (hΨ j)) ∧ (∀ i j x, let q k := ∑ u with f j u = some (i, k), x.1 u
      (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
    ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = M i j • Hn.map (TopCat.ofHom (hΨ j))
  ∀ m A E S f, ((∃ j k, j ≠ k ∧ ∃ s : Bool, E = transvection j k (if s then 1 else -1)) ∨
    ∃ j, E = diagonal (update 1 j (-1))) → Q m A S f → ∃ m2 S2 f2, Q m2 (A * E) S2 f2 ∧
  ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
    (∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
    (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
    (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
    σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
    (P C ↔ P ((C.erase σ).erase τ))) → P (K m2 S2 f2) → P (K m S f)

def H3 : Prop :=
  ∀ n r : ℕ, 2 ≤ n →
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let F m := Fin r → Finset (Finset (Fin m)); let Fm m := Fin r → Fin m → V
  let K m (S : F m) (f : Fm m) := univ.filter fun s : Finset (V ⊕ Fin r × Option (Fin m)) =>
    s.Nonempty ∧ (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
    s ⊆ insert (inr (j, none)) (σ.image g) ∨ ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
  let S0 : F (n + 2) := fun _ => univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1
  let f0 : Fm (n + 2) := fun j => Fin.cases (motive := fun _ => V) none fun k => some (j, k)
  ∀ m (S : F m) (f : Fm m),
  let R j := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
  (∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W) →
  (∃ (ψ : Fin r → Fin m → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : ∀ i j, C(↥(R j), ↥B)),
    (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧ (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
    (∀ j, Bijective (hΨ j)) ∧ (∀ i j x, let q k := ∑ u with f j u = some (i, k), x.1 u
      (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
    ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = (if i = j then (1 : ℤ) else 0) • Hn.map (TopCat.ofHom (hΨ j))) →
  ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
    (∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
    (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
    (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
    σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
    (P C ↔ P ((C.erase σ).erase τ))) → P (K (n + 2) S0 f0) → P (K m S f)

theorem main : H1 → H2 → H3 → OMA.R_mo_361723_R1.H4 := by
  intro h1 h2 h3 X _ G hcontr
  classical
  let F : Finset (Finset X) := univ.filter fun s => s.Nonempty ∧ G.IsClique (s : Set X)
  have hF_mem : ∀ s : Finset X, s ∈ F ↔ s.Nonempty ∧ G.IsClique (s : Set X) := by
    intro s; simp [F]
  refine ⟨F, hF_mem, ?_⟩
  intro P hpt hiso hcol
  have hcol' : ∀ {Z : Type} {C : Finset (Finset Z)} (σ τ : Finset Z),
      (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ)) := by
    intro Z C σ τ hC hσ hτ hτσ hcard hfree
    refine hcol σ τ (fun s hs => (hC s hs).1) (fun s hs t ht hts => (hC s hs).2 t hts ht)
      hσ hτ hτσ hcard ?_ hfree ?_
    · intro ρ hρ hσρ
      exact hσρ.ne' (hfree ρ hρ (hτσ.trans hσρ))
    · intro ρ
      simp only [Finset.mem_erase]
      tauto
  obtain ⟨n, r, m, A, S, f, hn2, hAdet, hSf, hdeg, hKF⟩ := h1 G F hF_mem hcontr
  have hA1 : ColEquiv A 1 := colEquiv_one_of_isUnit_det A hAdet
  let O := Option (Fin (n + 1))
  let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let Fm m' := Fin r → Fin m' → V
  let K m' (S' : Fin r → Finset (Finset (Fin m'))) (f' : Fm m') :=
    univ.filter fun s : Finset (V ⊕ Fin r × Option (Fin m')) =>
      s.Nonempty ∧ (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S' j, let g u := inr (j, some u)
        s ⊆ insert (inr (j, none)) (σ.image g) ∨
        ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f' j))
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
  let D m' (M : Matrix (Fin r) (Fin r) ℤ) (S' : Fin r → Finset (Finset (Fin m'))) (f' : Fm m') :=
    let R j := {x : Fin m' → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S' j, ∀ u, 0 < x u → u ∈ σ}
    (∀ j, ∀ σ ∈ S' j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S' j) ∧ σ.image (f' j) ∈ W) ∧
    ∃ (ψ : Fin r → Fin m' → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : ∀ i j, C(↥(R j), ↥B)),
      (∀ j, ∀ σ ∈ S' j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧ (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
      (∀ j, Bijective (hΨ j)) ∧
      (∀ i j x, let q k := ∑ u with f' j u = some (i, k), x.1 u
        (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
      ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = M i j • Hn.map (TopCat.ofHom (hΨ j))
  have hwalk : ∀ {A0 B0 : Matrix (Fin r) (Fin r) ℤ}, ColEquiv A0 B0 →
      ∀ (m0 : ℕ) (S0 : Fin r → Finset (Finset (Fin m0))) (f0 : Fm m0),
      D m0 A0 S0 f0 → ∃ m1 S1 f1, D m1 B0 S1 f1 ∧ (P (K m1 S1 f1) → P (K m0 S0 f0)) := by
    intro A0 B0 hAB
    induction hAB with
    | refl =>
      intro m0 S0 f0 hD0
      exact ⟨m0, S0, f0, hD0, id⟩
    | @tail B0 C0 _ hstep ih =>
      intro m0 S0 f0 hD0
      obtain ⟨m1, S1, f1, hD1, hP10⟩ := ih m0 S0 f0 hD0
      rcases hstep with ⟨E, hE, rfl⟩
      obtain ⟨m2, S2, f2, hD2, hP21⟩ := h2 n r hn2 m1 B0 E S1 f1 hE hD1
      exact ⟨m2, S2, f2, hD2, fun hP2 => hP10 (hP21 P hiso hcol' hP2)⟩
  obtain ⟨m1, S1, f1, ⟨hSf1, hdeg1⟩, hP10⟩ := hwalk hA1 m S f ⟨hSf, hdeg⟩
  have hPstd : P (stdK n r) :=
    P_stdK_of_point n r (P (V := StdU n r)) (hpt (inl none)) (fun σ τ hC hσ hτ hτσ hcard hfree => by
      convert hcol' σ τ hC hσ hτ hτσ hcard hfree)
  have hdeg1' : let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
      let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
      let R j := {x : Fin m1 → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S1 j, ∀ u, 0 < x u → u ∈ σ}
      let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
      ∃ (ψ : Fin r → Fin m1 → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : ∀ i j, C(↥(R j), ↥B)),
        (∀ j, ∀ σ ∈ S1 j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧ (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
        (∀ j, Bijective (hΨ j)) ∧
        (∀ i j x, let q k := ∑ u with f1 j u = some (i, k), x.1 u
          (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
        ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = (if i = j then (1 : ℤ) else 0) • Hn.map (TopCat.ofHom (hΨ j)) := by
    obtain ⟨ψ, hΨ, hpf, h1', h2', h3', h4', h5'⟩ := hdeg1
    refine ⟨ψ, hΨ, hpf, h1', h2', h3', h4', fun i j => ?_⟩
    simpa [Matrix.one_apply] using h5' i j
  have hP1 := h3 n r hn2 m1 S1 f1 hSf1 hdeg1' P hiso hcol' hPstd
  have hPK := hP10 hP1
  exact hKF P hiso hcol' hPK

end OMA.R_mo_361723_R1_H4_R1
