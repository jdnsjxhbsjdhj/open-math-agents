import OMAReductions.R_mo_365710_R1_H4_R1
import Mathlib

-- Step mo-365710.R1.H4.R1.H2: hypothesis H2 of reduction mo-365710.R1.H4.R1
-- Credit: @ordinarybob
-- Credit: @bigdegenenergy (Birkhoff-Witt PBW theorem adapted from proofs/mo-365710.R1.H2.lean)

/-!
# Center of the skew field of fractions of U(sp_2n)

We prove `OMA.R_mo_365710_R1_H4_R1.H2` (Dixmier's theorem for the symplectic Lie algebra):
every central element of a skew field of right fractions of `U(sp_2n(K))` in characteristic zero
is a quotient of two central elements of `U(sp_2n(K))`.

The proof is completely algebraic:
1. Construct an explicit orthogonal rational basis of `sp_2n` split into symmetric and
   skew-symmetric matrices, yielding rational structure constants and a signed adjoint identity.
2. Adapt the Birkhoff-Witt PBW theorem to obtain the canonical filtration, leading symbol map
   to multivariate polynomials, and base-change homomorphism from `U(sp_2n(ℚ))` to `U(sp_2n(K))`.
3. Construct an `ad`-equivariant positive-definite inner product on each filtered piece of
   `U(sp_2n(ℚ))`, yielding a symmetric positive-semidefinite Casimir operator and an explicit
   rational Reynolds projection polynomial `P_d` with `P_d(0) = 1`.
4. Prove strict positivity of the Fischer inner product of `P * Pᵀ` against powers of the
   quadratic Casimir polynomial via an algebraic Hermite-moment expansion over `ℚ`, ensuring
   that projecting a suitable right multiple in the denominator ideal produces a nonzero central
   denominator.
-/

namespace OMA.P_mo_365710_R1_H4_R1_H2

open scoped BigOperators Matrix

section SpBasis

abbrev SpPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

abbrev SpIdx (n : ℕ) :=
  (Fin n ⊕ SpPair n ⊕ SpPair n) ⊕ (Fin n ⊕ Fin n) ⊕ (SpPair n ⊕ SpPair n)

def spSgn {n : ℕ} : SpIdx n → ℤ
  | .inl (.inl _) => 1
  | .inl (.inr (.inl _)) => 1
  | .inl (.inr (.inr _)) => -1
  | .inr (.inl (.inl _)) => 1
  | .inr (.inl (.inr _)) => -1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => -1

lemma spSgn_sq {n : ℕ} (idx : SpIdx n) : spSgn idx ^ 2 = 1 := by
  rcases idx with (i | p | p) | ((i | i) | (p | p)) <;> norm_num [spSgn]

lemma spSgn_mul_self {n : ℕ} (idx : SpIdx n) : spSgn idx * spSgn idx = 1 := by
  rcases idx with (i | p | p) | ((i | i) | (p | p)) <;> norm_num [spSgn]

def spWeight {n : ℕ} : SpIdx n → ℕ
  | .inl (.inl _) => 2
  | .inl (.inr (.inl _)) => 4
  | .inl (.inr (.inr _)) => 4
  | .inr (.inl (.inl _)) => 2
  | .inr (.inl (.inr _)) => 2
  | .inr (.inr (.inl _)) => 4
  | .inr (.inr (.inr _)) => 4

lemma spWeight_pos {n : ℕ} (idx : SpIdx n) : 0 < spWeight idx := by
  rcases idx with (i | p | p) | ((i | i) | (p | p)) <;> norm_num [spWeight]

def spMatInt (n : ℕ) (idx : SpIdx n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
  match idx with
  | .inl (.inl i) => fun a b =>
      match a, b with
      | .inl r, .inl c => if r = i ∧ c = i then 1 else 0
      | .inr r, .inr c => if r = i ∧ c = i then -1 else 0
      | _, _ => 0
  | .inl (.inr (.inl p)) => fun a b =>
      match a, b with
      | .inl r, .inl c => if (r = p.1.1 ∧ c = p.1.2) ∨ (r = p.1.2 ∧ c = p.1.1) then 1 else 0
      | .inr r, .inr c => if (r = p.1.1 ∧ c = p.1.2) ∨ (r = p.1.2 ∧ c = p.1.1) then -1 else 0
      | _, _ => 0
  | .inl (.inr (.inr p)) => fun a b =>
      match a, b with
      | .inl r, .inl c =>
          if r = p.1.1 ∧ c = p.1.2 then 1 else if r = p.1.2 ∧ c = p.1.1 then -1 else 0
      | .inr r, .inr c =>
          if r = p.1.1 ∧ c = p.1.2 then 1 else if r = p.1.2 ∧ c = p.1.1 then -1 else 0
      | _, _ => 0
  | .inr (.inl (.inl i)) => fun a b =>
      match a, b with
      | .inl r, .inr c => if r = i ∧ c = i then 1 else 0
      | .inr r, .inl c => if r = i ∧ c = i then 1 else 0
      | _, _ => 0
  | .inr (.inl (.inr i)) => fun a b =>
      match a, b with
      | .inl r, .inr c => if r = i ∧ c = i then 1 else 0
      | .inr r, .inl c => if r = i ∧ c = i then -1 else 0
      | _, _ => 0
  | .inr (.inr (.inl p)) => fun a b =>
      match a, b with
      | .inl r, .inr c => if (r = p.1.1 ∧ c = p.1.2) ∨ (r = p.1.2 ∧ c = p.1.1) then 1 else 0
      | .inr r, .inl c => if (r = p.1.1 ∧ c = p.1.2) ∨ (r = p.1.2 ∧ c = p.1.1) then 1 else 0
      | _, _ => 0
  | .inr (.inr (.inr p)) => fun a b =>
      match a, b with
      | .inl r, .inr c => if (r = p.1.1 ∧ c = p.1.2) ∨ (r = p.1.2 ∧ c = p.1.1) then 1 else 0
      | .inr r, .inl c => if (r = p.1.1 ∧ c = p.1.2) ∨ (r = p.1.2 ∧ c = p.1.1) then -1 else 0
      | _, _ => 0

def spMat (R : Type) [Ring R] (n : ℕ) (idx : SpIdx n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  fun a b => (spMatInt n idx a b : R)

private lemma symm_pair_iff {n : ℕ} (a b i j : Fin n) :
    ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) ↔ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
  tauto

lemma mem_sp_iff {R : Type} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    A ∈ LieAlgebra.Symplectic.sp (Fin n) R ↔
      (∀ i j : Fin n, A (Sum.inr j) (Sum.inr i) = -A (Sum.inl i) (Sum.inl j)) ∧
      (∀ i j : Fin n, A (Sum.inl j) (Sum.inr i) = A (Sum.inl i) (Sum.inr j)) ∧
      (∀ i j : Fin n, A (Sum.inr j) (Sum.inl i) = A (Sum.inr i) (Sum.inl j)) := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change Aᵀ * Matrix.J (Fin n) R = Matrix.J (Fin n) R * (-A) ↔ _
  have hmul : ∀ x y : Fin n ⊕ Fin n,
      (Aᵀ * Matrix.J (Fin n) R) x y = (Matrix.J (Fin n) R * (-A)) x y ↔
      match x, y with
      | .inl i, .inl j => -A (.inr j) (.inl i) = -A (.inr i) (.inl j)
      | .inl i, .inr j => -A (.inl j) (.inl i) = A (.inr i) (.inr j)
      | .inr i, .inl j => A (.inr j) (.inr i) = -A (.inl i) (.inl j)
      | .inr i, .inr j => A (.inl j) (.inr i) = A (.inl i) (.inr j) := by
    intro x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.J, Matrix.transpose_apply, Matrix.neg_apply, Fintype.sum_sum_type]
    rcases x with i | i <;> rcases y with j | j <;>
      simp [Matrix.fromBlocks, Matrix.one_apply]
  constructor
  · intro h
    have hxy : ∀ x y, (Aᵀ * Matrix.J (Fin n) R) x y = (Matrix.J (Fin n) R * (-A)) x y :=
      fun x y => congrFun (congrFun h x) y
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · exact (hmul (.inr i) (.inl j)).mp (hxy (.inr i) (.inl j))
    · exact (hmul (.inr i) (.inr j)).mp (hxy (.inr i) (.inr j))
    · have h1 := (hmul (.inl i) (.inl j)).mp (hxy (.inl i) (.inl j))
      exact neg_inj.mp h1
  · rintro ⟨h1, h2, h3⟩
    ext x y
    rw [hmul x y]
    rcases x with i | i <;> rcases y with j | j
    · simp [h3 i j]
    · exact (h1 j i).symm
    · exact h1 i j
    · exact h2 i j

lemma spMat_mem_sp (R : Type) [CommRing R] (n : ℕ) (idx : SpIdx n) :
    spMat R n idx ∈ LieAlgebra.Symplectic.sp (Fin n) R := by
  rw [mem_sp_iff]
  rcases idx with (k | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) | ((k | k) | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩))
  · refine ⟨fun i j => ?_, fun i j => by simp [spMat, spMatInt], fun i j => by simp [spMat, spMatInt]⟩
    simp only [spMat, spMatInt]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  · refine ⟨fun i j => ?_, fun i j => by simp [spMat, spMatInt], fun i j => by simp [spMat, spMatInt]⟩
    simp only [spMat, spMatInt, symm_pair_iff a b i j]
    split_ifs <;> simp
  · refine ⟨fun i j => ?_, fun i j => by simp [spMat, spMatInt], fun i j => by simp [spMat, spMatInt]⟩
    have hne : a ≠ b := ne_of_lt hab
    simp only [spMat, spMatInt]
    by_cases h1 : i = a ∧ j = b
    · rcases h1 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
    · by_cases h2 : i = b ∧ j = a
      · rcases h2 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
      · have h3 : ¬ (j = a ∧ i = b) := fun h => h2 ⟨h.2, h.1⟩
        have h4 : ¬ (j = b ∧ i = a) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]
  · refine ⟨fun i j => by simp [spMat, spMatInt], fun i j => ?_, fun i j => ?_⟩
    · simp only [spMat, spMatInt]; by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
    · simp only [spMat, spMatInt]; by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  · refine ⟨fun i j => by simp [spMat, spMatInt], fun i j => ?_, fun i j => ?_⟩
    · simp only [spMat, spMatInt]; by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
    · simp only [spMat, spMatInt]; by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  · refine ⟨fun i j => by simp [spMat, spMatInt], fun i j => ?_, fun i j => ?_⟩
    · simp only [spMat, spMatInt, symm_pair_iff a b i j]
    · simp only [spMat, spMatInt, symm_pair_iff a b i j]
  · refine ⟨fun i j => by simp [spMat, spMatInt], fun i j => ?_, fun i j => ?_⟩
    · simp only [spMat, spMatInt, symm_pair_iff a b i j]
    · simp only [spMat, spMatInt, symm_pair_iff a b i j]

lemma spMatInt_transpose (n : ℕ) (idx : SpIdx n) :
    (spMatInt n idx)ᵀ = spSgn idx • spMatInt n idx := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  rcases idx with (k | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) | ((k | k) | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩)) <;>
    rcases x with i | i <;> rcases y with j | j <;>
    simp only [spMatInt, spSgn]
  all_goals try simp
  · by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  · by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  · simp [symm_pair_iff a b i j]
  · simp [symm_pair_iff a b i j]
  · have hne : a ≠ b := ne_of_lt hab
    by_cases h1 : i = a ∧ j = b
    · rcases h1 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
    · by_cases h2 : i = b ∧ j = a
      · rcases h2 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
      · have h3 : ¬ (j = a ∧ i = b) := fun h => h2 ⟨h.2, h.1⟩
        have h4 : ¬ (j = b ∧ i = a) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]
  · have hne : a ≠ b := ne_of_lt hab
    by_cases h1 : i = a ∧ j = b
    · rcases h1 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
    · by_cases h2 : i = b ∧ j = a
      · rcases h2 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
      · have h3 : ¬ (j = a ∧ i = b) := fun h => h2 ⟨h.2, h.1⟩
        have h4 : ¬ (j = b ∧ i = a) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]
  · by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  · by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  · by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  · by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  · simp [symm_pair_iff a b i j]
  · simp [symm_pair_iff a b i j]
  · simp [symm_pair_iff a b i j]
  · simp [symm_pair_iff a b i j]

lemma spMat_transpose (R : Type) [CommRing R] (n : ℕ) (idx : SpIdx n) :
    (spMat R n idx)ᵀ = (spSgn idx : R) • spMat R n idx := by
  ext x y
  have h := congrFun (congrFun (spMatInt_transpose n idx) x) y
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
  simpa [spMat] using congrArg (Int.cast (R := R)) h

def matDot {ι R : Type} [Fintype ι] [Ring R] (A B : Matrix ι ι R) : R :=
  ∑ x : ι, ∑ y : ι, A x y * B x y

lemma matDot_eq_trace {ι R : Type} [Fintype ι] [CommRing R] (A B : Matrix ι ι R) :
    matDot A B = (Aᵀ * B).trace := by
  simp only [matDot, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma matDot_comm {ι R : Type} [Fintype ι] [CommRing R] (A B : Matrix ι ι R) :
    matDot A B = matDot B A := by
  simp only [matDot, mul_comm]

lemma matDot_add_right {ι R : Type} [Fintype ι] [Ring R] (A B C : Matrix ι ι R) :
    matDot A (B + C) = matDot A B + matDot A C := by
  simp only [matDot, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma matDot_smul_right {ι R : Type} [Fintype ι] [CommRing R] (c : R) (A B : Matrix ι ι R) :
    matDot A (c • B) = c * matDot A B := by
  simp only [matDot, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma matDot_sum_right {ι α R : Type} [Fintype ι] [Ring R] (s : Finset α)
    (A : Matrix ι ι R) (f : α → Matrix ι ι R) :
    matDot A (∑ k ∈ s, f k) = ∑ k ∈ s, matDot A (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [matDot]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, matDot_add_right, ih, Finset.sum_insert ha]

lemma matDot_lie_adjoint {ι R : Type} [Fintype ι] [CommRing R] (Z X Y : Matrix ι ι R) :
    matDot (Z * X - X * Z) Y = matDot X (Zᵀ * Y - Y * Zᵀ) := by
  have hsub : ∀ A B : Matrix ι ι R, (A - B).trace = A.trace - B.trace := fun A B => by
    simp [Matrix.trace, Matrix.diag, Finset.sum_sub_distrib]
  rw [matDot_eq_trace, matDot_eq_trace,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    sub_mul, mul_sub, hsub, hsub,
    Matrix.mul_assoc, Matrix.mul_assoc]
  have h2 : (Zᵀ * (Xᵀ * Y)).trace = (Xᵀ * (Y * Zᵀ)).trace := by
    rw [Matrix.trace_mul_comm Zᵀ (Xᵀ * Y), Matrix.mul_assoc]
  rw [h2]

lemma matDot_spMat_eval {R : Type} [CommRing R] {n : ℕ}
    (idx : SpIdx n) (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    matDot (spMat R n idx) X =
      match idx with
      | .inl (.inl i) => X (.inl i) (.inl i) - X (.inr i) (.inr i)
      | .inl (.inr (.inl p)) =>
          X (.inl p.1.1) (.inl p.1.2) + X (.inl p.1.2) (.inl p.1.1) -
          X (.inr p.1.1) (.inr p.1.2) - X (.inr p.1.2) (.inr p.1.1)
      | .inl (.inr (.inr p)) =>
          X (.inl p.1.1) (.inl p.1.2) - X (.inl p.1.2) (.inl p.1.1) +
          X (.inr p.1.1) (.inr p.1.2) - X (.inr p.1.2) (.inr p.1.1)
      | .inr (.inl (.inl i)) => X (.inl i) (.inr i) + X (.inr i) (.inl i)
      | .inr (.inl (.inr i)) => X (.inl i) (.inr i) - X (.inr i) (.inl i)
      | .inr (.inr (.inl p)) =>
          X (.inl p.1.1) (.inr p.1.2) + X (.inl p.1.2) (.inr p.1.1) +
          X (.inr p.1.1) (.inl p.1.2) + X (.inr p.1.2) (.inl p.1.1)
      | .inr (.inr (.inr p)) =>
          X (.inl p.1.1) (.inr p.1.2) + X (.inl p.1.2) (.inr p.1.1) -
          X (.inr p.1.1) (.inl p.1.2) - X (.inr p.1.2) (.inl p.1.1) := by
  have sum_pair : ∀ (a b : Fin n) (hab : a < b) (f : Fin n → Fin n → R),
      (∑ r : Fin n, ∑ c : Fin n,
        (if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (1 : R) else 0) * f r c) =
      f a b + f b a := by
    intro a b hab f
    have hne : a ≠ b := ne_of_lt hab
    have hstep : ∀ r : Fin n,
        (∑ c : Fin n, (if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (1 : R) else 0) * f r c) =
        (if r = a then f a b else 0) + (if r = b then f b a else 0) := by
      intro r
      by_cases hra : r = a
      · subst hra
        simp [hne, Finset.sum_ite_eq']
      · by_cases hrb : r = b
        · subst hrb
          simp [hne.symm, Finset.sum_ite_eq']
        · simp [hra, hrb]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have sum_pair_neg : ∀ (a b : Fin n) (hab : a < b) (f : Fin n → Fin n → R),
      (∑ r : Fin n, ∑ c : Fin n,
        (if r = a ∧ c = b then (1 : R) else if r = b ∧ c = a then (-1 : R) else 0) * f r c) =
      f a b - f b a := by
    intro a b hab f
    have hne : a ≠ b := ne_of_lt hab
    have hstep : ∀ r : Fin n,
        (∑ c : Fin n,
          (if r = a ∧ c = b then (1 : R) else if r = b ∧ c = a then (-1 : R) else 0) * f r c) =
        (if r = a then f a b else 0) - (if r = b then f b a else 0) := by
      intro r
      by_cases hra : r = a
      · subst hra
        simp [hne, Finset.sum_ite_eq']
      · by_cases hrb : r = b
        · subst hrb
          simp [hne.symm, Finset.sum_ite_eq']
        · simp [hra, hrb]
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have sum_pair_m1 : ∀ (a b : Fin n) (hab : a < b) (f : Fin n → Fin n → R),
      (∑ r : Fin n, ∑ c : Fin n,
        (if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (-1 : R) else 0) * f r c) =
      -(f a b + f b a) := by
    intro a b hab f
    have h := sum_pair a b hab f
    have hmul : ∀ r c : Fin n,
        (if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (-1 : R) else 0) * f r c =
        -((if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (1 : R) else 0) * f r c) := by
      intro r c; split_ifs <;> ring
    simp_rw [hmul, Finset.sum_neg_distrib, h]
  unfold matDot
  simp only [Fintype.sum_sum_type, spMat]
  rcases idx with (i | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) | ((i | i) | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩))
  · simp only [spMatInt, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have h1 : (∑ r : Fin n, ∑ c : Fin n, ((if r = i ∧ c = i then (1 : ℤ) else 0 : ℤ) : R) *
        X (.inl r) (.inl c)) = X (.inl i) (.inl i) := by
      have : ∀ r c : Fin n, ((if r = i ∧ c = i then (1 : ℤ) else 0 : ℤ) : R) =
          if r = i ∧ c = i then (1 : R) else 0 := fun r c => by split_ifs <;> simp
      simp_rw [this]
      simp [ite_and, Finset.sum_ite_eq']
    have h2 : (∑ r : Fin n, ∑ c : Fin n, ((if r = i ∧ c = i then (-1 : ℤ) else 0 : ℤ) : R) *
        X (.inr r) (.inr c)) = -X (.inr i) (.inr i) := by
      have : ∀ r c : Fin n, ((if r = i ∧ c = i then (-1 : ℤ) else 0 : ℤ) : R) =
          if r = i ∧ c = i then (-1 : R) else 0 := fun r c => by split_ifs <;> simp
      simp_rw [this]
      simp [ite_and, Finset.sum_ite_eq']
    rw [h1, h2]; ring
  · simp only [spMatInt, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have h1 : ∀ r c : Fin n,
        ((if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (1 : ℤ) else 0 : ℤ) : R) =
        if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (1 : R) else 0 := fun r c => by split_ifs <;> simp
    have h2 : ∀ r c : Fin n,
        ((if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (-1 : ℤ) else 0 : ℤ) : R) =
        if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (-1 : R) else 0 := fun r c => by split_ifs <;> simp
    simp_rw [h1, h2, sum_pair a b hab, sum_pair_m1 a b hab]; ring
  · simp only [spMatInt, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have h1 : ∀ r c : Fin n,
        ((if r = a ∧ c = b then (1 : ℤ) else if r = b ∧ c = a then (-1 : ℤ) else 0 : ℤ) : R) =
        if r = a ∧ c = b then (1 : R) else if r = b ∧ c = a then (-1 : R) else 0 :=
      fun r c => by split_ifs <;> simp
    simp_rw [h1, sum_pair_neg a b hab]; ring
  · simp only [spMatInt, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have : ∀ r c : Fin n, ((if r = i ∧ c = i then (1 : ℤ) else 0 : ℤ) : R) =
        if r = i ∧ c = i then (1 : R) else 0 := fun r c => by split_ifs <;> simp
    simp_rw [this]
    simp [ite_and, Finset.sum_ite_eq']
  · simp only [spMatInt, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have h1 : ∀ r c : Fin n, ((if r = i ∧ c = i then (1 : ℤ) else 0 : ℤ) : R) =
        if r = i ∧ c = i then (1 : R) else 0 := fun r c => by split_ifs <;> simp
    have h2 : ∀ r c : Fin n, ((if r = i ∧ c = i then (-1 : ℤ) else 0 : ℤ) : R) =
        if r = i ∧ c = i then (-1 : R) else 0 := fun r c => by split_ifs <;> simp
    simp_rw [h1, h2]
    simp [ite_and, Finset.sum_ite_eq', sub_eq_add_neg]
  · simp only [spMatInt, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have h1 : ∀ r c : Fin n,
        ((if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (1 : ℤ) else 0 : ℤ) : R) =
        if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (1 : R) else 0 := fun r c => by split_ifs <;> simp
    simp_rw [h1, sum_pair a b hab]; ring
  · simp only [spMatInt, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have h1 : ∀ r c : Fin n,
        ((if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (1 : ℤ) else 0 : ℤ) : R) =
        if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (1 : R) else 0 := fun r c => by split_ifs <;> simp
    have h2 : ∀ r c : Fin n,
        ((if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (-1 : ℤ) else 0 : ℤ) : R) =
        if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then (-1 : R) else 0 := fun r c => by split_ifs <;> simp
    simp_rw [h1, h2, sum_pair a b hab, sum_pair_m1 a b hab]; ring

lemma matDot_spMat {R : Type} [CommRing R] {n : ℕ} (i j : SpIdx n) :
    matDot (spMat R n i) (spMat R n j) = if i = j then (spWeight i : R) else 0 := by
  rw [matDot_spMat_eval]
  rcases i with i1 | i2 <;> rcases j with j1 | j2
  · rcases i1 with a | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩ <;>
      rcases j1 with c | ⟨⟨c, d⟩, hcd⟩ | ⟨⟨c, d⟩, hcd⟩
    · simp only [spMat, spMatInt, spWeight]
      by_cases h : a = c
      · subst h; simp; norm_num
      · simp [h]
    · simp only [spMat, spMatInt, spWeight]
      have hne : c ≠ d := ne_of_lt hcd
      have h1 : ¬ ((a = c ∧ a = d) ∨ (a = d ∧ a = c)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hne rfl
      simp [h1]
    · simp only [spMat, spMatInt, spWeight]
      have hne : c ≠ d := ne_of_lt hcd
      have h1 : ¬ (a = c ∧ a = d) := fun h => hne (h.1.symm.trans h.2)
      have h2 : ¬ (a = d ∧ a = c) := fun h => hne (h.2.symm.trans h.1)
      simp [h1, h2]
    · simp only [spMat, spMatInt, spWeight]
      have hne : a ≠ b := ne_of_lt hab
      have h1 : ¬ (a = c ∧ b = c) := fun h => hne (h.1.trans h.2.symm)
      have h2 : ¬ (b = c ∧ a = c) := fun h => hne (h.2.trans h.1.symm)
      simp [h1, h2]
    · simp only [spMat, spMatInt, spWeight]
      by_cases heq : (a, b) = (c, d)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp; norm_num
      · have h1 : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact heq rfl; exact lt_asymm hab hcd
        have h2 : ¬ ((b = c ∧ a = d) ∨ (b = d ∧ a = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact lt_asymm hab hcd; exact heq rfl
        have hne_sub : (⟨(a, b), hab⟩ : SpPair n) ≠ ⟨(c, d), hcd⟩ := fun h =>
          heq (congrArg Subtype.val h)
        simp [h1, h2, hne_sub]
    · simp only [spMat, spMatInt, spWeight]
      have hne : c ≠ d := ne_of_lt hcd
      by_cases heq : (a, b) = (c, d)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp [hne, hne.symm]
      · have h1 : ¬ (a = c ∧ b = d) := fun h => heq (Prod.ext h.1 h.2)
        have h2 : ¬ (a = d ∧ b = c) := fun h => lt_asymm hab (h.1 ▸ h.2 ▸ hcd)
        have h3 : ¬ (b = c ∧ a = d) := fun h => lt_asymm hab (h.1 ▸ h.2 ▸ hcd)
        have h4 : ¬ (b = d ∧ a = c) := fun h => heq (Prod.ext h.2 h.1)
        simp [h1, h2, h3, h4]
    · simp only [spMat, spMatInt, spWeight]
      have hne : a ≠ b := ne_of_lt hab
      have h1 : ¬ (a = c ∧ b = c) := fun h => hne (h.1.trans h.2.symm)
      have h2 : ¬ (b = c ∧ a = c) := fun h => hne (h.2.trans h.1.symm)
      simp [h1, h2]
    · simp only [spMat, spMatInt, spWeight]
      by_cases heq : (a, b) = (c, d)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
      · have h1 : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact heq rfl; exact lt_asymm hab hcd
        have h2 : ¬ ((b = c ∧ a = d) ∨ (b = d ∧ a = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact lt_asymm hab hcd; exact heq rfl
        simp [h1, h2]
    · simp only [spMat, spMatInt, spWeight]
      have hne : c ≠ d := ne_of_lt hcd
      by_cases heq : (a, b) = (c, d)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp [hne, hne.symm]; norm_num
      · have h1 : ¬ (a = c ∧ b = d) := fun h => heq (Prod.ext h.1 h.2)
        have h2 : ¬ (a = d ∧ b = c) := fun h => lt_asymm hab (h.1 ▸ h.2 ▸ hcd)
        have h3 : ¬ (b = c ∧ a = d) := fun h => lt_asymm hab (h.1 ▸ h.2 ▸ hcd)
        have h4 : ¬ (b = d ∧ a = c) := fun h => heq (Prod.ext h.2 h.1)
        have hne_sub : (⟨(a, b), hab⟩ : SpPair n) ≠ ⟨(c, d), hcd⟩ := fun h =>
          heq (congrArg Subtype.val h)
        simp [h1, h2, h3, h4, hne_sub]
  · rcases i1 with a | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩ <;>
      rcases j2 with (c | c) | (⟨⟨c, d⟩, hcd⟩ | ⟨⟨c, d⟩, hcd⟩) <;>
      simp [spMat, spMatInt]
  · rcases i2 with (a | a) | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) <;>
      rcases j1 with c | ⟨⟨c, d⟩, hcd⟩ | ⟨⟨c, d⟩, hcd⟩ <;>
      simp [spMat, spMatInt]
  · rcases i2 with (a | a) | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) <;>
      rcases j2 with (c | c) | (⟨⟨c, d⟩, hcd⟩ | ⟨⟨c, d⟩, hcd⟩)
    · simp only [spMat, spMatInt, spWeight]
      by_cases h : a = c
      · subst h; simp; norm_num
      · simp [h]
    · simp only [spMat, spMatInt, spWeight]
      by_cases h : a = c
      · subst h; simp
      · simp [h]
    · simp only [spMat, spMatInt, spWeight]
      have hne : c ≠ d := ne_of_lt hcd
      have h1 : ¬ ((a = c ∧ a = d) ∨ (a = d ∧ a = c)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hne rfl
      simp [h1]
    · simp only [spMat, spMatInt, spWeight]
      have hne : c ≠ d := ne_of_lt hcd
      have h1 : ¬ ((a = c ∧ a = d) ∨ (a = d ∧ a = c)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hne rfl
      simp [h1]
    · simp only [spMat, spMatInt, spWeight]
      by_cases h : a = c
      · subst h; simp
      · simp [h]
    · simp only [spMat, spMatInt, spWeight]
      by_cases h : a = c
      · subst h; simp; norm_num
      · simp [h]
    · simp only [spMat, spMatInt, spWeight]
      have hne : c ≠ d := ne_of_lt hcd
      have h1 : ¬ ((a = c ∧ a = d) ∨ (a = d ∧ a = c)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hne rfl
      simp [h1]
    · simp only [spMat, spMatInt, spWeight]
      have hne : c ≠ d := ne_of_lt hcd
      have h1 : ¬ ((a = c ∧ a = d) ∨ (a = d ∧ a = c)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hne rfl
      simp [h1]
    · simp only [spMat, spMatInt, spWeight]
      have hne : a ≠ b := ne_of_lt hab
      have h1 : ¬ (a = c ∧ b = c) := fun h => hne (h.1.trans h.2.symm)
      have h2 : ¬ (b = c ∧ a = c) := fun h => hne (h.2.trans h.1.symm)
      simp [h1, h2]
    · simp only [spMat, spMatInt, spWeight]
      have hne : a ≠ b := ne_of_lt hab
      have h1 : ¬ (a = c ∧ b = c) := fun h => hne (h.1.trans h.2.symm)
      have h2 : ¬ (b = c ∧ a = c) := fun h => hne (h.2.trans h.1.symm)
      simp [h1, h2]
    · simp only [spMat, spMatInt, spWeight]
      by_cases heq : (a, b) = (c, d)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp; norm_num
      · have h1 : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact heq rfl; exact lt_asymm hab hcd
        have h2 : ¬ ((b = c ∧ a = d) ∨ (b = d ∧ a = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact lt_asymm hab hcd; exact heq rfl
        have hne_sub : (⟨(a, b), hab⟩ : SpPair n) ≠ ⟨(c, d), hcd⟩ := fun h =>
          heq (congrArg Subtype.val h)
        simp [h1, h2, hne_sub]
    · simp only [spMat, spMatInt, spWeight]
      by_cases heq : (a, b) = (c, d)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
      · have h1 : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact heq rfl; exact lt_asymm hab hcd
        have h2 : ¬ ((b = c ∧ a = d) ∨ (b = d ∧ a = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact lt_asymm hab hcd; exact heq rfl
        simp [h1, h2]
    · simp only [spMat, spMatInt, spWeight]
      have hne : a ≠ b := ne_of_lt hab
      have h1 : ¬ (a = c ∧ b = c) := fun h => hne (h.1.trans h.2.symm)
      have h2 : ¬ (b = c ∧ a = c) := fun h => hne (h.2.trans h.1.symm)
      simp [h1, h2]
    · simp only [spMat, spMatInt, spWeight]
      have hne : a ≠ b := ne_of_lt hab
      have h1 : ¬ (a = c ∧ b = c) := fun h => hne (h.1.trans h.2.symm)
      have h2 : ¬ (b = c ∧ a = c) := fun h => hne (h.2.trans h.1.symm)
      simp [h1, h2]
    · simp only [spMat, spMatInt, spWeight]
      by_cases heq : (a, b) = (c, d)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
      · have h1 : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact heq rfl; exact lt_asymm hab hcd
        have h2 : ¬ ((b = c ∧ a = d) ∨ (b = d ∧ a = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact lt_asymm hab hcd; exact heq rfl
        simp [h1, h2]
    · simp only [spMat, spMatInt, spWeight]
      by_cases heq : (a, b) = (c, d)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp; norm_num
      · have h1 : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact heq rfl; exact lt_asymm hab hcd
        have h2 : ¬ ((b = c ∧ a = d) ∨ (b = d ∧ a = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact lt_asymm hab hcd; exact heq rfl
        have hne_sub : (⟨(a, b), hab⟩ : SpPair n) ≠ ⟨(c, d), hcd⟩ := fun h =>
          heq (congrArg Subtype.val h)
        simp [h1, h2, hne_sub]

def spElem (R : Type) [CommRing R] (n : ℕ) (idx : SpIdx n) :
    LieAlgebra.Symplectic.sp (Fin n) R :=
  ⟨spMat R n idx, spMat_mem_sp R n idx⟩

noncomputable def spCoord (R : Type) [Field R] [CharZero R] (n : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin n) R) (idx : SpIdx n) : R :=
  matDot (spMat R n idx) X.1 / (spWeight idx : R)

private lemma sum_spPair_single {n : ℕ} {R : Type} [AddCommMonoid R]
    (a b : Fin n) (hab : a < b) (f : SpPair n → R) :
    (∑ p : SpPair n, if (a = p.1.1 ∧ b = p.1.2) ∨ (a = p.1.2 ∧ b = p.1.1) then f p else 0) =
    f ⟨(a, b), hab⟩ := by
  rw [Finset.sum_eq_single ⟨(a, b), hab⟩]
  · simp
  · intro p _ hp
    have h : ¬ ((a = p.1.1 ∧ b = p.1.2) ∨ (a = p.1.2 ∧ b = p.1.1)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hp (Subtype.ext (Prod.ext h1.symm h2.symm))
      · exact lt_asymm hab (h1 ▸ h2 ▸ p.2)
    simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_spPair_single_rev {n : ℕ} {R : Type} [AddCommMonoid R]
    (a b : Fin n) (hba : b < a) (f : SpPair n → R) :
    (∑ p : SpPair n, if (a = p.1.1 ∧ b = p.1.2) ∨ (a = p.1.2 ∧ b = p.1.1) then f p else 0) =
    f ⟨(b, a), hba⟩ := by
  have heq : ∀ p : SpPair n,
      ((a = p.1.1 ∧ b = p.1.2) ∨ (a = p.1.2 ∧ b = p.1.1)) ↔
      ((b = p.1.1 ∧ a = p.1.2) ∨ (b = p.1.2 ∧ a = p.1.1)) := fun _ => by tauto
  simp_rw [heq]
  exact sum_spPair_single b a hba f

private lemma sum_spPair_zero_of_eq {n : ℕ} {R : Type} [AddCommMonoid R]
    (a : Fin n) (f : SpPair n → R) :
    (∑ p : SpPair n, if (a = p.1.1 ∧ a = p.1.2) ∨ (a = p.1.2 ∧ a = p.1.1) then f p else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  have h : ¬ ((a = p.1.1 ∧ a = p.1.2) ∨ (a = p.1.2 ∧ a = p.1.1)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ne_of_lt p.2 (h1.symm.trans h2)
    · exact ne_of_lt p.2 (h2.symm.trans h1)
  simp [h]

lemma sum_spCoord_smul (R : Type) [Field R] [CharZero R] (n : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin n) R) :
    ∑ idx : SpIdx n, spCoord R n X idx • spElem R n idx = X := by
  have hmem := (mem_sp_iff X.1).mp X.2
  rcases hmem with ⟨hD, hB, hC⟩
  apply Subtype.ext
  ext x y
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, spElem]
  simp only [Fintype.sum_sum_type, spCoord, spMat, spWeight, matDot_spMat_eval, Nat.cast_ofNat]
  have h2 : (2 : R) ≠ 0 := by norm_num
  have h4 : (4 : R) ≠ 0 := by norm_num
  rcases x with i | i <;> rcases y with j | j
  · simp only [spMatInt, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    have hdiag : (∑ k : Fin n,
        (X.1 (.inl k) (.inl k) - X.1 (.inr k) (.inr k)) / (2 : R) *
          ((if i = k ∧ j = k then (1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then X.1 (.inl i) (.inl j) else 0 := by
      have : ∀ k : Fin n,
          (X.1 (.inl k) (.inl k) - X.1 (.inr k) (.inr k)) / (2 : R) *
            ((if i = k ∧ j = k then (1 : ℤ) else 0 : ℤ) : R) =
          if k = i then (if i = j then X.1 (.inl i) (.inl j) else 0) else 0 := by
        intro k
        by_cases hk : k = i
        · subst hk
          by_cases hij : k = j
          · subst hij
            simp only [and_self, ↓reduceIte, Int.cast_one, mul_one, hD k k]
            field_simp; ring
          · simp [hij, Ne.symm hij]
        · simp [hk, Ne.symm hk]
      simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hsym : (∑ p : SpPair n,
        (X.1 (.inl p.1.1) (.inl p.1.2) + X.1 (.inl p.1.2) (.inl p.1.1) -
          X.1 (.inr p.1.1) (.inr p.1.2) - X.1 (.inr p.1.2) (.inr p.1.1)) / (4 : R) *
          ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then 0 else (X.1 (.inl i) (.inl j) + X.1 (.inl j) (.inl i)) / 2 := by
      have hterm : ∀ p : SpPair n,
          (X.1 (.inl p.1.1) (.inl p.1.2) + X.1 (.inl p.1.2) (.inl p.1.1) -
            X.1 (.inr p.1.1) (.inr p.1.2) - X.1 (.inr p.1.2) (.inr p.1.1)) / (4 : R) *
            ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (1 : ℤ) else 0 : ℤ) : R) =
          if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then
            (X.1 (.inl p.1.1) (.inl p.1.2) + X.1 (.inl p.1.2) (.inl p.1.1)) / 2 else 0 := by
        intro p
        split_ifs
        · rw [hD p.1.2 p.1.1, hD p.1.1 p.1.2]; push_cast; field_simp; ring
        · simp
      simp_rw [hterm]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [if_neg (ne_of_lt hij), sum_spPair_single i j hij]
      · rw [if_pos rfl, sum_spPair_zero_of_eq]
      · rw [if_neg (ne_of_gt hji), sum_spPair_single_rev i j hji]; ring
    have hskew : (∑ p : SpPair n,
        (X.1 (.inl p.1.1) (.inl p.1.2) - X.1 (.inl p.1.2) (.inl p.1.1) +
          X.1 (.inr p.1.1) (.inr p.1.2) - X.1 (.inr p.1.2) (.inr p.1.1)) / (4 : R) *
          ((if i = p.1.1 ∧ j = p.1.2 then (1 : ℤ) else if i = p.1.2 ∧ j = p.1.1 then -1 else 0 : ℤ) : R)) =
        if i = j then 0 else (X.1 (.inl i) (.inl j) - X.1 (.inl j) (.inl i)) / 2 := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [if_neg (ne_of_lt hij), Finset.sum_eq_single ⟨(i, j), hij⟩]
        · simp only [and_self, ↓reduceIte, Int.cast_one, mul_one, hD j i, hD i j]
          field_simp; ring
        · intro p _ hp
          have h1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun h => hp (Subtype.ext (Prod.ext h.1.symm h.2.symm))
          have h2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun h => lt_asymm hij (h.1 ▸ h.2 ▸ p.2)
          simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_pos rfl]
        apply Finset.sum_eq_zero; intro p _
        have h1 : ¬ (i = p.1.1 ∧ i = p.1.2) := fun h => ne_of_lt p.2 (h.1.symm.trans h.2)
        have h2 : ¬ (i = p.1.2 ∧ i = p.1.1) := fun h => ne_of_lt p.2 (h.2.symm.trans h.1)
        simp [h1, h2]
      · rw [if_neg (ne_of_gt hji), Finset.sum_eq_single ⟨(j, i), hji⟩]
        · have hne : i ≠ j := ne_of_gt hji
          have h1 : ¬ (i = j ∧ j = i) := fun h => hne h.1
          simp only [h1, ↓reduceIte, and_self, Int.cast_neg, Int.cast_one, hD i j, hD j i]
          field_simp; ring
        · intro p _ hp
          have h1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun h => lt_asymm hji (h.1 ▸ h.2 ▸ p.2)
          have h2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun h => hp (Subtype.ext (Prod.ext h.2.symm h.1.symm))
          simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag, hsym, hskew]
    by_cases hij : i = j <;> simp [hij]
    ring
  · simp only [spMatInt, Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_add]
    have hdiag1 : (∑ k : Fin n,
        (X.1 (.inl k) (.inr k) + X.1 (.inr k) (.inl k)) / (2 : R) *
          ((if i = k ∧ j = k then (1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then (X.1 (.inl i) (.inr j) + X.1 (.inr i) (.inl j)) / 2 else 0 := by
      have : ∀ k : Fin n,
          (X.1 (.inl k) (.inr k) + X.1 (.inr k) (.inl k)) / (2 : R) *
            ((if i = k ∧ j = k then (1 : ℤ) else 0 : ℤ) : R) =
          if k = i then (if i = j then (X.1 (.inl i) (.inr j) + X.1 (.inr i) (.inl j)) / 2 else 0) else 0 := by
        intro k
        by_cases hk : k = i
        · subst hk; by_cases hij : k = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp [hk, Ne.symm hk]
      simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hdiag2 : (∑ k : Fin n,
        (X.1 (.inl k) (.inr k) - X.1 (.inr k) (.inl k)) / (2 : R) *
          ((if i = k ∧ j = k then (1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then (X.1 (.inl i) (.inr j) - X.1 (.inr i) (.inl j)) / 2 else 0 := by
      have : ∀ k : Fin n,
          (X.1 (.inl k) (.inr k) - X.1 (.inr k) (.inl k)) / (2 : R) *
            ((if i = k ∧ j = k then (1 : ℤ) else 0 : ℤ) : R) =
          if k = i then (if i = j then (X.1 (.inl i) (.inr j) - X.1 (.inr i) (.inl j)) / 2 else 0) else 0 := by
        intro k
        by_cases hk : k = i
        · subst hk; by_cases hij : k = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp [hk, Ne.symm hk]
      simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hoff1 : (∑ p : SpPair n,
        (X.1 (.inl p.1.1) (.inr p.1.2) + X.1 (.inl p.1.2) (.inr p.1.1) +
          X.1 (.inr p.1.1) (.inl p.1.2) + X.1 (.inr p.1.2) (.inl p.1.1)) / (4 : R) *
          ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then 0 else (X.1 (.inl i) (.inr j) + X.1 (.inr i) (.inl j)) / 2 := by
      have hterm : ∀ p : SpPair n,
          (X.1 (.inl p.1.1) (.inr p.1.2) + X.1 (.inl p.1.2) (.inr p.1.1) +
            X.1 (.inr p.1.1) (.inl p.1.2) + X.1 (.inr p.1.2) (.inl p.1.1)) / (4 : R) *
            ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (1 : ℤ) else 0 : ℤ) : R) =
          if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then
            (X.1 (.inl p.1.1) (.inr p.1.2) + X.1 (.inr p.1.1) (.inl p.1.2)) / 2 else 0 := by
        intro p
        split_ifs
        · rw [hB p.1.1 p.1.2, hC p.1.1 p.1.2]; push_cast; field_simp; ring
        · simp
      simp_rw [hterm]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [if_neg (ne_of_lt hij), sum_spPair_single i j hij]
      · rw [if_pos rfl, sum_spPair_zero_of_eq]
      · rw [if_neg (ne_of_gt hji), sum_spPair_single_rev i j hji, hB i j, hC i j]
    have hoff2 : (∑ p : SpPair n,
        (X.1 (.inl p.1.1) (.inr p.1.2) + X.1 (.inl p.1.2) (.inr p.1.1) -
          X.1 (.inr p.1.1) (.inl p.1.2) - X.1 (.inr p.1.2) (.inl p.1.1)) / (4 : R) *
          ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then 0 else (X.1 (.inl i) (.inr j) - X.1 (.inr i) (.inl j)) / 2 := by
      have hterm : ∀ p : SpPair n,
          (X.1 (.inl p.1.1) (.inr p.1.2) + X.1 (.inl p.1.2) (.inr p.1.1) -
            X.1 (.inr p.1.1) (.inl p.1.2) - X.1 (.inr p.1.2) (.inl p.1.1)) / (4 : R) *
            ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (1 : ℤ) else 0 : ℤ) : R) =
          if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then
            (X.1 (.inl p.1.1) (.inr p.1.2) - X.1 (.inr p.1.1) (.inl p.1.2)) / 2 else 0 := by
        intro p
        split_ifs
        · rw [hB p.1.1 p.1.2, hC p.1.1 p.1.2]; push_cast; field_simp; ring
        · simp
      simp_rw [hterm]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [if_neg (ne_of_lt hij), sum_spPair_single i j hij]
      · rw [if_pos rfl, sum_spPair_zero_of_eq]
      · rw [if_neg (ne_of_gt hji), sum_spPair_single_rev i j hji, hB i j, hC i j]
    rw [hdiag1, hdiag2, hoff1, hoff2]
    by_cases hij : i = j <;> simp [hij] <;> ring
  · simp only [spMatInt, Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_add]
    have hdiag1 : (∑ k : Fin n,
        (X.1 (.inl k) (.inr k) + X.1 (.inr k) (.inl k)) / (2 : R) *
          ((if i = k ∧ j = k then (1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then (X.1 (.inl i) (.inr j) + X.1 (.inr i) (.inl j)) / 2 else 0 := by
      have : ∀ k : Fin n,
          (X.1 (.inl k) (.inr k) + X.1 (.inr k) (.inl k)) / (2 : R) *
            ((if i = k ∧ j = k then (1 : ℤ) else 0 : ℤ) : R) =
          if k = i then (if i = j then (X.1 (.inl i) (.inr j) + X.1 (.inr i) (.inl j)) / 2 else 0) else 0 := by
        intro k
        by_cases hk : k = i
        · subst hk; by_cases hij : k = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp [hk, Ne.symm hk]
      simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hdiag2 : (∑ k : Fin n,
        (X.1 (.inl k) (.inr k) - X.1 (.inr k) (.inl k)) / (2 : R) *
          ((if i = k ∧ j = k then (-1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then -(X.1 (.inl i) (.inr j) - X.1 (.inr i) (.inl j)) / 2 else 0 := by
      have : ∀ k : Fin n,
          (X.1 (.inl k) (.inr k) - X.1 (.inr k) (.inl k)) / (2 : R) *
            ((if i = k ∧ j = k then (-1 : ℤ) else 0 : ℤ) : R) =
          if k = i then (if i = j then -(X.1 (.inl i) (.inr j) - X.1 (.inr i) (.inl j)) / 2 else 0) else 0 := by
        intro k
        by_cases hk : k = i
        · subst hk; by_cases hij : k = j
          · subst hij; simp; ring
          · simp [hij, Ne.symm hij]
        · simp [hk, Ne.symm hk]
      simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hoff1 : (∑ p : SpPair n,
        (X.1 (.inl p.1.1) (.inr p.1.2) + X.1 (.inl p.1.2) (.inr p.1.1) +
          X.1 (.inr p.1.1) (.inl p.1.2) + X.1 (.inr p.1.2) (.inl p.1.1)) / (4 : R) *
          ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then 0 else (X.1 (.inl i) (.inr j) + X.1 (.inr i) (.inl j)) / 2 := by
      have hterm : ∀ p : SpPair n,
          (X.1 (.inl p.1.1) (.inr p.1.2) + X.1 (.inl p.1.2) (.inr p.1.1) +
            X.1 (.inr p.1.1) (.inl p.1.2) + X.1 (.inr p.1.2) (.inl p.1.1)) / (4 : R) *
            ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (1 : ℤ) else 0 : ℤ) : R) =
          if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then
            (X.1 (.inl p.1.1) (.inr p.1.2) + X.1 (.inr p.1.1) (.inl p.1.2)) / 2 else 0 := by
        intro p
        split_ifs
        · rw [hB p.1.1 p.1.2, hC p.1.1 p.1.2]; push_cast; field_simp; ring
        · simp
      simp_rw [hterm]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [if_neg (ne_of_lt hij), sum_spPair_single i j hij]
      · rw [if_pos rfl, sum_spPair_zero_of_eq]
      · rw [if_neg (ne_of_gt hji), sum_spPair_single_rev i j hji, hB i j, hC i j]
    have hoff2 : (∑ p : SpPair n,
        (X.1 (.inl p.1.1) (.inr p.1.2) + X.1 (.inl p.1.2) (.inr p.1.1) -
          X.1 (.inr p.1.1) (.inl p.1.2) - X.1 (.inr p.1.2) (.inl p.1.1)) / (4 : R) *
          ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (-1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then 0 else -(X.1 (.inl i) (.inr j) - X.1 (.inr i) (.inl j)) / 2 := by
      have hterm : ∀ p : SpPair n,
          (X.1 (.inl p.1.1) (.inr p.1.2) + X.1 (.inl p.1.2) (.inr p.1.1) -
            X.1 (.inr p.1.1) (.inl p.1.2) - X.1 (.inr p.1.2) (.inl p.1.1)) / (4 : R) *
            ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (-1 : ℤ) else 0 : ℤ) : R) =
          if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then
            -(X.1 (.inl p.1.1) (.inr p.1.2) - X.1 (.inr p.1.1) (.inl p.1.2)) / 2 else 0 := by
        intro p
        split_ifs
        · rw [hB p.1.1 p.1.2, hC p.1.1 p.1.2]; push_cast; field_simp; ring
        · simp
      simp_rw [hterm]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [if_neg (ne_of_lt hij), sum_spPair_single i j hij]
      · rw [if_pos rfl, sum_spPair_zero_of_eq]
      · rw [if_neg (ne_of_gt hji), sum_spPair_single_rev i j hji, hB i j, hC i j]
    rw [hdiag1, hdiag2, hoff1, hoff2]
    by_cases hij : i = j <;> simp [hij] <;> ring
  · simp only [spMatInt, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    have hdiag : (∑ k : Fin n,
        (X.1 (.inl k) (.inl k) - X.1 (.inr k) (.inr k)) / (2 : R) *
          ((if i = k ∧ j = k then (-1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then X.1 (.inr i) (.inr j) else 0 := by
      have : ∀ k : Fin n,
          (X.1 (.inl k) (.inl k) - X.1 (.inr k) (.inr k)) / (2 : R) *
            ((if i = k ∧ j = k then (-1 : ℤ) else 0 : ℤ) : R) =
          if k = i then (if i = j then X.1 (.inr i) (.inr j) else 0) else 0 := by
        intro k
        by_cases hk : k = i
        · subst hk; by_cases hij : k = j
          · subst hij
            simp only [and_self, ↓reduceIte, Int.cast_neg, Int.cast_one, hD k k]
            field_simp; ring
          · simp [hij, Ne.symm hij]
        · simp [hk, Ne.symm hk]
      simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hsym : (∑ p : SpPair n,
        (X.1 (.inl p.1.1) (.inl p.1.2) + X.1 (.inl p.1.2) (.inl p.1.1) -
          X.1 (.inr p.1.1) (.inr p.1.2) - X.1 (.inr p.1.2) (.inr p.1.1)) / (4 : R) *
          ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (-1 : ℤ) else 0 : ℤ) : R)) =
        if i = j then 0 else (X.1 (.inr i) (.inr j) + X.1 (.inr j) (.inr i)) / 2 := by
      have hterm : ∀ p : SpPair n,
          (X.1 (.inl p.1.1) (.inl p.1.2) + X.1 (.inl p.1.2) (.inl p.1.1) -
            X.1 (.inr p.1.1) (.inr p.1.2) - X.1 (.inr p.1.2) (.inr p.1.1)) / (4 : R) *
            ((if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then (-1 : ℤ) else 0 : ℤ) : R) =
          if (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1) then
            (X.1 (.inr p.1.1) (.inr p.1.2) + X.1 (.inr p.1.2) (.inr p.1.1)) / 2 else 0 := by
        intro p
        split_ifs
        · rw [hD p.1.2 p.1.1, hD p.1.1 p.1.2]; push_cast; field_simp; ring
        · simp
      simp_rw [hterm]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [if_neg (ne_of_lt hij), sum_spPair_single i j hij]
      · rw [if_pos rfl, sum_spPair_zero_of_eq]
      · rw [if_neg (ne_of_gt hji), sum_spPair_single_rev i j hji]; ring
    have hskew : (∑ p : SpPair n,
        (X.1 (.inl p.1.1) (.inl p.1.2) - X.1 (.inl p.1.2) (.inl p.1.1) +
          X.1 (.inr p.1.1) (.inr p.1.2) - X.1 (.inr p.1.2) (.inr p.1.1)) / (4 : R) *
          ((if i = p.1.1 ∧ j = p.1.2 then (1 : ℤ) else if i = p.1.2 ∧ j = p.1.1 then -1 else 0 : ℤ) : R)) =
        if i = j then 0 else (X.1 (.inr i) (.inr j) - X.1 (.inr j) (.inr i)) / 2 := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [if_neg (ne_of_lt hij), Finset.sum_eq_single ⟨(i, j), hij⟩]
        · simp only [and_self, ↓reduceIte, Int.cast_one, mul_one, hD j i, hD i j]
          field_simp; ring
        · intro p _ hp
          have h1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun h => hp (Subtype.ext (Prod.ext h.1.symm h.2.symm))
          have h2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun h => lt_asymm hij (h.1 ▸ h.2 ▸ p.2)
          simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_pos rfl]
        apply Finset.sum_eq_zero; intro p _
        have h1 : ¬ (i = p.1.1 ∧ i = p.1.2) := fun h => ne_of_lt p.2 (h.1.symm.trans h.2)
        have h2 : ¬ (i = p.1.2 ∧ i = p.1.1) := fun h => ne_of_lt p.2 (h.2.symm.trans h.1)
        simp [h1, h2]
      · rw [if_neg (ne_of_gt hji), Finset.sum_eq_single ⟨(j, i), hji⟩]
        · have hne : i ≠ j := ne_of_gt hji
          have h1 : ¬ (i = j ∧ j = i) := fun h => hne h.1
          simp only [h1, ↓reduceIte, and_self, Int.cast_neg, Int.cast_one, hD i j, hD j i]
          field_simp; ring
        · intro p _ hp
          have h1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun h => lt_asymm hji (h.1 ▸ h.2 ▸ p.2)
          have h2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun h => hp (Subtype.ext (Prod.ext h.2.symm h.1.symm))
          simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag, hsym, hskew]
    by_cases hij : i = j <;> simp [hij]
    ring

lemma linearIndependent_spElem (R : Type) [Field R] [CharZero R] (n : ℕ) :
    LinearIndependent R (spElem R n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  have hval : (∑ i : SpIdx n, c i • spMat R n i) = 0 := by
    have := congrArg Subtype.val hc
    simpa [spElem] using this
  have hdot := congrArg (matDot (spMat R n i₀)) hval
  rw [matDot_sum_right] at hdot
  have hzero : matDot (spMat R n i₀) (0 : Matrix _ _ R) = 0 := by simp [matDot]
  rw [hzero] at hdot
  have hterm : ∀ i : SpIdx n,
      matDot (spMat R n i₀) (c i • spMat R n i) = if i = i₀ then c i₀ * (spWeight i₀ : R) else 0 := by
    intro i
    rw [matDot_smul_right, matDot_spMat]
    by_cases h : i = i₀
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hdot
  have hw : (spWeight i₀ : R) ≠ 0 := Nat.cast_ne_zero.mpr (spWeight_pos i₀).ne'
  exact (mul_eq_zero.mp hdot).resolve_right hw

noncomputable def spBasisIdx (R : Type) [Field R] [CharZero R] (n : ℕ) :
    Module.Basis (SpIdx n) R (LieAlgebra.Symplectic.sp (Fin n) R) :=
  Module.Basis.mk (linearIndependent_spElem R n) (by
    intro X _
    rw [← sum_spCoord_smul R n X]
    exact Submodule.sum_mem _ fun idx _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩))

lemma spBasisIdx_apply (R : Type) [Field R] [CharZero R] (n : ℕ) (idx : SpIdx n) :
    spBasisIdx R n idx = spElem R n idx := by
  simp [spBasisIdx]

lemma spBasisIdx_repr (R : Type) [Field R] [CharZero R] (n : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin n) R) (idx : SpIdx n) :
    (spBasisIdx R n).repr X idx = spCoord R n X idx := by
  have h := sum_spCoord_smul R n X
  have h2 := congrArg (fun Y => (spBasisIdx R n).repr Y idx) h
  rw [map_sum, Finsupp.finsetSum_apply] at h2
  have hterm : ∀ j : SpIdx n,
      (spBasisIdx R n).repr (spCoord R n X j • spElem R n j) idx =
      if j = idx then spCoord R n X idx else 0 := by
    intro j
    rw [← spBasisIdx_apply, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    by_cases hj : j = idx
    · subst hj; simp
    · simp [hj]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  exact h2.symm

def spDim (n : ℕ) : ℕ := Fintype.card (SpIdx n)

noncomputable def spEquiv (n : ℕ) : SpIdx n ≃ Fin (spDim n) :=
  Fintype.equivFin (SpIdx n)

noncomputable def spBasis (R : Type) [Field R] [CharZero R] (n : ℕ) :
    Module.Basis (Fin (spDim n)) R (LieAlgebra.Symplectic.sp (Fin n) R) :=
  (spBasisIdx R n).reindex (spEquiv n)

lemma spBasis_apply (R : Type) [Field R] [CharZero R] (n : ℕ)
    (i : Fin (spDim n)) :
    spBasis R n i = spElem R n ((spEquiv n).symm i) := by
  simp [spBasis, spBasisIdx_apply]

lemma spBasis_repr (R : Type) [Field R] [CharZero R] (n : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin n) R) (k : Fin (spDim n)) :
    (spBasis R n).repr X k = spCoord R n X ((spEquiv n).symm k) := by
  simp [spBasis, spBasisIdx_repr]

lemma spBasis_sc_ratCast (K : Type) [Field K] [CharZero K] (n : ℕ)
    (i j k : Fin (spDim n)) :
    (spBasis K n).repr ⁅spBasis K n i, spBasis K n j⁆ k =
      (((spBasis ℚ n).repr ⁅spBasis ℚ n i, spBasis ℚ n j⁆ k : ℚ) : K) := by
  let a := (spEquiv n).symm i
  let b := (spEquiv n).symm j
  let c := (spEquiv n).symm k
  rw [spBasis_repr, spBasis_repr]
  simp only [spBasis_apply, spCoord, LieSubalgebra.coe_bracket, Ring.lie_def, spElem]
  rw [Rat.cast_div, Rat.cast_natCast]
  congr 1
  simp only [matDot, Matrix.sub_apply, Matrix.mul_apply, spMat]
  push_cast
  rfl

lemma spBasis_sc_adjoint (n : ℕ) (r i j : Fin (spDim n)) :
    (spWeight ((spEquiv n).symm j) : ℚ) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ j =
      (spSgn ((spEquiv n).symm r) : ℚ) * (spWeight ((spEquiv n).symm i) : ℚ) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n j⁆ i := by
  let a := (spEquiv n).symm r
  let b := (spEquiv n).symm i
  let c := (spEquiv n).symm j
  rw [spBasis_repr, spBasis_repr]
  simp only [spBasis_apply, spCoord, LieSubalgebra.coe_bracket, Ring.lie_def, spElem]
  have hwc : (spWeight c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (spWeight_pos c).ne'
  have hwb : (spWeight b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (spWeight_pos b).ne'
  have hmul1 : (spWeight c : ℚ) *
      (matDot (spMat ℚ n c) (spMat ℚ n a * spMat ℚ n b - spMat ℚ n b * spMat ℚ n a) /
        (spWeight c : ℚ)) =
      matDot (spMat ℚ n a * spMat ℚ n b - spMat ℚ n b * spMat ℚ n a) (spMat ℚ n c) := by
    rw [mul_div_cancel₀ _ hwc, matDot_comm]
  have hmul2 : (spSgn a : ℚ) * (spWeight b : ℚ) *
      (matDot (spMat ℚ n b) (spMat ℚ n a * spMat ℚ n c - spMat ℚ n c * spMat ℚ n a) /
        (spWeight b : ℚ)) =
      matDot (spMat ℚ n b)
        ((spMat ℚ n a)ᵀ * spMat ℚ n c - spMat ℚ n c * (spMat ℚ n a)ᵀ) := by
    rw [mul_assoc, mul_div_cancel₀ _ hwb, spMat_transpose ℚ n a,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, matDot_smul_right]
  rw [hmul1, hmul2]
  exact matDot_lie_adjoint (spMat ℚ n a) (spMat ℚ n b) (spMat ℚ n c)

end SpBasis


section SpExtras

lemma matDot_transpose {ι R : Type} [Fintype ι] [CommRing R] (A B : Matrix ι ι R) :
    matDot Aᵀ Bᵀ = matDot A B := by
  simp only [matDot, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma spBasis_sc_sgn (n : ℕ) (r i k : Fin (spDim n)) :
    (spSgn ((spEquiv n).symm k) : ℚ) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k =
      -((spSgn ((spEquiv n).symm r) : ℚ) * (spSgn ((spEquiv n).symm i) : ℚ)) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k := by
  let a := (spEquiv n).symm r
  let b := (spEquiv n).symm i
  let c := (spEquiv n).symm k
  rw [spBasis_repr]
  simp only [spBasis_apply, spCoord, LieSubalgebra.coe_bracket, Ring.lie_def, spElem]
  have hbracketT :
      (spMat ℚ n a * spMat ℚ n b - spMat ℚ n b * spMat ℚ n a)ᵀ =
      -((spSgn a : ℚ) * (spSgn b : ℚ)) •
        (spMat ℚ n a * spMat ℚ n b - spMat ℚ n b * spMat ℚ n a) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      spMat_transpose ℚ n a, spMat_transpose ℚ n b,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_comm (spSgn b : ℚ) (spSgn a : ℚ), ← smul_sub,
      neg_smul, ← smul_neg, neg_sub]
  have hdot : (spSgn c : ℚ) *
      matDot (spMat ℚ n c) (spMat ℚ n a * spMat ℚ n b - spMat ℚ n b * spMat ℚ n a) =
      -((spSgn a : ℚ) * (spSgn b : ℚ)) *
      matDot (spMat ℚ n c) (spMat ℚ n a * spMat ℚ n b - spMat ℚ n b * spMat ℚ n a) := by
    calc (spSgn c : ℚ) *
          matDot (spMat ℚ n c) (spMat ℚ n a * spMat ℚ n b - spMat ℚ n b * spMat ℚ n a)
        = matDot (spMat ℚ n c)ᵀ (spMat ℚ n a * spMat ℚ n b - spMat ℚ n b * spMat ℚ n a) := by
          rw [spMat_transpose ℚ n c,
            matDot_comm (spMat ℚ n c), matDot_comm ((spSgn c : ℚ) • spMat ℚ n c),
            matDot_smul_right]
      _ = matDot (spMat ℚ n c)ᵀᵀ (spMat ℚ n a * spMat ℚ n b - spMat ℚ n b * spMat ℚ n a)ᵀ := by
          rw [matDot_transpose]
      _ = matDot (spMat ℚ n c) (spMat ℚ n a * spMat ℚ n b - spMat ℚ n b * spMat ℚ n a)ᵀ := by
          rw [Matrix.transpose_transpose]
      _ = -((spSgn a : ℚ) * (spSgn b : ℚ)) *
          matDot (spMat ℚ n c) (spMat ℚ n a * spMat ℚ n b - spMat ℚ n b * spMat ℚ n a) := by
          rw [hbracketT, matDot_smul_right]
  have hwc : (spWeight c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (spWeight_pos c).ne'
  rw [← mul_div_assoc, ← mul_div_assoc, hdot]

lemma spBasis_sc_self_zero (n : ℕ) (r i : Fin (spDim n)) :
    (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ i = 0 := by
  have hsgn_r : (spSgn ((spEquiv n).symm r) : ℚ) = 1 ∨ (spSgn ((spEquiv n).symm r) : ℚ) = -1 := by
    have hsq : ((spSgn ((spEquiv n).symm r) : ℚ)) ^ 2 = 1 := by exact_mod_cast spSgn_sq _
    exact sq_eq_one_iff.mp hsq
  rcases hsgn_r with hr | hr
  · have h := spBasis_sc_sgn n r i i
    rw [hr, one_mul] at h
    have hne : (spSgn ((spEquiv n).symm i) : ℚ) ≠ 0 := by
      have hsq : ((spSgn ((spEquiv n).symm i) : ℚ)) ^ 2 = 1 := by exact_mod_cast spSgn_sq _
      intro h0; rw [h0] at hsq; norm_num at hsq
    have h2 : (2 : ℚ) * (spSgn ((spEquiv n).symm i) : ℚ) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ i = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hne)
  · have h := spBasis_sc_adjoint n r i i
    rw [hr] at h
    have hw : (spWeight ((spEquiv n).symm i) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (spWeight_pos _).ne'
    have h2 : (2 : ℚ) * (spWeight ((spEquiv n).symm i) : ℚ) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ i = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hw)

lemma spBasis_sc_casimir_skew (n : ℕ) (r i k : Fin (spDim n)) :
    ((spSgn ((spEquiv n).symm i) : ℚ) / (spWeight ((spEquiv n).symm i) : ℚ)) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k +
      ((spSgn ((spEquiv n).symm k) : ℚ) / (spWeight ((spEquiv n).symm k) : ℚ)) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n k⁆ i = 0 := by
  have hadj := spBasis_sc_adjoint n r i k
  have hsgn := spBasis_sc_sgn n r i k
  have hwi : (spWeight ((spEquiv n).symm i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (spWeight_pos _).ne'
  have hwk : (spWeight ((spEquiv n).symm k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (spWeight_pos _).ne'
  have hsr2 : (spSgn ((spEquiv n).symm r) : ℚ) * (spSgn ((spEquiv n).symm r) : ℚ) = 1 := by
    exact_mod_cast spSgn_mul_self _
  have hsk2 : (spSgn ((spEquiv n).symm k) : ℚ) * (spSgn ((spEquiv n).symm k) : ℚ) = 1 := by
    exact_mod_cast spSgn_mul_self _
  field_simp
  -- Goal: sgn i * sc r i k * w k + sgn k * sc r k i * w i = 0
  have h1 : (spSgn ((spEquiv n).symm k) : ℚ) * (spWeight ((spEquiv n).symm i) : ℚ) *
      (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n k⁆ i =
      (spSgn ((spEquiv n).symm k) : ℚ) * (spSgn ((spEquiv n).symm r) : ℚ) *
        (spWeight ((spEquiv n).symm k) : ℚ) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k := by
    calc (spSgn ((spEquiv n).symm k) : ℚ) * (spWeight ((spEquiv n).symm i) : ℚ) *
          (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n k⁆ i
        = (spSgn ((spEquiv n).symm k) : ℚ) * (spSgn ((spEquiv n).symm r) : ℚ) *
          ((spSgn ((spEquiv n).symm r) : ℚ) * (spWeight ((spEquiv n).symm i) : ℚ) *
            (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n k⁆ i) := by
          have : (spSgn ((spEquiv n).symm r) : ℚ) * (spSgn ((spEquiv n).symm r) : ℚ) = 1 := hsr2
          calc _ = (spSgn ((spEquiv n).symm k) : ℚ) *
                ((spSgn ((spEquiv n).symm r) : ℚ) * (spSgn ((spEquiv n).symm r) : ℚ)) *
                (spWeight ((spEquiv n).symm i) : ℚ) *
                (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n k⁆ i := by rw [this, mul_one]
            _ = _ := by ring
      _ = (spSgn ((spEquiv n).symm k) : ℚ) * (spSgn ((spEquiv n).symm r) : ℚ) *
          ((spWeight ((spEquiv n).symm k) : ℚ) *
            (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k) := by rw [← hadj]
      _ = _ := by ring
  have h2 : (spSgn ((spEquiv n).symm k) : ℚ) * (spSgn ((spEquiv n).symm r) : ℚ) *
      (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k =
      -(spSgn ((spEquiv n).symm i) : ℚ) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k := by
    calc (spSgn ((spEquiv n).symm k) : ℚ) * (spSgn ((spEquiv n).symm r) : ℚ) *
          (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k
        = (spSgn ((spEquiv n).symm r) : ℚ) *
          ((spSgn ((spEquiv n).symm k) : ℚ) *
            (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k) := by ring
      _ = (spSgn ((spEquiv n).symm r) : ℚ) *
          (-((spSgn ((spEquiv n).symm r) : ℚ) * (spSgn ((spEquiv n).symm i) : ℚ)) *
            (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k) := by rw [hsgn]
      _ = -(((spSgn ((spEquiv n).symm r) : ℚ) * (spSgn ((spEquiv n).symm r) : ℚ)) *
          (spSgn ((spEquiv n).symm i) : ℚ) *
          (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k) := by ring
      _ = _ := by rw [hsr2, one_mul]; ring
  have hzero : (spSgn ((spEquiv n).symm i) : ℚ) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k *
        (spWeight ((spEquiv n).symm k) : ℚ) +
      (spSgn ((spEquiv n).symm k) : ℚ) *
        (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n k⁆ i *
        (spWeight ((spEquiv n).symm i) : ℚ) = 0 := by
    calc (spSgn ((spEquiv n).symm i) : ℚ) *
          (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k *
          (spWeight ((spEquiv n).symm k) : ℚ) +
        (spSgn ((spEquiv n).symm k) : ℚ) *
          (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n k⁆ i *
          (spWeight ((spEquiv n).symm i) : ℚ)
        = (spSgn ((spEquiv n).symm i) : ℚ) *
          (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k *
          (spWeight ((spEquiv n).symm k) : ℚ) +
          ((spSgn ((spEquiv n).symm k) : ℚ) * (spWeight ((spEquiv n).symm i) : ℚ) *
            (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n k⁆ i) := by ring
      _ = (spSgn ((spEquiv n).symm i) : ℚ) *
          (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k *
          (spWeight ((spEquiv n).symm k) : ℚ) +
          (spWeight ((spEquiv n).symm k) : ℚ) *
          ((spSgn ((spEquiv n).symm k) : ℚ) * (spSgn ((spEquiv n).symm r) : ℚ) *
            (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k) := by rw [h1]; ring
      _ = (spSgn ((spEquiv n).symm i) : ℚ) *
          (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k *
          (spWeight ((spEquiv n).symm k) : ℚ) +
          (spWeight ((spEquiv n).symm k) : ℚ) *
          (-(spSgn ((spEquiv n).symm i) : ℚ) *
            (spBasis ℚ n).repr ⁅spBasis ℚ n r, spBasis ℚ n i⁆ k) := by rw [h2]
      _ = 0 := by ring
  linear_combination hzero

class HasLieBasis (K : Type) [Field K] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra K 𝔤] where
  dim : ℕ
  basis : Module.Basis (Fin dim) K 𝔤

noncomputable instance instHasLieBasisSp (R : Type) [Field R] [CharZero R] (n : ℕ) :
    HasLieBasis R (LieAlgebra.Symplectic.sp (Fin n) R) where
  dim := spDim n
  basis := spBasis R n

end SpExtras

section PBW

variable (K : Type) [Field K] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra K 𝔤] [HasLieBasis K 𝔤]

/-- Dimension of the Lie algebra with fixed finite basis. -/
abbrev dimL : ℕ := HasLieBasis.dim K 𝔤

/-- Fixed finite basis of the Lie algebra. -/
noncomputable abbrev lBasis : Module.Basis (Fin (dimL K 𝔤)) K 𝔤 := @HasLieBasis.basis K _ 𝔤 _ _ _

/-- Structure constants of the Lie algebra in lBasis. -/
noncomputable def sc (i j k : Fin (dimL K 𝔤)) : K :=
  (lBasis K 𝔤).repr ⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆ k

private lemma bracket_eq_sum (i j : Fin (dimL K 𝔤)) :
    ⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆ = ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • lBasis K 𝔤 k := by
  exact ((lBasis K 𝔤).sum_repr ⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆).symm

private lemma sc_self (i k : Fin (dimL K 𝔤)) : sc K 𝔤 i i k = 0 := by
  simp [sc]

private lemma sc_skew (i j k : Fin (dimL K 𝔤)) : sc K 𝔤 i j k = -sc K 𝔤 j i k := by
  rw [sc, ← lie_skew (lBasis K 𝔤 i) (lBasis K 𝔤 j), map_neg, Finsupp.neg_apply, sc]

private lemma sc_jacobi (i j k l : Fin (dimL K 𝔤)) :
    ∑ m : Fin (dimL K 𝔤),
      (sc K 𝔤 i j m * sc K 𝔤 m k l +
       sc K 𝔤 j k m * sc K 𝔤 m i l +
       sc K 𝔤 k i m * sc K 𝔤 m j l) = 0 := by
  have hjac : ⁅⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆, lBasis K 𝔤 k⁆ +
      ⁅⁅lBasis K 𝔤 j, lBasis K 𝔤 k⁆, lBasis K 𝔤 i⁆ +
      ⁅⁅lBasis K 𝔤 k, lBasis K 𝔤 i⁆, lBasis K 𝔤 j⁆ = 0 := by
    have h0 := lie_jacobi (lBasis K 𝔤 i) (lBasis K 𝔤 j) (lBasis K 𝔤 k)
    have h1 : ⁅lBasis K 𝔤 i, ⁅lBasis K 𝔤 j, lBasis K 𝔤 k⁆⁆ =
        -⁅⁅lBasis K 𝔤 j, lBasis K 𝔤 k⁆, lBasis K 𝔤 i⁆ := by rw [lie_skew]
    have h2 : ⁅lBasis K 𝔤 j, ⁅lBasis K 𝔤 k, lBasis K 𝔤 i⁆⁆ =
        -⁅⁅lBasis K 𝔤 k, lBasis K 𝔤 i⁆, lBasis K 𝔤 j⁆ := by rw [lie_skew]
    have h3 : ⁅lBasis K 𝔤 k, ⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆⁆ =
        -⁅⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆, lBasis K 𝔤 k⁆ := by rw [lie_skew]
    rw [h1, h2, h3] at h0
    have hneg := congrArg Neg.neg h0
    simpa [add_comm, add_left_comm, add_assoc] using hneg
  have hterm : ∀ a b d : Fin (dimL K 𝔤),
      (lBasis K 𝔤).repr ⁅⁅lBasis K 𝔤 a, lBasis K 𝔤 b⁆, lBasis K 𝔤 d⁆ l =
      ∑ m : Fin (dimL K 𝔤), sc K 𝔤 a b m * sc K 𝔤 m d l := by
    intro a b d
    rw [bracket_eq_sum K 𝔤 a b, sum_lie, map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro m _
    rw [smul_lie, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rfl
  have hrep := congrArg (fun x => (lBasis K 𝔤).repr x l) hjac
  rw [map_add, map_add, map_zero, Finsupp.add_apply, Finsupp.add_apply, Finsupp.zero_apply,
    hterm i j k, hterm j k i, hterm k i j] at hrep
  simpa [Finset.sum_add_distrib] using hrep

-- ### Birkhoff-Witt Lie algebra action on MvPolynomial

/-- Total degree of a finitely supported exponent vector. -/
def mdeg {N : ℕ} (α : Fin N →₀ ℕ) : ℕ := ∑ i : Fin N, α i

/-- Polynomial has total degree at most d. -/
def hasDegLe {N : ℕ} (d : ℕ) (p : MvPolynomial (Fin N) K) : Prop :=
  ∀ β ∈ p.support, mdeg β ≤ d

private lemma hasDegLe_mono {N d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {p : MvPolynomial (Fin N) K}
    (hp : hasDegLe K d₁ p) : hasDegLe K d₂ p :=
  fun β hβ => le_trans (hp β hβ) h

private lemma hasDegLe_zero {N d : ℕ} : hasDegLe K d (0 : MvPolynomial (Fin N) K) := by
  intro β hβ; simp at hβ

private lemma hasDegLe_add {N d : ℕ} {p q : MvPolynomial (Fin N) K}
    (hp : hasDegLe K d p) (hq : hasDegLe K d q) : hasDegLe K d (p + q) := by
  intro β hβ
  rcases Finset.mem_union.mp (Finsupp.support_add hβ) with h | h
  · exact hp β h
  · exact hq β h

private lemma hasDegLe_sub {N d : ℕ} {p q : MvPolynomial (Fin N) K}
    (hp : hasDegLe K d p) (hq : hasDegLe K d q) : hasDegLe K d (p - q) := by
  intro β hβ
  rcases Finset.mem_union.mp (Finsupp.support_sub hβ) with h | h
  · exact hp β h
  · exact hq β h

private lemma hasDegLe_smul {N d : ℕ} (a : K) {p : MvPolynomial (Fin N) K}
    (hp : hasDegLe K d p) : hasDegLe K d (a • p) :=
  fun β hβ => hp β (Finsupp.support_smul hβ)

private lemma hasDegLe_sum {N d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) K)
    (hf : ∀ x ∈ s, hasDegLe K d (f x)) : hasDegLe K d (∑ x ∈ s, f x) := by
  induction s using Finset.induction with
  | empty => simp [hasDegLe_zero]
  | @insert x s' hx ih =>
    rw [Finset.sum_insert hx]
    exact hasDegLe_add K (hf x (Finset.mem_insert_self _ _))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

private lemma hasDegLe_monomial {N d : ℕ} {α : Fin N →₀ ℕ} (a : K) (h : mdeg α ≤ d) :
    hasDegLe K d (MvPolynomial.monomial α a) := by
  intro β hβ
  have hba : β = α := by
    have hmem : β ∈ (Finsupp.single α a).support := hβ
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
  exact hba ▸ h

/-- Minimum index in the support of a nonzero exponent vector. -/
noncomputable def minSupp {N : ℕ} (α : Fin N →₀ ℕ) (h : α ≠ 0) : Fin N :=
  α.support.min' (Finsupp.support_nonempty_iff.mpr h)

private lemma minSupp_mem {N : ℕ} (α : Fin N →₀ ℕ) (h : α ≠ 0) :
    minSupp α h ∈ α.support :=
  Finset.min'_mem _ _

private lemma minSupp_pos {N : ℕ} (α : Fin N →₀ ℕ) (h : α ≠ 0) :
    0 < α (minSupp α h) :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (minSupp_mem α h))

private lemma minSupp_le {N : ℕ} (α : Fin N →₀ ℕ) (h : α ≠ 0) (j : Fin N) (hj : α j ≠ 0) :
    minSupp α h ≤ j :=
  Finset.min'_le _ j (Finsupp.mem_support_iff.mpr hj)

private lemma eq_zero_of_lt_minSupp {N : ℕ} (α : Fin N →₀ ℕ) (h : α ≠ 0) (j : Fin N)
    (hj : j < minSupp α h) : α j = 0 := by
  by_contra hne
  exact not_le_of_gt hj (minSupp_le α h j hne)

private lemma mdeg_add_single {N : ℕ} (α : Fin N →₀ ℕ) (i : Fin N) :
    mdeg (α + Finsupp.single i 1) = mdeg α + 1 := by
  simp [mdeg, Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]

private lemma mdeg_sub_single {N : ℕ} (α : Fin N →₀ ℕ) (i : Fin N) (hi : 0 < α i) :
    mdeg (α - Finsupp.single i 1) + 1 = mdeg α := by
  have h : α = (α - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hji
    · subst hji; omega
    · omega
  conv_rhs => rw [h]
  rw [mdeg_add_single]

private lemma add_single_sub_single {N : ℕ} (α : Fin N →₀ ℕ) (i : Fin N) (hi : 0 < α i) :
    α - Finsupp.single i 1 + Finsupp.single i 1 = α := by
  ext j
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with hji
  · subst hji; omega
  · omega

private lemma minSupp_add_single_of_le {N : ℕ} (α : Fin N →₀ ℕ) (j : Fin N)
    (hj : ∀ t : Fin N, t < j → α t = 0) :
    ∃ hne : α + Finsupp.single j 1 ≠ 0, minSupp (α + Finsupp.single j 1) hne = j := by
  have hne : α + Finsupp.single j 1 ≠ 0 := by
    intro h0
    have := congrArg (fun f : Fin N →₀ ℕ => f j) h0
    simp at this
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · apply minSupp_le
    simp
  · by_contra hlt
    push Not at hlt
    have hpos := minSupp_pos (α + Finsupp.single j 1) hne
    have h1 := hj (minSupp (α + Finsupp.single j 1) hne) hlt
    have hne' : minSupp (α + Finsupp.single j 1) hne ≠ j := ne_of_lt hlt
    simp [Finsupp.add_apply, h1, Finsupp.single_eq_of_ne hne'] at hpos

/-- Birkhoff-Witt action on monomials, defined by structural recursion on degree bound d. -/
noncomputable def actMon :
    ∀ _d : ℕ, Fin (dimL K 𝔤) → (Fin (dimL K 𝔤) →₀ ℕ) → MvPolynomial (Fin (dimL K 𝔤)) K
  | 0, i, α => MvPolynomial.monomial (α + Finsupp.single i 1) 1
  | d + 1, i, α =>
    if h : α ≠ 0 then
      let j := minSupp α h
      if j < i then
        let α' := α - Finsupp.single j 1
        let q := actMon d i α'
        let R := q - MvPolynomial.monomial (α' + Finsupp.single i 1) 1
        MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
          (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon d j β) +
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon d k α'
      else MvPolynomial.monomial (α + Finsupp.single i 1) 1
    else MvPolynomial.monomial (α + Finsupp.single i 1) 1

private lemma actMon_sub_deg :
    ∀ (d : ℕ) (i : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) →₀ ℕ), mdeg α ≤ d →
      hasDegLe K (mdeg α)
        (actMon K 𝔤 d i α - MvPolynomial.monomial (α + Finsupp.single i 1) 1) ∧
      hasDegLe K (mdeg α + 1) (actMon K 𝔤 d i α)
  | 0, i, α, _ => by
    simp only [actMon, sub_self]
    exact ⟨hasDegLe_zero K, hasDegLe_monomial K 1 (by rw [mdeg_add_single])⟩
  | d + 1, i, α, hα => by
    have hlead : hasDegLe K (mdeg α + 1) (MvPolynomial.monomial (α + Finsupp.single i 1) 1) :=
      hasDegLe_monomial K 1 (by rw [mdeg_add_single])
    unfold actMon
    dsimp only
    split_ifs with h hlt
    · let j := minSupp α h
      let α' := α - Finsupp.single j 1
      let q := actMon K 𝔤 d i α'
      let R := q - MvPolynomial.monomial (α' + Finsupp.single i 1) 1
      have hα'_deg : mdeg α' + 1 = mdeg α := mdeg_sub_single α j (minSupp_pos α h)
      have hα'_le : mdeg α' ≤ d := by omega
      have hR_deg : hasDegLe K (mdeg α') R := (actMon_sub_deg d i α' hα'_le).1
      have hsum1 : hasDegLe K (mdeg α)
          (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) := by
        apply hasDegLe_sum
        intro β hβ
        have hβ_le : mdeg β ≤ mdeg α' := hR_deg β hβ
        apply hasDegLe_smul
        exact hasDegLe_mono K (by omega) (actMon_sub_deg d j β (le_trans hβ_le hα'_le)).2
      have hsum2 : hasDegLe K (mdeg α)
          (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α') := by
        apply hasDegLe_sum
        intro k _
        apply hasDegLe_smul
        exact hasDegLe_mono K (by omega) (actMon_sub_deg d k α' hα'_le).2
      have hrem : hasDegLe K (mdeg α)
          ((∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) +
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α') :=
        hasDegLe_add K hsum1 hsum2
      refine ⟨?_, ?_⟩
      · have heq : (MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
            (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) +
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α') -
            MvPolynomial.monomial (α + Finsupp.single i 1) 1 =
            (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α' := by abel
        change hasDegLe K (mdeg α)
          ((MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
            (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) +
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α') -
            MvPolynomial.monomial (α + Finsupp.single i 1) 1)
        rw [heq]
        exact hrem
      · change hasDegLe K (mdeg α + 1)
          (MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
            (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) +
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α')
        rw [add_assoc]
        exact hasDegLe_add K hlead (hasDegLe_mono K (Nat.le_succ _) hrem)
    · simp only [sub_self]
      exact ⟨hasDegLe_zero K, hlead⟩
    · simp only [sub_self]
      exact ⟨hasDegLe_zero K, hlead⟩

private lemma actMon_succ_eq :
    ∀ (d : ℕ) (i : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) →₀ ℕ), mdeg α ≤ d →
      actMon K 𝔤 (d + 1) i α = actMon K 𝔤 d i α
  | 0, i, α, hα => by
    have hα0 : α = 0 := by
      ext j
      have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [mdeg] at hα
      simp; omega
    simp [actMon, hα0]
  | d + 1, i, α, hα => by
    conv_lhs => unfold actMon
    conv_rhs => unfold actMon
    dsimp only
    split_ifs with h hlt
    · let j := minSupp α h
      let α' := α - Finsupp.single j 1
      have hα'_deg : mdeg α' + 1 = mdeg α := mdeg_sub_single α j (minSupp_pos α h)
      have hα'_le : mdeg α' ≤ d := by omega
      have hq : actMon K 𝔤 (d + 1) i α' = actMon K 𝔤 d i α' := actMon_succ_eq d i α' hα'_le
      have hR_deg : hasDegLe K (mdeg α')
          (actMon K 𝔤 d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1) :=
        (actMon_sub_deg K 𝔤 d i α' hα'_le).1
      change MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
          (∑ β ∈ (actMon K 𝔤 (d + 1) i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1).support,
            MvPolynomial.coeff β (actMon K 𝔤 (d + 1) i α' -
              MvPolynomial.monomial (α' + Finsupp.single i 1) 1) • actMon K 𝔤 (d + 1) j β) +
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 (d + 1) k α' =
        MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
          (∑ β ∈ (actMon K 𝔤 d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1).support,
            MvPolynomial.coeff β (actMon K 𝔤 d i α' -
              MvPolynomial.monomial (α' + Finsupp.single i 1) 1) • actMon K 𝔤 d j β) +
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α'
      rw [hq]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro β hβ
        rw [actMon_succ_eq d j β (le_trans (hR_deg β hβ) hα'_le)]
      · apply Finset.sum_congr rfl
        intro k _
        rw [actMon_succ_eq d k α' hα'_le]
    · rfl
    · rfl

private lemma actMon_eq_of_le {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (i : Fin (dimL K 𝔤))
    (α : Fin (dimL K 𝔤) →₀ ℕ) (hα : mdeg α ≤ d₁) :
    actMon K 𝔤 d₂ i α = actMon K 𝔤 d₁ i α := by
  induction h with
  | refl => rfl
  | @step m hle ih =>
    rw [actMon_succ_eq K 𝔤 m i α (le_trans hα hle), ih]

/-- K-linear operator corresponding to basis element e_i on MvPolynomial (Fin N) K. -/
noncomputable def bwOp (i : Fin (dimL K 𝔤)) : Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K) :=
  { toFun := fun p => ∑ α ∈ p.support, MvPolynomial.coeff α p • actMon K 𝔤 (mdeg α) i α
    map_add' := fun p q => by
      have h1 : ∑ α ∈ (p + q).support,
          MvPolynomial.coeff α (p + q) • actMon K 𝔤 (mdeg α) i α =
          ∑ α ∈ p.support ∪ q.support,
            MvPolynomial.coeff α (p + q) • actMon K 𝔤 (mdeg α) i α := by
        apply Finset.sum_subset MvPolynomial.support_add
        intro α _ hnot
        have h0 : MvPolynomial.coeff α (p + q) = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [h0, zero_smul]
      have h2 : ∑ α ∈ p.support, MvPolynomial.coeff α p • actMon K 𝔤 (mdeg α) i α =
          ∑ α ∈ p.support ∪ q.support, MvPolynomial.coeff α p • actMon K 𝔤 (mdeg α) i α := by
        apply Finset.sum_subset Finset.subset_union_left
        intro α _ hnot
        have h0 : MvPolynomial.coeff α p = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [h0, zero_smul]
      have h3 : ∑ α ∈ q.support, MvPolynomial.coeff α q • actMon K 𝔤 (mdeg α) i α =
          ∑ α ∈ p.support ∪ q.support, MvPolynomial.coeff α q • actMon K 𝔤 (mdeg α) i α := by
        apply Finset.sum_subset Finset.subset_union_right
        intro α _ hnot
        have h0 : MvPolynomial.coeff α q = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [h0, zero_smul]
      rw [h1, h2, h3, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro α _
      rw [MvPolynomial.coeff_add, add_smul]
    map_smul' := fun c p => by
      simp only [RingHom.id_apply]
      have hsub : (c • p).support ⊆ p.support := Finsupp.support_smul
      have h1 : ∑ α ∈ (c • p).support,
          MvPolynomial.coeff α (c • p) • actMon K 𝔤 (mdeg α) i α =
          ∑ α ∈ p.support, MvPolynomial.coeff α (c • p) • actMon K 𝔤 (mdeg α) i α := by
        apply Finset.sum_subset hsub
        intro α _ hnot
        have h0 : MvPolynomial.coeff α (c • p) = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [h0, zero_smul]
      rw [h1, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro α _
      rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_smul] }

private lemma bwOp_monomial (i : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) →₀ ℕ) :
    bwOp K 𝔤 i (MvPolynomial.monomial α 1) = actMon K 𝔤 (mdeg α) i α := by
  classical
  change ∑ β ∈ (MvPolynomial.monomial α (1 : K)).support,
    MvPolynomial.coeff β (MvPolynomial.monomial α 1) • actMon K 𝔤 (mdeg β) i β = _
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl, one_smul]

private lemma bwOp_apply_eq_sum (i : Fin (dimL K 𝔤)) (p : MvPolynomial (Fin (dimL K 𝔤)) K) :
    bwOp K 𝔤 i p = ∑ α ∈ p.support, MvPolynomial.coeff α p • bwOp K 𝔤 i (MvPolynomial.monomial α 1) := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α _
  have h1 : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
      MvPolynomial.coeff α p • MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul]

private lemma bwOp_monomial_le (i : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) →₀ ℕ)
    (h : ∀ t : Fin (dimL K 𝔤), t < i → α t = 0) :
    bwOp K 𝔤 i (MvPolynomial.monomial α 1) = MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by
  rw [bwOp_monomial]
  cases hm : mdeg α with
  | zero => simp [actMon]
  | succ d =>
    unfold actMon
    dsimp only
    split_ifs with hne hlt
    · exfalso
      have hpos := minSupp_pos α hne
      have h0 := h (minSupp α hne) hlt
      omega
    · rfl
    · rfl

private lemma bwOp_monomial_gt (i : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) →₀ ℕ)
    (h : α ≠ 0) (hlt : minSupp α h < i) :
    bwOp K 𝔤 i (MvPolynomial.monomial α 1) =
      bwOp K 𝔤 (minSupp α h) (bwOp K 𝔤 i (MvPolynomial.monomial (α - Finsupp.single (minSupp α h) 1) 1)) +
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i (minSupp α h) k •
        bwOp K 𝔤 k (MvPolynomial.monomial (α - Finsupp.single (minSupp α h) 1) 1) := by
  let j := minSupp α h
  let α' := α - Finsupp.single j 1
  have hα'_deg : mdeg α' + 1 = mdeg α := mdeg_sub_single α j (minSupp_pos α h)
  rw [bwOp_monomial, ← hα'_deg]
  unfold actMon
  dsimp only
  rw [dif_pos h, if_pos hlt]
  have hq : actMon K 𝔤 (mdeg α') i α' = bwOp K 𝔤 i (MvPolynomial.monomial α' 1) :=
    (bwOp_monomial K 𝔤 i α').symm
  let R := actMon K 𝔤 (mdeg α') i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1
  have hR_deg : hasDegLe K (mdeg α') R := (actMon_sub_deg K 𝔤 (mdeg α') i α' le_rfl).1
  have hlead_op : bwOp K 𝔤 j (MvPolynomial.monomial (α' + Finsupp.single i 1) 1) =
      MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by
    rw [bwOp_monomial_le K 𝔤 j (α' + Finsupp.single i 1)]
    · congr 1
      rw [add_right_comm, add_single_sub_single α j (minSupp_pos α h)]
    · intro t ht
      have ht_α : α t = 0 := eq_zero_of_lt_minSupp α h t ht
      have hti : t ≠ i := ne_of_lt (lt_trans ht hlt)
      simp [α', Finsupp.add_apply, Finsupp.tsub_apply, ht_α, Finsupp.single_eq_of_ne hti]
  have hsplit : bwOp K 𝔤 i (MvPolynomial.monomial α' 1) =
      MvPolynomial.monomial (α' + Finsupp.single i 1) 1 + R := by
    dsimp only [R]; rw [← hq]; abel
  have hR_op : bwOp K 𝔤 j R = ∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 (mdeg α') j β := by
    rw [bwOp_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro β hβ
    rw [bwOp_monomial, actMon_eq_of_le K 𝔤 (hR_deg β hβ) j β le_rfl]
  have hsum_k : (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 (mdeg α') k α') =
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α' 1) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [bwOp_monomial]
  change MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
      (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 (mdeg α') j β) +
      (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 (mdeg α') k α') =
    bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α' 1)) +
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α' 1)
  rw [hsplit, map_add, hlead_op, hR_op, hsum_k]

private lemma bwOp_comm_monomial :
    ∀ (d : ℕ) (α : Fin (dimL K 𝔤) →₀ ℕ), mdeg α ≤ d → ∀ (i j : Fin (dimL K 𝔤)),
      bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α 1)) -
        bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α 1)) =
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α 1) := by
  have hcase1 : ∀ (α : Fin (dimL K 𝔤) →₀ ℕ) (i j : Fin (dimL K 𝔤)),
      j < i → (∀ t : Fin (dimL K 𝔤), t < j → α t = 0) →
      bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α 1)) -
        bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α 1)) =
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α 1) := by
    intro α i j hji hle
    rw [bwOp_monomial_le K 𝔤 j α hle]
    rcases minSupp_add_single_of_le α j hle with ⟨hne, hmin⟩
    have hlt : minSupp (α + Finsupp.single j 1) hne < i := hmin.symm ▸ hji
    rw [bwOp_monomial_gt K 𝔤 i (α + Finsupp.single j 1) hne hlt]
    have hsub : α + Finsupp.single j 1 - Finsupp.single (minSupp (α + Finsupp.single j 1) hne) 1 = α := by
      rw [hmin]
      ext t; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    rw [hsub, hmin]
    abel
  intro d
  induction d with
  | zero =>
    intro α hα i j
    have hα0 : α = 0 := by
      ext t
      have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      simp only [mdeg] at hα
      simp; omega
    subst hα0
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact hcase1 0 i j hji (fun _ _ => rfl)
    · simp [sc_self]
    · have h := hcase1 0 j i hij (fun _ _ => rfl)
      have hneg := congrArg Neg.neg h
      have hsc : -(∑ k : Fin (dimL K 𝔤), sc K 𝔤 j i k • bwOp K 𝔤 k (MvPolynomial.monomial 0 1)) =
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial 0 1) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [sc_skew K 𝔤 i j k, neg_smul]
      rw [neg_sub, hsc] at hneg
      exact hneg
  | succ d ih =>
    have ih_poly : ∀ (p : MvPolynomial (Fin (dimL K 𝔤)) K), hasDegLe K d p →
        ∀ (a b : Fin (dimL K 𝔤)),
          bwOp K 𝔤 a (bwOp K 𝔤 b p) - bwOp K 𝔤 b (bwOp K 𝔤 a p) =
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 a b k • bwOp K 𝔤 k p := by
      intro p hp a b
      conv_lhs => rw [MvPolynomial.as_sum p]
      conv_rhs => rw [MvPolynomial.as_sum p]
      simp only [map_sum]
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ β ∈ p.support,
          bwOp K 𝔤 a (bwOp K 𝔤 b (MvPolynomial.monomial β (MvPolynomial.coeff β p))) -
            bwOp K 𝔤 b (bwOp K 𝔤 a (MvPolynomial.monomial β (MvPolynomial.coeff β p))) =
          MvPolynomial.coeff β p •
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 a b k • bwOp K 𝔤 k (MvPolynomial.monomial β 1) := by
        intro β hβ
        have hm : MvPolynomial.monomial β (MvPolynomial.coeff β p) =
            MvPolynomial.coeff β p • MvPolynomial.monomial β 1 := by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hm, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ih β (hp β hβ) a b]
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro β _
      have hm : MvPolynomial.monomial β (MvPolynomial.coeff β p) =
          MvPolynomial.coeff β p • MvPolynomial.monomial β 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, smul_comm]
    have hlt_case : ∀ (α : Fin (dimL K 𝔤) →₀ ℕ), mdeg α ≤ d + 1 →
        ∀ (i j : Fin (dimL K 𝔤)), j < i →
          bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α 1)) -
            bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α 1)) =
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α 1) := by
      intro α hα i j hji
      by_cases hle : ∀ t : Fin (dimL K 𝔤), t < j → α t = 0
      · exact hcase1 α i j hji hle
      · push Not at hle
        rcases hle with ⟨t₀, ht₀_lt, ht₀_ne⟩
        have hne : α ≠ 0 := fun h0 => ht₀_ne (by simp [h0])
        let m := minSupp α hne
        have hm_lt_j : m < j := lt_of_le_of_lt (minSupp_le α hne t₀ ht₀_ne) ht₀_lt
        have hm_lt_i : m < i := lt_trans hm_lt_j hji
        let α' := α - Finsupp.single m 1
        have hα'_deg : mdeg α' + 1 = mdeg α := mdeg_sub_single α m (minSupp_pos α hne)
        have hα'_le : mdeg α' ≤ d := by omega
        have hm_le_α' : ∀ t : Fin (dimL K 𝔤), t < m → α' t = 0 := by
          intro t ht
          have h0 := eq_zero_of_lt_minSupp α hne t ht
          simp [α', Finsupp.tsub_apply, h0]
        -- Helper: for any a, b > m, commute op a past op m on (op b (monomial α' 1))
        have hstep_ab : ∀ (a b : Fin (dimL K 𝔤)), m < a → m < b →
            bwOp K 𝔤 a (bwOp K 𝔤 m (bwOp K 𝔤 b (MvPolynomial.monomial α' 1))) -
              bwOp K 𝔤 m (bwOp K 𝔤 a (bwOp K 𝔤 b (MvPolynomial.monomial α' 1))) =
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 a m k • bwOp K 𝔤 k (bwOp K 𝔤 b (MvPolynomial.monomial α' 1)) := by
          intro a b hma hmb
          let R := bwOp K 𝔤 b (MvPolynomial.monomial α' 1) -
            MvPolynomial.monomial (α' + Finsupp.single b 1) 1
          have hR_deg : hasDegLe K d R := by
            dsimp only [R]
            rw [bwOp_monomial]
            exact hasDegLe_mono K hα'_le (actMon_sub_deg K 𝔤 (mdeg α') b α' le_rfl).1
          have hsplit : bwOp K 𝔤 b (MvPolynomial.monomial α' 1) =
              MvPolynomial.monomial (α' + Finsupp.single b 1) 1 + R := by dsimp only [R]; abel
          have hlead_c : bwOp K 𝔤 a (bwOp K 𝔤 m (MvPolynomial.monomial (α' + Finsupp.single b 1) 1)) -
              bwOp K 𝔤 m (bwOp K 𝔤 a (MvPolynomial.monomial (α' + Finsupp.single b 1) 1)) =
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 a m k •
                bwOp K 𝔤 k (MvPolynomial.monomial (α' + Finsupp.single b 1) 1) := by
            apply hcase1 (α' + Finsupp.single b 1) a m hma
            intro t ht
            have htb : t ≠ b := ne_of_lt (lt_trans ht hmb)
            simp [Finsupp.add_apply, hm_le_α' t ht, Finsupp.single_eq_of_ne htb]
          have hR_c := ih_poly R hR_deg a m
          rw [hsplit]
          simp only [map_add, smul_add, Finset.sum_add_distrib]
          rw [← hlead_c, ← hR_c]
          abel
        -- Expand op i (op j (monomial α 1)) using bwOp_monomial_gt
        have h_jα : bwOp K 𝔤 j (MvPolynomial.monomial α 1) =
            bwOp K 𝔤 m (bwOp K 𝔤 j (MvPolynomial.monomial α' 1)) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 k (MvPolynomial.monomial α' 1) :=
          bwOp_monomial_gt K 𝔤 j α hne hm_lt_j
        have h_iα : bwOp K 𝔤 i (MvPolynomial.monomial α 1) =
            bwOp K 𝔤 m (bwOp K 𝔤 i (MvPolynomial.monomial α' 1)) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 k (MvPolynomial.monomial α' 1) :=
          bwOp_monomial_gt K 𝔤 i α hne hm_lt_i
        have h_ij := hstep_ab i j hm_lt_i hm_lt_j
        have h_ji := hstep_ab j i hm_lt_j hm_lt_i
        have h_ih_ij := ih α' hα'_le i j
        have h_m_eq : bwOp K 𝔤 m (MvPolynomial.monomial α' 1) = MvPolynomial.monomial α 1 := by
          rw [bwOp_monomial_le K 𝔤 m α' hm_le_α', add_single_sub_single α m (minSupp_pos α hne)]
        -- Compute LHS step by step!
        have hL1 : bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α 1)) =
            bwOp K 𝔤 m (bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) +
              (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 k (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 i (bwOp K 𝔤 k (MvPolynomial.monomial α' 1)) := by
          rw [h_jα, map_add, map_sum]
          have h1 : bwOp K 𝔤 i (bwOp K 𝔤 m (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) =
              bwOp K 𝔤 m (bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) +
                ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 k (bwOp K 𝔤 j (MvPolynomial.monomial α' 1)) := by
            rw [← h_ij]; abel
          rw [h1]
          congr 1
          apply Finset.sum_congr rfl
          intro k _; rw [map_smul]
        have hL2 : bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α 1)) =
            bwOp K 𝔤 m (bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) +
              (∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 k (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 j (bwOp K 𝔤 k (MvPolynomial.monomial α' 1)) := by
          rw [h_iα, map_add, map_sum]
          have h1 : bwOp K 𝔤 j (bwOp K 𝔤 m (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) =
              bwOp K 𝔤 m (bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) +
                ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 k (bwOp K 𝔤 i (MvPolynomial.monomial α' 1)) := by
            rw [← h_ji]; abel
          rw [h1]
          congr 1
          apply Finset.sum_congr rfl
          intro k _; rw [map_smul]
        have hdiff_m : bwOp K 𝔤 m (bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) -
            bwOp K 𝔤 m (bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) =
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k •
              bwOp K 𝔤 m (bwOp K 𝔤 k (MvPolynomial.monomial α' 1)) := by
          rw [← map_sub, h_ih_ij, map_sum]
          apply Finset.sum_congr rfl
          intro k _; rw [map_smul]
        have hdiff_im : (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 k (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) -
            (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 j (bwOp K 𝔤 k (MvPolynomial.monomial α' 1))) =
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k •
              ∑ l : Fin (dimL K 𝔤), sc K 𝔤 k j l • bwOp K 𝔤 l (MvPolynomial.monomial α' 1) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          rw [← smul_sub, ih α' hα'_le k j]
        have hdiff_jm : (∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 i (bwOp K 𝔤 k (MvPolynomial.monomial α' 1))) -
            (∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 k (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) =
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k •
              ∑ l : Fin (dimL K 𝔤), sc K 𝔤 i k l • bwOp K 𝔤 l (MvPolynomial.monomial α' 1) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          rw [← smul_sub, ih α' hα'_le i k]
        -- Also express RHS using ih on (k, m) and h_m_eq!
        have hR_exp : (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α 1)) =
            (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 m (bwOp K 𝔤 k (MvPolynomial.monomial α' 1))) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k •
                ∑ l : Fin (dimL K 𝔤), sc K 𝔤 k m l • bwOp K 𝔤 l (MvPolynomial.monomial α' 1) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          rw [← smul_add, ← h_m_eq]
          congr 1
          have hkm := ih α' hα'_le k m
          rw [← hkm]; abel
        have hcomb : bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α 1)) -
            bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α 1)) =
            (bwOp K 𝔤 m (bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) -
              bwOp K 𝔤 m (bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α' 1)))) +
            ((∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 k (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) -
              (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 j (bwOp K 𝔤 k (MvPolynomial.monomial α' 1)))) +
            ((∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 i (bwOp K 𝔤 k (MvPolynomial.monomial α' 1))) -
              (∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 k (bwOp K 𝔤 i (MvPolynomial.monomial α' 1)))) := by
          rw [hL1, hL2]; abel
        rw [hcomb, hdiff_m, hdiff_im, hdiff_jm, hR_exp, add_assoc]
        congr 1
        -- Now prove the double sum identity from sc_jacobi!
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun k l => (sc K 𝔤 i m k * sc K 𝔤 k j l) • bwOp K 𝔤 l (MvPolynomial.monomial α' 1))]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun k l => (sc K 𝔤 j m k * sc K 𝔤 i k l) • bwOp K 𝔤 l (MvPolynomial.monomial α' 1))]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun k l => (sc K 𝔤 i j k * sc K 𝔤 k m l) • bwOp K 𝔤 l (MvPolynomial.monomial α' 1))]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← add_smul]
        congr 1
        have hjac := sc_jacobi K 𝔤 i j m l
        have hterm_eq : ∀ k : Fin (dimL K 𝔤),
            sc K 𝔤 i j k * sc K 𝔤 k m l -
              (sc K 𝔤 i m k * sc K 𝔤 k j l + sc K 𝔤 j m k * sc K 𝔤 i k l) =
            sc K 𝔤 i j k * sc K 𝔤 k m l + sc K 𝔤 j m k * sc K 𝔤 k i l + sc K 𝔤 m i k * sc K 𝔤 k j l := by
          intro k
          rw [sc_skew K 𝔤 m i k, sc_skew K 𝔤 k i l]
          ring
        have hsub0 : ∑ k : Fin (dimL K 𝔤), (sc K 𝔤 i j k * sc K 𝔤 k m l -
            (sc K 𝔤 i m k * sc K 𝔤 k j l + sc K 𝔤 j m k * sc K 𝔤 i k l)) = 0 := by
          rw [Finset.sum_congr rfl fun k _ => hterm_eq k]
          exact hjac
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsub0
        exact (sub_eq_zero.mp hsub0).symm
    intro α hα i j
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact hlt_case α hα i j hji
    · simp [sc_self]
    · have h := hlt_case α hα j i hij
      have hneg := congrArg Neg.neg h
      have hsc : -(∑ k : Fin (dimL K 𝔤), sc K 𝔤 j i k • bwOp K 𝔤 k (MvPolynomial.monomial α 1)) =
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α 1) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [sc_skew K 𝔤 i j k, neg_smul]
      rw [neg_sub, hsc] at hneg
      exact hneg

/-- The Birkhoff-Witt Lie algebra morphism 𝔤 →ₗ⁅K⁆ End_K(MvPolynomial (Fin N) K). -/
noncomputable def bwLieHom :
    letI : LieRing (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) := LieRing.ofAssociativeRing
    letI : LieAlgebra K (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) :=
      LieAlgebra.ofAssociativeAlgebra
    𝔤 →ₗ⁅K⁆ Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K) :=
  letI : LieRing (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) :=
    LieAlgebra.ofAssociativeAlgebra
  { toLinearMap := (lBasis K 𝔤).constr K (bwOp K 𝔤)
    map_lie' := fun {x y} => by
      change ((lBasis K 𝔤).constr K (bwOp K 𝔤)) ⁅x, y⁆ =
        ⁅((lBasis K 𝔤).constr K (bwOp K 𝔤)) x, ((lBasis K 𝔤).constr K (bwOp K 𝔤)) y⁆
      have hx : x = ∑ i : Fin (dimL K 𝔤), (lBasis K 𝔤).repr x i • lBasis K 𝔤 i :=
        ((lBasis K 𝔤).sum_repr x).symm
      have hy : y = ∑ j : Fin (dimL K 𝔤), (lBasis K 𝔤).repr y j • lBasis K 𝔤 j :=
        ((lBasis K 𝔤).sum_repr y).symm
      rw [hx, hy]
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
        Module.Basis.constr_basis]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [bracket_eq_sum K 𝔤 i j, map_sum]
      apply LinearMap.ext
      intro p
      rw [MvPolynomial.as_sum p]
      simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
        Module.Basis.constr_basis]
      apply Finset.sum_congr rfl
      intro α _
      change (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k •
          bwOp K 𝔤 k (MvPolynomial.monomial α (MvPolynomial.coeff α p))) =
        bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α (MvPolynomial.coeff α p))) -
          bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α (MvPolynomial.coeff α p)))
      have hm : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
          MvPolynomial.coeff α p • MvPolynomial.monomial α 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm]
      simp only [map_smul]
      rw [← smul_sub, bwOp_comm_monomial K 𝔤 (mdeg α) α le_rfl i j, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_comm] }

/-- Lifted algebra representation U(𝔤) →ₐ[K] End_K(MvPolynomial (Fin N) K). -/
noncomputable def bwRep :
    UniversalEnvelopingAlgebra K 𝔤 →ₐ[K] Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K) :=
  letI : LieRing (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) :=
    LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift K (bwLieHom K 𝔤)

/-- Basis generator u_i = ι(e_i) in U(𝔤). -/
noncomputable def ug (i : Fin (dimL K 𝔤)) : UniversalEnvelopingAlgebra K 𝔤 :=
  UniversalEnvelopingAlgebra.ι K (lBasis K 𝔤 i)

private lemma bwRep_ug (i : Fin (dimL K 𝔤)) : bwRep K 𝔤 (ug K 𝔤 i) = bwOp K 𝔤 i := by
  let _ : LieRing (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) :=
    LieAlgebra.ofAssociativeAlgebra
  change (UniversalEnvelopingAlgebra.lift K (bwLieHom K 𝔤))
    (UniversalEnvelopingAlgebra.ι K (lBasis K 𝔤 i)) = bwOp K 𝔤 i
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  change ((lBasis K 𝔤).constr K (bwOp K 𝔤)) (lBasis K 𝔤 i) = bwOp K 𝔤 i
  exact Module.Basis.constr_basis (lBasis K 𝔤) K (bwOp K 𝔤) i

private lemma ug_comm (i j : Fin (dimL K 𝔤)) :
    ug K 𝔤 i * ug K 𝔤 j - ug K 𝔤 j * ug K 𝔤 i =
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • ug K 𝔤 k := by
  let _ : LieRing (UniversalEnvelopingAlgebra K 𝔤) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (UniversalEnvelopingAlgebra K 𝔤) := LieAlgebra.ofAssociativeAlgebra
  have h := (UniversalEnvelopingAlgebra.ι K (L := 𝔤)).map_lie (lBasis K 𝔤 i) (lBasis K 𝔤 j)
  rw [bracket_eq_sum K 𝔤 i j, map_sum] at h
  have h2 : ∑ k : Fin (dimL K 𝔤), (UniversalEnvelopingAlgebra.ι K) (sc K 𝔤 i j k • lBasis K 𝔤 k) =
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • ug K 𝔤 k := by
    apply Finset.sum_congr rfl; intro k _; simp [ug]
  rw [h2] at h
  exact h.symm

-- ### Ordered PBW monomials, linear independence, filtration, domain, Ore

/-- Ordered PBW monomial u_0^{α_0} * ... * u_{k-1}^{α_{k-1}}. -/
noncomputable def umonAux (α : Fin (dimL K 𝔤) → ℕ) :
    ∀ k ≤ dimL K 𝔤, UniversalEnvelopingAlgebra K 𝔤
  | 0, _ => 1
  | k + 1, hk =>
      umonAux α k (Nat.le_of_succ_le hk) * ug K 𝔤 ⟨k, hk⟩ ^ α ⟨k, hk⟩

/-- Ordered PBW monomial u^α in U(𝔤). -/
noncomputable def umon (α : Fin (dimL K 𝔤) → ℕ) : UniversalEnvelopingAlgebra K 𝔤 :=
  umonAux K 𝔤 α (dimL K 𝔤) le_rfl

private lemma bwRep_ug_pow_monomial_le (i : Fin (dimL K 𝔤)) (m : ℕ)
    (α : Fin (dimL K 𝔤) →₀ ℕ) (h : ∀ t : Fin (dimL K 𝔤), t < i → α t = 0) :
    bwRep K 𝔤 (ug K 𝔤 i ^ m) (MvPolynomial.monomial α 1) =
      MvPolynomial.monomial (α + Finsupp.single i m) 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, bwRep_ug, bwOp_monomial_le]
    · congr 1; rw [add_assoc, ← Finsupp.single_add]
    · intro t ht
      simp [Finsupp.add_apply, h t ht, Finsupp.single_eq_of_ne (ne_of_lt ht)]

private lemma bwRep_umonAux (α : Fin (dimL K 𝔤) → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ dimL K 𝔤) (γ : Fin (dimL K 𝔤) →₀ ℕ),
      (∀ t : Fin (dimL K 𝔤), t.1 < k → γ t = 0) →
      bwRep K 𝔤 (umonAux K 𝔤 α k hk) (MvPolynomial.monomial γ 1) =
        MvPolynomial.monomial
          (γ + ∑ j ∈ Finset.univ.filter (fun j : Fin (dimL K 𝔤) => j.1 < k),
            Finsupp.single j (α j)) 1
  | 0, _, γ, _ => by simp [umonAux]
  | k + 1, hk, γ, hγ => by
    rw [umonAux, map_mul, Module.End.mul_apply]
    have hγ' : ∀ t : Fin (dimL K 𝔤), t < ⟨k, hk⟩ → γ t = 0 :=
      fun t ht => hγ t (Nat.lt_succ_of_lt ht)
    rw [bwRep_ug_pow_monomial_le K 𝔤 ⟨k, hk⟩ (α ⟨k, hk⟩) γ hγ']
    have hγ_next : ∀ t : Fin (dimL K 𝔤), t.1 < k →
        (γ + Finsupp.single (⟨k, hk⟩ : Fin (dimL K 𝔤)) (α ⟨k, hk⟩)) t = 0 := by
      intro t ht
      have hne : t ≠ ⟨k, hk⟩ := fun h => Nat.ne_of_lt ht (congrArg Fin.val h)
      simp [Finsupp.add_apply, hγ t (Nat.lt_succ_of_lt ht), Finsupp.single_eq_of_ne hne]
    rw [bwRep_umonAux α k (Nat.le_of_succ_le hk) _ hγ_next]
    congr 1
    have hfilt : Finset.univ.filter (fun j : Fin (dimL K 𝔤) => j.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin (dimL K 𝔤) => j.1 < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hk⟩ : Fin (dimL K 𝔤)) ∉ Finset.univ.filter (fun j : Fin (dimL K 𝔤) => j.1 < k) := by
      simp
    rw [hfilt, Finset.sum_insert hnot, add_assoc]

private lemma bwRep_umon_one (α : Fin (dimL K 𝔤) → ℕ) :
    bwRep K 𝔤 (umon K 𝔤 α) 1 = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := by
  have h1 : (1 : MvPolynomial (Fin (dimL K 𝔤)) K) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, umon, bwRep_umonAux K 𝔤 α (dimL K 𝔤) le_rfl 0 (fun _ _ => rfl), zero_add]
  have hfilt : Finset.univ.filter (fun j : Fin (dimL K 𝔤) => j.1 < dimL K 𝔤) = Finset.univ := by
    ext j; simp
  rw [hfilt]
  apply congrArg (fun x => MvPolynomial.monomial x (1 : K))
  ext j
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma linearIndependent_umon :
    LinearIndependent K (umon K 𝔤) := by
  rw [linearIndependent_iff]
  intro l hl
  ext α
  have h1 : bwRep K 𝔤 (Finsupp.linearCombination K (umon K 𝔤) l) 1 = 0 := by
    rw [hl, map_zero, LinearMap.zero_apply]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply] at h1
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α)) h1
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  have hterm : ∀ β ∈ l.support,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α) (bwRep K 𝔤 (l β • umon K 𝔤 β) 1) =
      if β = α then l α else 0 := by
    intro β _
    rw [map_smul, LinearMap.smul_apply, bwRep_umon_one, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_monomial, smul_eq_mul]
    by_cases hba : β = α
    · subst hba; simp
    · have hne : Finsupp.equivFunOnFinite.symm β ≠ Finsupp.equivFunOnFinite.symm α :=
        fun h => hba (Finsupp.equivFunOnFinite.symm.injective h)
      simp [hba, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
  by_cases hmem : α ∈ l.support
  · simpa [hmem] using hcoeff
  · exact Finsupp.notMem_support_iff.mp hmem

/-- Total degree of a PBW exponent vector. -/
def udeg {N : ℕ} (α : Fin N → ℕ) : ℕ := ∑ i : Fin N, α i

/-- Filtration submodule U_d spanned by PBW monomials of degree ≤ d. -/
noncomputable def uFilt (d : ℕ) : Submodule K (UniversalEnvelopingAlgebra K 𝔤) :=
  Submodule.span K { a | ∃ α, udeg α ≤ d ∧ a = umon K 𝔤 α }

private lemma umon_mem_uFilt {α : Fin (dimL K 𝔤) → ℕ} {d : ℕ} (h : udeg α ≤ d) :
    umon K 𝔤 α ∈ uFilt K 𝔤 d :=
  Submodule.subset_span ⟨α, h, rfl⟩

private lemma uFilt_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    uFilt K 𝔤 d₁ ≤ uFilt K 𝔤 d₂ := by
  apply Submodule.span_mono
  rintro a ⟨α, hdeg, rfl⟩
  exact ⟨α, le_trans hdeg h, rfl⟩

private lemma umonAux_zero : ∀ (k : ℕ) (hk : k ≤ dimL K 𝔤), umonAux K 𝔤 0 k hk = 1
  | 0, _ => rfl
  | k + 1, hk => by simp [umonAux, umonAux_zero k (Nat.le_of_succ_le hk)]

private lemma umon_zero : umon K 𝔤 0 = 1 := umonAux_zero K 𝔤 (dimL K 𝔤) le_rfl

private lemma one_mem_uFilt (d : ℕ) : (1 : UniversalEnvelopingAlgebra K 𝔤) ∈ uFilt K 𝔤 d := by
  rw [← umon_zero K 𝔤]
  exact umon_mem_uFilt K 𝔤 (by simp [udeg])

private lemma umonAux_single (i : Fin (dimL K 𝔤)) :
    ∀ (k : ℕ) (hk : k ≤ dimL K 𝔤),
      umonAux K 𝔤 (Pi.single i 1) k hk = if i.1 < k then ug K 𝔤 i else 1
  | 0, _ => by simp [umonAux]
  | k + 1, hk => by
    rw [umonAux, umonAux_single i k (Nat.le_of_succ_le hk)]
    by_cases h : i = ⟨k, hk⟩
    · subst h; simp
    · have hne : (⟨k, hk⟩ : Fin (dimL K 𝔤)) ≠ i := fun h' => h h'.symm
      have hlt : (i.1 < k + 1) ↔ (i.1 < k) := by
        have h1 : i.1 ≠ k := fun h' => h (Fin.ext h')
        omega
      simp [Pi.single_eq_of_ne hne, hlt]

private lemma umon_single (i : Fin (dimL K 𝔤)) : umon K 𝔤 (Pi.single i 1) = ug K 𝔤 i := by
  simpa [umon, i.2] using umonAux_single K 𝔤 i (dimL K 𝔤) le_rfl

private lemma ug_mem_uFilt (i : Fin (dimL K 𝔤)) : ug K 𝔤 i ∈ uFilt K 𝔤 1 := by
  rw [← umon_single K 𝔤 i]
  exact umon_mem_uFilt K 𝔤 (by simp [udeg])

private lemma umonAux_mul_ug_of_ge (α : Fin (dimL K 𝔤) → ℕ) (i : Fin (dimL K 𝔤)) :
    ∀ (k : ℕ) (hk : k ≤ dimL K 𝔤),
      (∀ j : Fin (dimL K 𝔤), i.1 < j.1 → j.1 < k → α j = 0) →
      umonAux K 𝔤 α k hk * ug K 𝔤 i =
        if i.1 < k then umonAux K 𝔤 (α + Pi.single i 1) k hk
        else umonAux K 𝔤 α k hk * ug K 𝔤 i
  | 0, _, _ => by simp [umonAux]
  | k + 1, hk, hzero => by
    by_cases hlt : i.1 < k + 1
    · rw [if_pos hlt]
      by_cases heq : i = ⟨k, hk⟩
      · subst heq
        simp only [umonAux, Pi.add_apply, Pi.single_eq_same, pow_succ, mul_assoc]
        congr 1
        have hcongr : ∀ (m : ℕ) (hm : m ≤ dimL K 𝔤), m ≤ k →
            umonAux K 𝔤 (α + Pi.single ⟨k, hk⟩ 1) m hm = umonAux K 𝔤 α m hm := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
            intro hm hmk
            have hne : (⟨m, hm⟩ : Fin (dimL K 𝔤)) ≠ ⟨k, hk⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [umonAux, Pi.single_eq_of_ne hne, ihm (Nat.le_of_succ_le hm) (by omega)]
        rw [hcongr k (Nat.le_of_succ_le hk) le_rfl]
      · have hik : i.1 < k := by
          have : i.1 ≠ k := fun h => heq (Fin.ext h)
          omega
        have hαk : α ⟨k, hk⟩ = 0 := hzero ⟨k, hk⟩ hik (Nat.lt_succ_self k)
        have hne : (⟨k, hk⟩ : Fin (dimL K 𝔤)) ≠ i := fun h => heq h.symm
        simp only [umonAux, hαk, Pi.add_apply, Pi.single_eq_of_ne hne, add_zero, pow_zero, mul_one]
        have ih := umonAux_mul_ug_of_ge α i k (Nat.le_of_succ_le hk)
          (fun j hj1 hj2 => hzero j hj1 (Nat.lt_succ_of_lt hj2))
        simpa [hik] using ih
    · rw [if_neg hlt]

private lemma udeg_add {N : ℕ} (α β : Fin N → ℕ) : udeg (α + β) = udeg α + udeg β := by
  simp [udeg, Pi.add_apply, Finset.sum_add_distrib]

/-- Commuting ug i to the right of a PBW monomial umon α produces umon (α + single i 1) plus lower degree. -/
private lemma umon_mul_ug_sub_mem :
    ∀ (d : ℕ) (α : Fin (dimL K 𝔤) → ℕ), udeg α ≤ d → ∀ (i : Fin (dimL K 𝔤)),
      umon K 𝔤 α * ug K 𝔤 i - umon K 𝔤 (α + Pi.single i 1) ∈ uFilt K 𝔤 d := by
  intro d
  induction d with
  | zero =>
    intro α hα i
    have hα0 : α = 0 := by
      ext j
      have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [udeg] at hα; simp only [Pi.zero_apply]; omega
    subst hα0
    rw [umon_zero, one_mul, zero_add, umon_single, sub_self]
    exact zero_mem _
  | succ d ih =>
    -- First show right multiplication by ug j sends uFilt d into uFilt (d + 1)
    have hmul_uFilt_d : ∀ (a : UniversalEnvelopingAlgebra K 𝔤) (j : Fin (dimL K 𝔤)),
        a ∈ uFilt K 𝔤 d → a * ug K 𝔤 j ∈ uFilt K 𝔤 (d + 1) := by
      intro a j ha
      induction ha using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨β, hβ, rfl⟩
        have hsub := ih β hβ j
        have hlead : umon K 𝔤 (β + Pi.single j 1) ∈ uFilt K 𝔤 (d + 1) := by
          apply umon_mem_uFilt
          have hs1 : udeg (Pi.single j 1 : Fin (dimL K 𝔤) → ℕ) = 1 := by simp [udeg]
          rw [udeg_add, hs1]; omega
        have : umon K 𝔤 β * ug K 𝔤 j =
            (umon K 𝔤 β * ug K 𝔤 j - umon K 𝔤 (β + Pi.single j 1)) +
              umon K 𝔤 (β + Pi.single j 1) := by abel
        rw [this]
        exact add_mem (uFilt_mono K 𝔤 (Nat.le_succ d) hsub) hlead
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
    -- Now prove the claim for all α with udeg α ≤ d + 1 by downward induction on i (or induction on max index > i)!
    have haux : ∀ (s : ℕ) (α : Fin (dimL K 𝔤) → ℕ), udeg α ≤ d + 1 →
        ∀ (i : Fin (dimL K 𝔤)),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (dimL K 𝔤) => i.1 < j.1), α j) = s →
          umon K 𝔤 α * ug K 𝔤 i - umon K 𝔤 (α + Pi.single i 1) ∈ uFilt K 𝔤 (d + 1) := by
      intro s
      induction s with
      | zero =>
        intro α _ i hs
        have hzero : ∀ j : Fin (dimL K 𝔤), i.1 < j.1 → j.1 < dimL K 𝔤 → α j = 0 := by
          intro j hj _
          have hmem : j ∈ Finset.univ.filter (fun j : Fin (dimL K 𝔤) => i.1 < j.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) hmem
          omega
        have heq := umonAux_mul_ug_of_ge K 𝔤 α i (dimL K 𝔤) le_rfl hzero
        rw [if_pos i.2] at heq
        change umonAux K 𝔤 α (dimL K 𝔤) le_rfl * ug K 𝔤 i -
            umonAux K 𝔤 (α + Pi.single i 1) (dimL K 𝔤) le_rfl ∈ uFilt K 𝔤 (d + 1)
        rw [heq, sub_self]
        exact zero_mem _
      | succ s ihs =>
        intro α hα i hs
        -- Pick the LARGEST index j > i with α j > 0!
        let T := Finset.univ.filter (fun j : Fin (dimL K 𝔤) => i.1 < j.1 ∧ 0 < α j)
        have hT : T.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (dimL K 𝔤) => i.1 < j.1), α j = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            by_contra hne
            have hmem : j ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, Nat.pos_of_ne_zero hne⟩
            rw [hemp] at hmem; simp at hmem
          omega
        let j := T.max' hT
        have hj_mem : j ∈ T := Finset.max'_mem T hT
        have hj_gt : i.1 < j.1 := (Finset.mem_filter.mp hj_mem).2.1
        have hj_pos : 0 < α j := (Finset.mem_filter.mp hj_mem).2.2
        have hgt_j_zero : ∀ t : Fin (dimL K 𝔤), j.1 < t.1 → t.1 < dimL K 𝔤 → α t = 0 := by
          intro t ht _
          by_contra hne
          have htm : t ∈ T := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_trans hj_gt ht, Nat.pos_of_ne_zero hne⟩
          have hle := Finset.le_max' T t htm
          exact not_le_of_gt ht hle
        let α' : Fin (dimL K 𝔤) → ℕ := Function.update α j (α j - 1)
        have hα_eq : α' + Pi.single j 1 = α := by
          ext t
          by_cases ht : t = j
          · subst ht; simp [α']; omega
          · simp [α', Function.update_of_ne ht, Pi.single_eq_of_ne ht]
        have hα'_deg : udeg α' ≤ d := by
          have h1 : udeg α = udeg α' + 1 := by
            conv_lhs => rw [← hα_eq]
            rw [udeg_add]; simp [udeg]
          omega
        have hα'_gt_j : ∀ t : Fin (dimL K 𝔤), j.1 < t.1 → t.1 < dimL K 𝔤 → α' t = 0 := by
          intro t ht htr
          have hne : t ≠ j := fun h => Nat.ne_of_gt ht (congrArg Fin.val h)
          simp [α', Function.update_of_ne hne, hgt_j_zero t ht htr]
        have hsplit_α : umon K 𝔤 α = umon K 𝔤 α' * ug K 𝔤 j := by
          have := umonAux_mul_ug_of_ge K 𝔤 α' j (dimL K 𝔤) le_rfl hα'_gt_j
          rw [if_pos j.2, hα_eq] at this
          exact this.symm
        have hsplit_αi : umon K 𝔤 (α + Pi.single i 1) =
            umon K 𝔤 (α' + Pi.single i 1) * ug K 𝔤 j := by
          have hzero' : ∀ t : Fin (dimL K 𝔤), j.1 < t.1 → t.1 < dimL K 𝔤 →
              ((α' + Pi.single i 1 : Fin (dimL K 𝔤) → ℕ) t) = 0 := by
            intro t ht htr
            have hti : t ≠ i := fun h => by
              have := congrArg Fin.val h; omega
            simp [Pi.add_apply, hα'_gt_j t ht htr, Pi.single_eq_of_ne hti]
          have := umonAux_mul_ug_of_ge K 𝔤 (α' + Pi.single i 1) j (dimL K 𝔤) le_rfl hzero'
          rw [if_pos j.2, add_right_comm, hα_eq] at this
          exact this.symm
        have hcomm_ji : ug K 𝔤 j * ug K 𝔤 i =
            ug K 𝔤 i * ug K 𝔤 j + ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j i k • ug K 𝔤 k := by
          rw [← ug_comm K 𝔤 j i]; abel
        -- Rewrite umon α * ug i - umon (α + single i 1):
        have hterm1 : (umon K 𝔤 α' * ug K 𝔤 i - umon K 𝔤 (α' + Pi.single i 1)) * ug K 𝔤 j ∈
            uFilt K 𝔤 (d + 1) :=
          hmul_uFilt_d _ j (ih α' hα'_deg i)
        have hterm2 : ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j i k • (umon K 𝔤 α' * ug K 𝔤 k) ∈
            uFilt K 𝔤 (d + 1) := by
          apply Submodule.sum_mem
          intro k _
          apply Submodule.smul_mem
          exact hmul_uFilt_d (umon K 𝔤 α') k (umon_mem_uFilt K 𝔤 hα'_deg)
        have hid : umon K 𝔤 α * ug K 𝔤 i - umon K 𝔤 (α + Pi.single i 1) =
            (umon K 𝔤 α' * ug K 𝔤 i - umon K 𝔤 (α' + Pi.single i 1)) * ug K 𝔤 j +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j i k • (umon K 𝔤 α' * ug K 𝔤 k) := by
          rw [hsplit_α, hsplit_αi, mul_assoc, hcomm_ji, mul_add, Finset.mul_sum]
          have hsmul : ∀ k : Fin (dimL K 𝔤),
              umon K 𝔤 α' * (sc K 𝔤 j i k • ug K 𝔤 k) =
                sc K 𝔤 j i k • (umon K 𝔤 α' * ug K 𝔤 k) := fun k => by rw [mul_smul_comm]
          rw [Finset.sum_congr rfl fun k _ => hsmul k, sub_mul, ← mul_assoc]
          abel
        rw [hid]
        exact add_mem hterm1 hterm2
    intro α hα i
    exact haux _ α hα i rfl

private lemma uFilt_mul_ug_mem {d : ℕ} {a : UniversalEnvelopingAlgebra K 𝔤}
    (ha : a ∈ uFilt K 𝔤 d) (i : Fin (dimL K 𝔤)) : a * ug K 𝔤 i ∈ uFilt K 𝔤 (d + 1) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, hα, rfl⟩
    have hsub := umon_mul_ug_sub_mem K 𝔤 d α hα i
    have hlead : umon K 𝔤 (α + Pi.single i 1) ∈ uFilt K 𝔤 (d + 1) := by
      apply umon_mem_uFilt
      have hs1 : udeg (Pi.single i 1 : Fin (dimL K 𝔤) → ℕ) = 1 := by simp [udeg]
      rw [udeg_add, hs1]; omega
    have : umon K 𝔤 α * ug K 𝔤 i =
        (umon K 𝔤 α * ug K 𝔤 i - umon K 𝔤 (α + Pi.single i 1)) +
          umon K 𝔤 (α + Pi.single i 1) := by abel
    rw [this]
    exact add_mem (uFilt_mono K 𝔤 (Nat.le_succ d) hsub) hlead
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma umon_mul_sub_mem (α β : Fin (dimL K 𝔤) → ℕ) :
    umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β) ∈ uFilt K 𝔤 (udeg α + udeg β - 1) ∧
    (udeg α + udeg β = 0 → umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β) = 0) := by
  have haux : ∀ (m : ℕ) (β : Fin (dimL K 𝔤) → ℕ), udeg β = m →
      umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β) ∈ uFilt K 𝔤 (udeg α + m - 1) ∧
      (udeg α + m = 0 → umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β) = 0) := by
    intro m
    induction m with
    | zero =>
      intro β hβ
      have hβ0 : β = 0 := by
        ext j
        have := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [udeg] at hβ; simp only [Pi.zero_apply]; omega
      subst hβ0
      simp [umon_zero]
    | succ m ih =>
      intro β hβ
      let T := Finset.univ.filter (fun j : Fin (dimL K 𝔤) => 0 < β j)
      have hT : T.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : udeg β = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          by_contra hne
          have hmem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
          rw [hemp] at hmem; simp at hmem
        omega
      let j := T.max' hT
      have hj_pos : 0 < β j := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
      let β' := Function.update β j (β j - 1)
      have hβ_eq : β' + Pi.single j 1 = β := by
        ext t
        by_cases ht : t = j
        · subst ht; simp [β']; omega
        · simp [β', Function.update_of_ne ht, Pi.single_eq_of_ne ht]
      have hβ'_deg : udeg β' = m := by
        have h1 : udeg β = udeg β' + 1 := by
          conv_lhs => rw [← hβ_eq]
          have hs1 : udeg (Pi.single j 1 : Fin (dimL K 𝔤) → ℕ) = 1 := by simp [udeg]
          rw [udeg_add, hs1]
        omega
      have hβ'_gt_j : ∀ t : Fin (dimL K 𝔤), j.1 < t.1 → t.1 < dimL K 𝔤 → β' t = 0 := by
        intro t ht _
        have hne : t ≠ j := fun h => Nat.ne_of_gt ht (congrArg Fin.val h)
        dsimp only [β']
        rw [Function.update_of_ne hne]
        by_contra hne0
        have htm : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne0⟩
        exact not_le_of_gt ht (Finset.le_max' T t htm)
      have hsplit_β : umon K 𝔤 β = umon K 𝔤 β' * ug K 𝔤 j := by
        have := umonAux_mul_ug_of_ge K 𝔤 β' j (dimL K 𝔤) le_rfl hβ'_gt_j
        rw [if_pos j.2, hβ_eq] at this
        exact this.symm
      rcases ih β' hβ'_deg with ⟨hmem', hzero'⟩
      have h1 : (umon K 𝔤 α * umon K 𝔤 β' - umon K 𝔤 (α + β')) * ug K 𝔤 j ∈
          uFilt K 𝔤 (udeg α + (m + 1) - 1) := by
        by_cases hz : udeg α + m = 0
        · rw [hzero' hz, zero_mul]; exact zero_mem _
        · have := uFilt_mul_ug_mem K 𝔤 hmem' j
          exact uFilt_mono K 𝔤 (by omega) this
      have h2 : umon K 𝔤 (α + β') * ug K 𝔤 j - umon K 𝔤 (α + β) ∈
          uFilt K 𝔤 (udeg α + (m + 1) - 1) := by
        have hdeg : udeg (α + β') ≤ udeg α + m := by rw [udeg_add, hβ'_deg]
        have hsub := umon_mul_ug_sub_mem K 𝔤 (udeg α + m) (α + β') hdeg j
        have hadd : α + β' + Pi.single j 1 = α + β := by rw [add_assoc, hβ_eq]
        rw [hadd] at hsub
        exact uFilt_mono K 𝔤 (by omega) hsub
      have hid : umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β) =
          (umon K 𝔤 α * umon K 𝔤 β' - umon K 𝔤 (α + β')) * ug K 𝔤 j +
            (umon K 𝔤 (α + β') * ug K 𝔤 j - umon K 𝔤 (α + β)) := by
        rw [hsplit_β, sub_mul, mul_assoc]; abel
      refine ⟨?_, fun h0 => by omega⟩
      rw [hid]
      exact add_mem h1 h2
  exact haux (udeg β) β rfl

private lemma uFilt_mul_mem {d₁ d₂ : ℕ} {a b : UniversalEnvelopingAlgebra K 𝔤}
    (ha : a ∈ uFilt K 𝔤 d₁) (hb : b ∈ uFilt K 𝔤 d₂) : a * b ∈ uFilt K 𝔤 (d₁ + d₂) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, hα, rfl⟩
    induction hb using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨β, hβ, rfl⟩
      have hsub := (umon_mul_sub_mem K 𝔤 α β).1
      have hlead : umon K 𝔤 (α + β) ∈ uFilt K 𝔤 (d₁ + d₂) := by
        apply umon_mem_uFilt; rw [udeg_add]; omega
      have : umon K 𝔤 α * umon K 𝔤 β =
          (umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β)) + umon K 𝔤 (α + β) := by abel
      rw [this]
      exact add_mem (uFilt_mono K 𝔤 (by omega) hsub) hlead
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact add_mem hy₁ hy₂
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_mul]; exact add_mem hx₁ hx₂
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma exists_mem_uFilt (a : UniversalEnvelopingAlgebra K 𝔤) : ∃ d : ℕ, a ∈ uFilt K 𝔤 d := by
  let S : Subalgebra K (UniversalEnvelopingAlgebra K 𝔤) :=
    { carrier := { x | ∃ d, x ∈ uFilt K 𝔤 d }
      mul_mem' := fun ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ => ⟨d₁ + d₂, uFilt_mul_mem K 𝔤 h₁ h₂⟩
      one_mem' := ⟨0, one_mem_uFilt K 𝔤 0⟩
      add_mem' := fun ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ =>
        ⟨max d₁ d₂, add_mem (uFilt_mono K 𝔤 (le_max_left _ _) h₁)
          (uFilt_mono K 𝔤 (le_max_right _ _) h₂)⟩
      zero_mem' := ⟨0, zero_mem _⟩
      algebraMap_mem' := fun c => ⟨0, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (one_mem_uFilt K 𝔤 0)⟩ }
  have hmem : ∀ z : TensorAlgebra K 𝔤, UniversalEnvelopingAlgebra.mkAlgHom K 𝔤 z ∈ S := by
    intro z
    induction z using TensorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact S.algebraMap_mem c
    | ι x =>
      change UniversalEnvelopingAlgebra.ι K x ∈ S
      have hx : x = ∑ i : Fin (dimL K 𝔤), (lBasis K 𝔤).repr x i • lBasis K 𝔤 i :=
        ((lBasis K 𝔤).sum_repr x).symm
      rw [hx, map_sum]
      refine ⟨1, Submodule.sum_mem _ fun i _ => ?_⟩
      rw [map_smul]
      exact Submodule.smul_mem _ _ (ug_mem_uFilt K 𝔤 i)
    | add x y hx hy =>
      rw [map_add]; exact S.add_mem hx hy
    | mul x y hx hy =>
      rw [map_mul]; exact S.mul_mem hx hy
  rcases Quotient.exists_rep a with ⟨z, rfl⟩
  exact hmem z

private lemma span_umon_eq_top :
    Submodule.span K (Set.range (umon K 𝔤)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  rcases exists_mem_uFilt K 𝔤 a with ⟨d, hd⟩
  have hle : uFilt K 𝔤 d ≤ Submodule.span K (Set.range (umon K 𝔤)) := by
    apply Submodule.span_mono
    rintro x ⟨α, _, rfl⟩
    exact ⟨α, rfl⟩
  exact hle hd

/-- The PBW basis of U(𝔤). -/
noncomputable def pbwBasis :
    Module.Basis (Fin (dimL K 𝔤) → ℕ) K (UniversalEnvelopingAlgebra K 𝔤) :=
  Module.Basis.mk (linearIndependent_umon K 𝔤) (le_of_eq (span_umon_eq_top K 𝔤).symm)

private lemma pbwBasis_apply (α : Fin (dimL K 𝔤) → ℕ) :
    pbwBasis K 𝔤 α = umon K 𝔤 α := by
  simp [pbwBasis]

private lemma pbwBasis_repr_mem_uFilt {a : UniversalEnvelopingAlgebra K 𝔤} {d : ℕ}
    (ha : a ∈ uFilt K 𝔤 d) {α : Fin (dimL K 𝔤) → ℕ} (hα : d < udeg α) :
    (pbwBasis K 𝔤).repr a α = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨β, hβ, rfl⟩
    rw [← pbwBasis_apply K 𝔤 β, Module.Basis.repr_self, Finsupp.single_apply]
    have hne : β ≠ α := fun h => by subst h; omega
    exact if_neg hne
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx => simp [map_smul, hx]


end PBW

section SymAndAd

def degBox (N d : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N => Finset.range (d + 1)).filter (fun α => udeg α ≤ d)

def degEq (N d : ℕ) : Finset (Fin N → ℕ) :=
  (degBox N d).filter (fun α => udeg α = d)

lemma mem_degBox {N d : ℕ} {α : Fin N → ℕ} :
    α ∈ degBox N d ↔ udeg α ≤ d := by
  simp only [degBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [udeg] at h
    omega

lemma mem_degEq {N d : ℕ} {α : Fin N → ℕ} :
    α ∈ degEq N d ↔ udeg α = d := by
  simp only [degEq, Finset.mem_filter, mem_degBox]
  exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩

variable (K : Type) [Field K] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra K 𝔤]

noncomputable def adOp (z : 𝔤) :
    UniversalEnvelopingAlgebra K 𝔤 →ₗ[K] UniversalEnvelopingAlgebra K 𝔤 where
  toFun a := UniversalEnvelopingAlgebra.ι K z * a - a * UniversalEnvelopingAlgebra.ι K z
  map_add' x y := by rw [mul_add, add_mul]; abel
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

lemma adOp_apply (z : 𝔤) (a : UniversalEnvelopingAlgebra K 𝔤) :
    adOp K 𝔤 z a = UniversalEnvelopingAlgebra.ι K z * a - a * UniversalEnvelopingAlgebra.ι K z :=
  rfl

lemma adOp_one (z : 𝔤) : adOp K 𝔤 z 1 = 0 := by
  simp [adOp]

lemma adOp_mul (z : 𝔤) (a b : UniversalEnvelopingAlgebra K 𝔤) :
    adOp K 𝔤 z (a * b) = adOp K 𝔤 z a * b + a * adOp K 𝔤 z b := by
  simp only [adOp_apply, sub_mul, mul_sub, mul_assoc]
  abel

variable [HasLieBasis K 𝔤]

lemma uFilt_repr_sum {d : ℕ} {a : UniversalEnvelopingAlgebra K 𝔤} (ha : a ∈ uFilt K 𝔤 d) :
    a = ∑ α ∈ degBox (dimL K 𝔤) d, (pbwBasis K 𝔤).repr a α • umon K 𝔤 α := by
  have hsum := ((pbwBasis K 𝔤).linearCombination_repr a).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
  calc a = ∑ α ∈ ((pbwBasis K 𝔤).repr a).support, (pbwBasis K 𝔤).repr a α • pbwBasis K 𝔤 α := hsum
    _ = ∑ α ∈ ((pbwBasis K 𝔤).repr a).support, (pbwBasis K 𝔤).repr a α • umon K 𝔤 α := by
      refine Finset.sum_congr rfl fun α _ => by rw [pbwBasis_apply]
    _ = ∑ α ∈ degBox (dimL K 𝔤) d, (pbwBasis K 𝔤).repr a α • umon K 𝔤 α := by
      refine Finset.sum_subset ?_ ?_
      · intro α hα
        rw [mem_degBox]
        by_contra hgt
        have h0 := pbwBasis_repr_mem_uFilt K 𝔤 ha (not_le.mp hgt)
        exact (Finsupp.mem_support_iff.mp hα) h0
      · intro α _ hα
        rw [Finsupp.notMem_support_iff.mp hα, zero_smul]

lemma mem_uFilt_iff_repr {d : ℕ} {a : UniversalEnvelopingAlgebra K 𝔤} :
    a ∈ uFilt K 𝔤 d ↔ ∀ α : Fin (dimL K 𝔤) → ℕ, d < udeg α → (pbwBasis K 𝔤).repr a α = 0 := by
  constructor
  · intro ha α hα
    exact pbwBasis_repr_mem_uFilt K 𝔤 ha hα
  · intro h
    have hsum := ((pbwBasis K 𝔤).linearCombination_repr a).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
    rw [hsum]
    apply Submodule.sum_mem
    intro α hα
    rw [pbwBasis_apply]
    have hle : udeg α ≤ d := by
      by_contra hgt
      exact (Finsupp.mem_support_iff.mp hα) (h α (not_le.mp hgt))
    exact Submodule.smul_mem _ _ (umon_mem_uFilt K 𝔤 hle)

lemma adOp_ug (r i : Fin (dimL K 𝔤)) :
    adOp K 𝔤 (lBasis K 𝔤 r) (ug K 𝔤 i) =
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 r i k • ug K 𝔤 k :=
  ug_comm K 𝔤 r i

noncomputable def adLead (r : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) → ℕ) :
    UniversalEnvelopingAlgebra K 𝔤 :=
  ∑ i : Fin (dimL K 𝔤), ∑ k : Fin (dimL K 𝔤),
    ((α i : K) * sc K 𝔤 r i k) • umon K 𝔤 (Function.update α i (α i - 1) + Pi.single k 1)

lemma adLead_mem_uFilt (r : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) → ℕ) :
    adLead K 𝔤 r α ∈ uFilt K 𝔤 (udeg α) := by
  apply Submodule.sum_mem; intro i _
  apply Submodule.sum_mem; intro k _
  by_cases hi : α i = 0
  · simp [hi]
  · apply Submodule.smul_mem
    apply umon_mem_uFilt
    have h1 : udeg (Function.update α i (α i - 1) + Pi.single k 1) = udeg α := by
      have hs1 : udeg (Pi.single k 1 : Fin (dimL K 𝔤) → ℕ) = 1 := by simp [udeg]
      rw [udeg_add, hs1]
      have hupd : udeg (Function.update α i (α i - 1)) + 1 = udeg α := by
        simp only [udeg]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have herase : ∑ j ∈ Finset.univ.erase i, Function.update α i (α i - 1) j =
            ∑ j ∈ Finset.univ.erase i, α j :=
          Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [herase, Function.update_self]; omega
      omega
    exact le_of_eq h1

lemma adOp_umon_sub_adLead (r : Fin (dimL K 𝔤)) :
    ∀ (m : ℕ) (α : Fin (dimL K 𝔤) → ℕ), udeg α = m →
      adOp K 𝔤 (lBasis K 𝔤 r) (umon K 𝔤 α) - adLead K 𝔤 r α ∈ uFilt K 𝔤 (m - 1) ∧
      (m = 0 → adOp K 𝔤 (lBasis K 𝔤 r) (umon K 𝔤 α) - adLead K 𝔤 r α = 0) := by
  intro m
  induction m with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext j
      have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [udeg] at hα; simp only [Pi.zero_apply]; omega
    subst hα0
    have hlead0 : adLead K 𝔤 r 0 = 0 := by simp [adLead]
    rw [umon_zero, adOp_one, hlead0, sub_zero]
    exact ⟨zero_mem _, fun _ => rfl⟩
  | succ m ih =>
    intro α hα
    let T := Finset.univ.filter (fun j : Fin (dimL K 𝔤) => 0 < α j)
    have hT : T.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : udeg α = 0 := by
        apply Finset.sum_eq_zero; intro j _
        by_contra hne
        have hmem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
        rw [hemp] at hmem; simp at hmem
      omega
    let j := T.max' hT
    have hj_pos : 0 < α j := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
    let α' : Fin (dimL K 𝔤) → ℕ := Function.update α j (α j - 1)
    have hα_eq : α' + Pi.single j 1 = α := by
      ext t
      by_cases ht : t = j
      · subst ht; simp [α']; omega
      · simp [α', Function.update_of_ne ht, Pi.single_eq_of_ne ht]
    have hα'_deg : udeg α' = m := by
      have h1 : udeg α = udeg α' + 1 := by
        conv_lhs => rw [← hα_eq]
        have hs1 : udeg (Pi.single j 1 : Fin (dimL K 𝔤) → ℕ) = 1 := by simp [udeg]
        rw [udeg_add, hs1]
      omega
    have hα'_gt_j : ∀ t : Fin (dimL K 𝔤), j.1 < t.1 → t.1 < dimL K 𝔤 → α' t = 0 := by
      intro t ht _
      have hne : t ≠ j := fun h => Nat.ne_of_gt ht (congrArg Fin.val h)
      dsimp only [α']
      rw [Function.update_of_ne hne]
      by_contra hne0
      have htm : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne0⟩
      exact not_le_of_gt ht (Finset.le_max' T t htm)
    have hsplit : umon K 𝔤 α = umon K 𝔤 α' * ug K 𝔤 j := by
      have := umonAux_mul_ug_of_ge K 𝔤 α' j (dimL K 𝔤) le_rfl hα'_gt_j
      rw [if_pos j.2, hα_eq] at this
      exact this.symm
    rcases ih α' hα'_deg with ⟨hmem', hzero'⟩
    have hpart1 : (adOp K 𝔤 (lBasis K 𝔤 r) (umon K 𝔤 α') - adLead K 𝔤 r α') * ug K 𝔤 j ∈
        uFilt K 𝔤 m := by
      by_cases hm : m = 0
      · rw [hzero' hm, zero_mul]; exact zero_mem _
      · have := uFilt_mul_ug_mem K 𝔤 hmem' j
        exact uFilt_mono K 𝔤 (by omega) this
    have hpart2 : adLead K 𝔤 r α' * ug K 𝔤 j -
        ∑ i : Fin (dimL K 𝔤), ∑ k : Fin (dimL K 𝔤),
          ((α' i : K) * sc K 𝔤 r i k) • umon K 𝔤 (Function.update α i (α i - 1) + Pi.single k 1) ∈
        uFilt K 𝔤 m := by
      unfold adLead
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Submodule.sum_mem; intro i _
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Submodule.sum_mem; intro k _
      by_cases hi : α' i = 0
      · simp [hi]
      · have hdeg_le : udeg (Function.update α' i (α' i - 1) + Pi.single k 1) ≤ m := by
          have hs1 : udeg (Pi.single k 1 : Fin (dimL K 𝔤) → ℕ) = 1 := by simp [udeg]
          rw [udeg_add, hs1]
          have hupd : udeg (Function.update α' i (α' i - 1)) + 1 = udeg α' := by
            simp only [udeg]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have herase : ∑ t ∈ Finset.univ.erase i, Function.update α' i (α' i - 1) t =
                ∑ t ∈ Finset.univ.erase i, α' t :=
              Finset.sum_congr rfl fun t ht => Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
            rw [herase, Function.update_self]; omega
          omega
        have hexp : Function.update α' i (α' i - 1) + Pi.single k 1 + Pi.single j 1 =
            Function.update α i (α i - 1) + Pi.single k 1 := by
          rw [add_right_comm]
          congr 1
          ext t
          by_cases hti : t = i
          · subst hti
            by_cases hij : t = j
            · subst hij; simp [α'] at hi ⊢; omega
            · simp [α', Function.update_of_ne hij, Pi.single_eq_of_ne hij]
          · by_cases htj : t = j
            · subst htj
              simp [α', Function.update_of_ne hti]; omega
            · simp [α', Function.update_of_ne hti, Function.update_of_ne htj,
                Pi.single_eq_of_ne htj]
        rw [smul_mul_assoc, ← smul_sub]
        apply Submodule.smul_mem
        rw [← hexp]
        exact umon_mul_ug_sub_mem K 𝔤 m _ hdeg_le j
    have hpart3 : umon K 𝔤 α' * adOp K 𝔤 (lBasis K 𝔤 r) (ug K 𝔤 j) -
        ∑ k : Fin (dimL K 𝔤), sc K 𝔤 r j k • umon K 𝔤 (α' + Pi.single k 1) ∈
        uFilt K 𝔤 m := by
      rw [adOp_ug, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Submodule.sum_mem; intro k _
      rw [mul_smul_comm, ← smul_sub]
      apply Submodule.smul_mem
      exact umon_mul_ug_sub_mem K 𝔤 m α' (le_of_eq hα'_deg) k
    have hlead_split : adLead K 𝔤 r α =
        (∑ i : Fin (dimL K 𝔤), ∑ k : Fin (dimL K 𝔤),
          ((α' i : K) * sc K 𝔤 r i k) • umon K 𝔤 (Function.update α i (α i - 1) + Pi.single k 1)) +
        ∑ k : Fin (dimL K 𝔤), sc K 𝔤 r j k • umon K 𝔤 (α' + Pi.single k 1) := by
      unfold adLead
      have hsingle : ∑ k : Fin (dimL K 𝔤), sc K 𝔤 r j k • umon K 𝔤 (α' + Pi.single k 1) =
          ∑ i : Fin (dimL K 𝔤), if i = j then
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 r i k • umon K 𝔤 (Function.update α i (α i - 1) + Pi.single k 1)
          else 0 := by
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← add_smul]
        congr 1
        have hcast : ((α' j : ℕ) : K) + 1 = (α j : K) := by
          have hnat : α' j + 1 = α j := by simp [α']; omega
          rw [← Nat.cast_one, ← Nat.cast_add]
          exact congrArg Nat.cast hnat
        rw [← hcast]; ring
      · rw [if_neg hij, add_zero]
        have heq : α' i = α i := Function.update_of_ne hij _ _
        simp [heq]
    have hid : adOp K 𝔤 (lBasis K 𝔤 r) (umon K 𝔤 α) - adLead K 𝔤 r α =
        (adOp K 𝔤 (lBasis K 𝔤 r) (umon K 𝔤 α') - adLead K 𝔤 r α') * ug K 𝔤 j +
        (adLead K 𝔤 r α' * ug K 𝔤 j -
          ∑ i : Fin (dimL K 𝔤), ∑ k : Fin (dimL K 𝔤),
            ((α' i : K) * sc K 𝔤 r i k) • umon K 𝔤 (Function.update α i (α i - 1) + Pi.single k 1)) +
        (umon K 𝔤 α' * adOp K 𝔤 (lBasis K 𝔤 r) (ug K 𝔤 j) -
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 r j k • umon K 𝔤 (α' + Pi.single k 1)) := by
      rw [hsplit, adOp_mul, hlead_split, sub_mul]
      abel
    refine ⟨?_, fun h => by omega⟩
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1, hid]
    exact add_mem (add_mem hpart1 hpart2) hpart3

lemma adOp_basis_mem_uFilt {d : ℕ} (r : Fin (dimL K 𝔤))
    {a : UniversalEnvelopingAlgebra K 𝔤} (ha : a ∈ uFilt K 𝔤 d) :
    adOp K 𝔤 (lBasis K 𝔤 r) a ∈ uFilt K 𝔤 d := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, hα, rfl⟩
    have hsub := (adOp_umon_sub_adLead K 𝔤 r (udeg α) α rfl).1
    have hlead := adLead_mem_uFilt K 𝔤 r α
    have heq : adOp K 𝔤 (lBasis K 𝔤 r) (umon K 𝔤 α) =
        (adOp K 𝔤 (lBasis K 𝔤 r) (umon K 𝔤 α) - adLead K 𝔤 r α) + adLead K 𝔤 r α := by abel
    rw [heq]
    exact add_mem (uFilt_mono K 𝔤 (by omega) hsub) (uFilt_mono K 𝔤 hα hlead)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma adOp_mem_uFilt {d : ℕ} (z : 𝔤) {a : UniversalEnvelopingAlgebra K 𝔤} (ha : a ∈ uFilt K 𝔤 d) :
    adOp K 𝔤 z a ∈ uFilt K 𝔤 d := by
  have hz : z = ∑ r : Fin (dimL K 𝔤), (lBasis K 𝔤).repr z r • lBasis K 𝔤 r :=
    ((lBasis K 𝔤).sum_repr z).symm
  have had : adOp K 𝔤 z a =
      ∑ r : Fin (dimL K 𝔤), (lBasis K 𝔤).repr z r • adOp K 𝔤 (lBasis K 𝔤 r) a := by
    rw [adOp_apply]
    conv_lhs => rw [hz]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rfl
  rw [had]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (adOp_basis_mem_uFilt K 𝔤 r ha)

noncomputable def symMap (d : ℕ) :
    UniversalEnvelopingAlgebra K 𝔤 →ₗ[K] MvPolynomial (Fin (dimL K 𝔤)) K where
  toFun a := ∑ α ∈ degEq (dimL K 𝔤) d,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) ((pbwBasis K 𝔤).repr a α)
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul]

lemma symMap_coeff (d : ℕ) (a : UniversalEnvelopingAlgebra K 𝔤) (β : Fin (dimL K 𝔤) →₀ ℕ) :
    (symMap K 𝔤 d a).coeff β =
      if udeg (fun i => β i) = d then (pbwBasis K 𝔤).repr a (fun i => β i) else 0 := by
  simp only [symMap, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  let α₀ : Fin (dimL K 𝔤) → ℕ := fun i => β i
  have hsymm : Finsupp.equivFunOnFinite.symm α₀ = β := by ext i; rfl
  by_cases hdeg : udeg α₀ = d
  · rw [if_pos hdeg, Finset.sum_eq_single α₀]
    · rw [if_pos hsymm]
    · intro α _ hne
      have : Finsupp.equivFunOnFinite.symm α ≠ β := by
        intro heq; apply hne
        exact funext fun i => by simpa [α₀] using congrFun (congrArg DFunLike.coe heq) i
      rw [if_neg this]
    · intro hnot; exact absurd (mem_degEq.mpr hdeg) hnot
  · rw [if_neg hdeg]
    apply Finset.sum_eq_zero; intro α hα
    have hne : Finsupp.equivFunOnFinite.symm α ≠ β := by
      intro heq
      have hαeq : α = α₀ := funext fun i => by
        simpa [α₀] using congrFun (congrArg DFunLike.coe heq) i
      exact hdeg (hαeq ▸ mem_degEq.mp hα)
    rw [if_neg hne]

lemma symMap_isHomogeneous (d : ℕ) (a : UniversalEnvelopingAlgebra K 𝔤) :
    (symMap K 𝔤 d a).IsHomogeneous d := by
  intro β hβ
  rw [symMap_coeff] at hβ
  have hdeg : udeg (fun i => β i) = d := by
    by_contra hne; exact hβ (if_neg hne)
  rw [← hdeg]
  simp only [Finsupp.weight, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply,
    Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum, udeg]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi

lemma symMap_umon (d : ℕ) (α : Fin (dimL K 𝔤) → ℕ) :
    symMap K 𝔤 d (umon K 𝔤 α) =
      if udeg α = d then MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 else 0 := by
  ext β
  rw [symMap_coeff]
  rw [← pbwBasis_apply K 𝔤 α, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : udeg α = d
  · rw [if_pos h, MvPolynomial.coeff_monomial]
    by_cases hβα : α = fun i => β i
    · have hsymm : Finsupp.equivFunOnFinite.symm α = β := by ext i; exact congrFun hβα i
      rw [if_pos (by rw [← hβα]; exact h), if_pos hβα, if_pos hsymm]
    · have hsymm : Finsupp.equivFunOnFinite.symm α ≠ β := fun heq => hβα (funext fun i => by
        simpa using congrFun (congrArg DFunLike.coe heq) i)
      by_cases hd : udeg (fun i => β i) = d
      · rw [if_pos hd, if_neg hβα, if_neg hsymm]
      · rw [if_neg hd, if_neg hsymm]
  · rw [if_neg h, MvPolynomial.coeff_zero]
    by_cases hd : udeg (fun i => β i) = d
    · rw [if_pos hd]
      have hne : α ≠ fun i => β i := fun heq => h (heq ▸ hd)
      rw [if_neg hne]
    · rw [if_neg hd]

lemma symMap_eq_zero_of_lt {d d' : ℕ} (hlt : d' < d)
    {a : UniversalEnvelopingAlgebra K 𝔤} (ha : a ∈ uFilt K 𝔤 d') :
    symMap K 𝔤 d a = 0 := by
  ext β
  rw [symMap_coeff, MvPolynomial.coeff_zero]
  split_ifs with h
  · exact pbwBasis_repr_mem_uFilt K 𝔤 ha (by omega)
  · rfl

lemma symMap_eq_zero_iff {d : ℕ} {a : UniversalEnvelopingAlgebra K 𝔤} (ha : a ∈ uFilt K 𝔤 d) :
    symMap K 𝔤 d a = 0 ↔ (d = 0 ∧ a = 0) ∨ (1 ≤ d ∧ a ∈ uFilt K 𝔤 (d - 1)) := by
  constructor
  · intro h0
    by_cases hd : d = 0
    · left; refine ⟨hd, ?_⟩
      apply (pbwBasis K 𝔤).repr.injective
      ext α
      rw [map_zero, Finsupp.zero_apply]
      by_cases hα : udeg α = 0
      · have hc := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α)) h0
        rw [symMap_coeff, MvPolynomial.coeff_zero] at hc
        have heq : (fun i => (Finsupp.equivFunOnFinite.symm α) i) = α := rfl
        simpa [heq, hα, hd] using hc
      · exact pbwBasis_repr_mem_uFilt K 𝔤 ha (by omega)
    · right; refine ⟨by omega, ?_⟩
      rw [mem_uFilt_iff_repr]
      intro α hα
      by_cases hlt : d < udeg α
      · exact pbwBasis_repr_mem_uFilt K 𝔤 ha hlt
      · have heq : udeg α = d := by omega
        have hc := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α)) h0
        rw [symMap_coeff, MvPolynomial.coeff_zero] at hc
        have hf : (fun i => (Finsupp.equivFunOnFinite.symm α) i) = α := rfl
        simpa [hf, heq] using hc
  · rintro (⟨_, rfl⟩ | ⟨h1, hmem⟩)
    · simp
    · exact symMap_eq_zero_of_lt K 𝔤 (by omega) hmem

lemma symMap_surjective (d : ℕ) (P : MvPolynomial (Fin (dimL K 𝔤)) K) (hP : P.IsHomogeneous d) :
    ∃ u ∈ uFilt K 𝔤 d, symMap K 𝔤 d u = P := by
  let u : UniversalEnvelopingAlgebra K 𝔤 :=
    ∑ α ∈ degEq (dimL K 𝔤) d, P.coeff (Finsupp.equivFunOnFinite.symm α) • umon K 𝔤 α
  refine ⟨u, ?_, ?_⟩
  · apply Submodule.sum_mem; intro α hα
    exact Submodule.smul_mem _ _ (umon_mem_uFilt K 𝔤 (le_of_eq (mem_degEq.mp hα)))
  · ext β
    simp only [u, map_sum, map_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hdeg : udeg (fun i => β i) = d
    · let α₀ : Fin (dimL K 𝔤) → ℕ := fun i => β i
      have hsymm : Finsupp.equivFunOnFinite.symm α₀ = β := by ext i; rfl
      rw [Finset.sum_eq_single α₀]
      · rw [symMap_umon, if_pos hdeg, MvPolynomial.coeff_monomial, if_pos hsymm, hsymm, mul_one]
      · intro α hα hne
        rw [symMap_umon, if_pos (mem_degEq.mp hα), MvPolynomial.coeff_monomial]
        have hns : Finsupp.equivFunOnFinite.symm α ≠ β := fun heq => hne (funext fun i => by
          simpa [α₀] using congrFun (congrArg DFunLike.coe heq) i)
        rw [if_neg hns, mul_zero]
      · intro hnot; exact absurd (mem_degEq.mpr hdeg) hnot
    · have hP0 : P.coeff β = 0 := by
        by_contra hne
        have hw := hP hne
        have hsum : udeg (fun i => β i) = Finsupp.weight 1 β := by
          simp only [Finsupp.weight, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply,
            Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum, udeg]
          exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
            Finsupp.notMem_support_iff.mp hi).symm
        exact hdeg (hsum.trans hw)
      rw [hP0]
      apply Finset.sum_eq_zero; intro α hα
      rw [symMap_umon, if_pos (mem_degEq.mp hα), MvPolynomial.coeff_monomial]
      have hns : Finsupp.equivFunOnFinite.symm α ≠ β := fun heq => by
        have hαeq : α = fun i => β i := funext fun i => by
          simpa using congrFun (congrArg DFunLike.coe heq) i
        exact hdeg (hαeq ▸ mem_degEq.mp hα)
      rw [if_neg hns, mul_zero]

lemma symMap_mul {d₁ d₂ : ℕ} {a b : UniversalEnvelopingAlgebra K 𝔤}
    (ha : a ∈ uFilt K 𝔤 d₁) (hb : b ∈ uFilt K 𝔤 d₂) :
    symMap K 𝔤 (d₁ + d₂) (a * b) = symMap K 𝔤 d₁ a * symMap K 𝔤 d₂ b := by
  rw [uFilt_repr_sum K 𝔤 ha, uFilt_repr_sum K 𝔤 hb]
  rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [Finset.mul_sum, map_sum, map_smul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm]
  congr 2
  have hαle : udeg α ≤ d₁ := mem_degBox.mp hα
  have hβle : udeg β ≤ d₂ := mem_degBox.mp hβ
  have hsub := umon_mul_sub_mem K 𝔤 α β
  have hsym_sub : symMap K 𝔤 (d₁ + d₂) (umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β)) = 0 := by
    by_cases h0 : udeg α + udeg β = 0
    · rw [hsub.2 h0, map_zero]
    · exact symMap_eq_zero_of_lt K 𝔤 (by omega) hsub.1
  have hsym_eq : symMap K 𝔤 (d₁ + d₂) (umon K 𝔤 α * umon K 𝔤 β) =
      symMap K 𝔤 (d₁ + d₂) (umon K 𝔤 (α + β)) :=
    sub_eq_zero.mp (by rw [← map_sub, hsym_sub])
  rw [hsym_eq, symMap_umon, symMap_umon, symMap_umon, udeg_add]
  by_cases h1 : udeg α = d₁
  · by_cases h2 : udeg β = d₂
    · rw [if_pos (by omega), if_pos h1, if_pos h2, MvPolynomial.monomial_mul, mul_one]
      have hadd : Finsupp.equivFunOnFinite.symm (α + β) =
          Finsupp.equivFunOnFinite.symm α + Finsupp.equivFunOnFinite.symm β := by
        ext i; rfl
      rw [hadd]
    · rw [if_neg (by omega), if_pos h1, if_neg h2, mul_zero]
  · rw [if_neg (by omega), if_neg h1, zero_mul]

noncomputable def lieDeriv {N : ℕ} {R : Type} [CommRing R]
    (s : Fin N → Fin N → Fin N → R) (r : Fin N) :
    MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R :=
  ∑ i : Fin N,
    (LinearMap.mulLeft R (∑ k : Fin N, s r i k • MvPolynomial.X k)).comp
      (MvPolynomial.pderiv i).toLinearMap

lemma lieDeriv_apply {N : ℕ} {R : Type} [CommRing R]
    (s : Fin N → Fin N → Fin N → R) (r : Fin N) (P : MvPolynomial (Fin N) R) :
    lieDeriv s r P =
      ∑ i : Fin N, (∑ k : Fin N, s r i k • MvPolynomial.X k) * MvPolynomial.pderiv i P := by
  simp [lieDeriv, LinearMap.sum_apply]

lemma lieDeriv_mul {N : ℕ} {R : Type} [CommRing R]
    (s : Fin N → Fin N → Fin N → R) (r : Fin N) (P Q : MvPolynomial (Fin N) R) :
    lieDeriv s r (P * Q) = lieDeriv s r P * Q + P * lieDeriv s r Q := by
  simp only [lieDeriv_apply, MvPolynomial.pderiv_mul]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma lieDeriv_pow {N : ℕ} {R : Type} [CommRing R]
    (s : Fin N → Fin N → Fin N → R) (r : Fin N) (P : MvPolynomial (Fin N) R) (k : ℕ) :
    lieDeriv s r (P ^ k) = (k : R) • (P ^ (k - 1) * lieDeriv s r P) := by
  induction k with
  | zero =>
    simp [lieDeriv_apply]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ, lieDeriv_mul, ih]
      have h1 : k + 1 + 1 - 1 = k + 1 := by omega
      have h2 : k + 1 - 1 = k := by omega
      rw [h1, h2]
      simp only [MvPolynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_add, map_one, pow_succ]
      ring

lemma lieDeriv_monomial {N : ℕ} {R : Type} [CommRing R]
    (s : Fin N → Fin N → Fin N → R) (r : Fin N) (β : Fin N →₀ ℕ) (c : R) :
    lieDeriv s r (MvPolynomial.monomial β c) =
      ∑ i : Fin N, ∑ k : Fin N,
        (c * (β i : R) * s r i k) • MvPolynomial.monomial (β - Finsupp.single i 1 + Finsupp.single k 1) 1 := by
  rw [lieDeriv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_monomial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.smul_monomial,
    MvPolynomial.smul_monomial, smul_eq_mul, smul_eq_mul, add_comm (Finsupp.single k 1)]
  congr 1; ring

lemma lieDeriv_map {N : ℕ} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (sR : Fin N → Fin N → Fin N → R) (sS : Fin N → Fin N → Fin N → S)
    (hs : ∀ r i k, sS r i k = φ (sR r i k)) (r : Fin N) (P : MvPolynomial (Fin N) R) :
    lieDeriv sS r (MvPolynomial.map φ P) = MvPolynomial.map φ (lieDeriv sR r P) := by
  simp only [lieDeriv_apply, map_sum, map_mul, MvPolynomial.pderiv_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, hs]

lemma symMap_adOp {d : ℕ} (r : Fin (dimL K 𝔤))
    {a : UniversalEnvelopingAlgebra K 𝔤} (ha : a ∈ uFilt K 𝔤 d) :
    symMap K 𝔤 d (adOp K 𝔤 (lBasis K 𝔤 r) a) = lieDeriv (sc K 𝔤) r (symMap K 𝔤 d a) := by
  rw [uFilt_repr_sum K 𝔤 ha]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun α hα => ?_
  congr 1
  have hαle : udeg α ≤ d := mem_degBox.mp hα
  by_cases hdeg : udeg α = d
  · have hsub := adOp_umon_sub_adLead K 𝔤 r (udeg α) α rfl
    have hsym_sub : symMap K 𝔤 d (adOp K 𝔤 (lBasis K 𝔤 r) (umon K 𝔤 α) - adLead K 𝔤 r α) = 0 := by
      by_cases h0 : udeg α = 0
      · rw [hsub.2 h0, map_zero]
      · exact symMap_eq_zero_of_lt K 𝔤 (by omega) hsub.1
    have hsym_eq : symMap K 𝔤 d (adOp K 𝔤 (lBasis K 𝔤 r) (umon K 𝔤 α)) =
        symMap K 𝔤 d (adLead K 𝔤 r α) :=
      sub_eq_zero.mp (by rw [← map_sub, hsym_sub])
    rw [hsym_eq, symMap_umon, if_pos hdeg, lieDeriv_monomial]
    unfold adLead
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hi : α i = 0
    · have h0 : (Finsupp.equivFunOnFinite.symm α) i = 0 := hi
      simp [hi, h0]
    · have hupd_deg : udeg (Function.update α i (α i - 1) + Pi.single k 1) = d := by
        have hs1 : udeg (Pi.single k 1 : Fin (dimL K 𝔤) → ℕ) = 1 := by simp [udeg]
        rw [udeg_add, hs1]
        have hupd : udeg (Function.update α i (α i - 1)) + 1 = udeg α := by
          simp only [udeg]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have herase : ∑ t ∈ Finset.univ.erase i, Function.update α i (α i - 1) t =
              ∑ t ∈ Finset.univ.erase i, α t :=
            Finset.sum_congr rfl fun t ht => Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
          rw [herase, Function.update_self]; omega
        omega
      rw [symMap_umon, if_pos hupd_deg, one_mul]
      have hexp : Finsupp.equivFunOnFinite.symm (Function.update α i (α i - 1) + Pi.single k 1) =
          Finsupp.equivFunOnFinite.symm α - Finsupp.single i 1 + Finsupp.single k 1 := by
        ext t
        change ((Function.update α i (α i - 1) + Pi.single k 1 : Fin (dimL K 𝔤) → ℕ) t) =
          α t - Finsupp.single i 1 t + Finsupp.single k 1 t
        simp only [Pi.add_apply]
        by_cases htk : t = k <;> by_cases hti : t = i
        · subst htk; subst hti; simp
        · subst htk; simp [Function.update_of_ne hti, Finsupp.single_eq_of_ne hti]
        · subst hti; simp [Pi.single_eq_of_ne htk, Finsupp.single_eq_of_ne htk]
        · simp [Function.update_of_ne hti, Pi.single_eq_of_ne htk,
            Finsupp.single_eq_of_ne hti, Finsupp.single_eq_of_ne htk]
      rw [hexp]
      rfl
  · have hlt : udeg α < d := by omega
    rw [symMap_umon, if_neg hdeg, map_zero]
    exact symMap_eq_zero_of_lt K 𝔤 hlt (adOp_basis_mem_uFilt K 𝔤 r (umon_mem_uFilt K 𝔤 le_rfl))

end SymAndAd

section BaseChange

def UeaQWrap (K : Type) [Field K] [CharZero K] (n : ℕ) : Type :=
  UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K)

noncomputable instance instRingUeaQWrap (K : Type) [Field K] [CharZero K] (n : ℕ) :
    Ring (UeaQWrap K n) :=
  inferInstanceAs (Ring (UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K)))

noncomputable instance instModuleQUeaQWrap (K : Type) [Field K] [CharZero K] (n : ℕ) :
    Module ℚ (UeaQWrap K n) :=
  Module.compHom (UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K))
    (algebraMap ℚ K)

noncomputable instance instAlgebraQUeaQWrap (K : Type) [Field K] [CharZero K] (n : ℕ) :
    Algebra ℚ (UeaQWrap K n) where
  algebraMap :=
    (algebraMap K (UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K))).comp
      (algebraMap ℚ K)
  commutes' q x := by
    let x' : UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K) := x
    exact Algebra.commutes (algebraMap ℚ K q) x'
  smul_def' q x := by
    let x' : UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K) := x
    exact Algebra.smul_def (algebraMap ℚ K q) x'

noncomputable instance instLieRingUeaQWrap (K : Type) [Field K] [CharZero K] (n : ℕ) :
    LieRing (UeaQWrap K n) :=
  LieRing.ofAssociativeRing

noncomputable instance instLieAlgebraQUeaQWrap (K : Type) [Field K] [CharZero K] (n : ℕ) :
    LieAlgebra ℚ (UeaQWrap K n) :=
  LieAlgebra.ofAssociativeAlgebra

noncomputable def spToUeaQWrap (K : Type) [Field K] [CharZero K] (n : ℕ) :
    LieHom ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) (UeaQWrap K n) where
  toFun X := ∑ i : Fin (spDim n),
    ((spBasis ℚ n).repr X i : K) • ug K (LieAlgebra.Symplectic.sp (Fin n) K) i
  map_add' X Y := by
    change (∑ i : Fin (spDim n), (((spBasis ℚ n).repr (X + Y) i : ℚ) : K) •
        ug K (LieAlgebra.Symplectic.sp (Fin n) K) i) =
      (∑ i : Fin (spDim n), (((spBasis ℚ n).repr X i : ℚ) : K) •
        ug K (LieAlgebra.Symplectic.sp (Fin n) K) i) +
      (∑ i : Fin (spDim n), (((spBasis ℚ n).repr Y i : ℚ) : K) •
        ug K (LieAlgebra.Symplectic.sp (Fin n) K) i)
    simp only [map_add, Finsupp.add_apply, Rat.cast_add, add_smul, Finset.sum_add_distrib]
  map_smul' q X := by
    change (∑ i : Fin (spDim n), (((spBasis ℚ n).repr (q • X) i : ℚ) : K) •
        ug K (LieAlgebra.Symplectic.sp (Fin n) K) i) =
      (algebraMap ℚ K q) • (∑ i : Fin (spDim n), (((spBasis ℚ n).repr X i : ℚ) : K) •
        ug K (LieAlgebra.Symplectic.sp (Fin n) K) i)
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Rat.cast_mul, eq_ratCast,
      Finset.smul_sum, smul_smul]
  map_lie' := by
    intro X Y
    change (∑ k : Fin (spDim n), (((spBasis ℚ n).repr ⁅X, Y⁆ k : ℚ) : K) •
        ug K (LieAlgebra.Symplectic.sp (Fin n) K) k) =
      (∑ i : Fin (spDim n), (((spBasis ℚ n).repr X i : ℚ) : K) •
        ug K (LieAlgebra.Symplectic.sp (Fin n) K) i) *
      (∑ j : Fin (spDim n), (((spBasis ℚ n).repr Y j : ℚ) : K) •
        ug K (LieAlgebra.Symplectic.sp (Fin n) K) j) -
      (∑ j : Fin (spDim n), (((spBasis ℚ n).repr Y j : ℚ) : K) •
        ug K (LieAlgebra.Symplectic.sp (Fin n) K) j) *
      (∑ i : Fin (spDim n), (((spBasis ℚ n).repr X i : ℚ) : K) •
        ug K (LieAlgebra.Symplectic.sp (Fin n) K) i)
    have hX : X = ∑ i, (spBasis ℚ n).repr X i • spBasis ℚ n i := ((spBasis ℚ n).sum_repr X).symm
    have hY : Y = ∑ j, (spBasis ℚ n).repr Y j • spBasis ℚ n j := ((spBasis ℚ n).sum_repr Y).symm
    have hXY : ⁅X, Y⁆ = ∑ i, ∑ j, ((spBasis ℚ n).repr X i * (spBasis ℚ n).repr Y j) •
        ⁅spBasis ℚ n i, spBasis ℚ n j⁆ := by
      conv_lhs => rw [hX, hY]
      rw [sum_lie]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lie_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_lie, lie_smul, smul_smul]
    rw [hXY]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Rat.cast_sum, Rat.cast_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    have hswap : (∑ i, ∑ k, ∑ j,
        ((((spBasis ℚ n).repr X i : ℚ) : K) * (((spBasis ℚ n).repr Y j : ℚ) : K) *
          (((spBasis ℚ n).repr ⁅spBasis ℚ n i, spBasis ℚ n j⁆ k : ℚ) : K)) •
          ug K (LieAlgebra.Symplectic.sp (Fin n) K) k) =
        ∑ i, ∑ j, ∑ k,
        ((((spBasis ℚ n).repr X i : ℚ) : K) * (((spBasis ℚ n).repr Y j : ℚ) : K) *
          (((spBasis ℚ n).repr ⁅spBasis ℚ n i, spBasis ℚ n j⁆ k : ℚ) : K)) •
          ug K (LieAlgebra.Symplectic.sp (Fin n) K) k :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hswap]
    have hrhs :
        (∑ i, (((spBasis ℚ n).repr X i : ℚ) : K) • ug K (LieAlgebra.Symplectic.sp (Fin n) K) i) *
          (∑ j, (((spBasis ℚ n).repr Y j : ℚ) : K) • ug K (LieAlgebra.Symplectic.sp (Fin n) K) j) -
        (∑ j, (((spBasis ℚ n).repr Y j : ℚ) : K) • ug K (LieAlgebra.Symplectic.sp (Fin n) K) j) *
          (∑ i, (((spBasis ℚ n).repr X i : ℚ) : K) • ug K (LieAlgebra.Symplectic.sp (Fin n) K) i) =
        ∑ i, ∑ j, ((((spBasis ℚ n).repr X i : ℚ) : K) * (((spBasis ℚ n).repr Y j : ℚ) : K)) •
          (ug K (LieAlgebra.Symplectic.sp (Fin n) K) i * ug K (LieAlgebra.Symplectic.sp (Fin n) K) j -
           ug K (LieAlgebra.Symplectic.sp (Fin n) K) j * ug K (LieAlgebra.Symplectic.sp (Fin n) K) i) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
        mul_comm (((spBasis ℚ n).repr Y j : ℚ) : K), ← smul_sub]
    rw [hrhs]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ug_comm K (LieAlgebra.Symplectic.sp (Fin n) K) i j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]
    congr 2
    exact (spBasis_sc_ratCast K n i j k).symm

noncomputable def ueaBaseChangeAlg (K : Type) [Field K] [CharZero K] (n : ℕ) :
    UniversalEnvelopingAlgebra ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) →ₐ[ℚ] UeaQWrap K n :=
  UniversalEnvelopingAlgebra.lift ℚ (spToUeaQWrap K n)

noncomputable def ueaBaseChange (K : Type) [Field K] [CharZero K] (n : ℕ) :
    UniversalEnvelopingAlgebra ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) →+*
      UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K) where
  toFun x := ueaBaseChangeAlg K n x
  map_one' := (ueaBaseChangeAlg K n).map_one
  map_mul' x y := (ueaBaseChangeAlg K n).map_mul x y
  map_zero' := (ueaBaseChangeAlg K n).map_zero
  map_add' x y := (ueaBaseChangeAlg K n).map_add x y

lemma ueaBaseChange_smul (K : Type) [Field K] [CharZero K] (n : ℕ) (q : ℚ)
    (x : UniversalEnvelopingAlgebra ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ)) :
    ueaBaseChange K n (q • x) = (q : K) • ueaBaseChange K n x := by
  have h : ueaBaseChangeAlg K n (q • x) = q • ueaBaseChangeAlg K n x :=
    map_smul (ueaBaseChangeAlg K n) q x
  change ueaBaseChange K n (q • x) = (algebraMap ℚ K q) • ueaBaseChange K n x at h
  simpa [eq_ratCast] using h

lemma ueaBaseChange_ug (K : Type) [Field K] [CharZero K] (n : ℕ)
    (i : Fin (spDim n)) :
    ueaBaseChange K n (ug ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) i) =
      ug K (LieAlgebra.Symplectic.sp (Fin n) K) i := by
  have h : ueaBaseChangeAlg K n (UniversalEnvelopingAlgebra.ι ℚ (spBasis ℚ n i)) =
      spToUeaQWrap K n (spBasis ℚ n i) := by
    simp [ueaBaseChangeAlg]
  change (ueaBaseChangeAlg K n (UniversalEnvelopingAlgebra.ι ℚ (spBasis ℚ n i)) :
    UeaQWrap K n) = ug K (LieAlgebra.Symplectic.sp (Fin n) K) i
  rw [h]
  change ∑ j : Fin (spDim n),
    ((spBasis ℚ n).repr (spBasis ℚ n i) j : K) • ug K (LieAlgebra.Symplectic.sp (Fin n) K) j = _
  rw [Finset.sum_eq_single i]
  · simp [Module.Basis.repr_self]
  · intro j _ hne
    simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma ueaBaseChange_umon (K : Type) [Field K] [CharZero K] (n : ℕ)
    (α : Fin (spDim n) → ℕ) :
    ueaBaseChange K n (umon ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) α) =
      umon K (LieAlgebra.Symplectic.sp (Fin n) K) α := by
  have haux : ∀ (k : ℕ) (hk : k ≤ spDim n),
      ueaBaseChange K n (umonAux ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) α k hk) =
        umonAux K (LieAlgebra.Symplectic.sp (Fin n) K) α k hk := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (ueaBaseChange K n).map_one
    | succ k ih =>
      intro hk
      change ueaBaseChange K n
        (umonAux ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) α k (Nat.le_of_succ_le hk) *
          ug ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) ⟨k, Nat.lt_of_succ_le hk⟩ ^
            α ⟨k, Nat.lt_of_succ_le hk⟩) = _
      rw [map_mul, map_pow, ih (Nat.le_of_succ_le hk), ueaBaseChange_ug]
      rfl
  exact haux (spDim n) le_rfl

lemma ueaBaseChange_mem_uFilt (K : Type) [Field K] [CharZero K] (n d : ℕ)
    {x : UniversalEnvelopingAlgebra ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ)}
    (hx : x ∈ uFilt ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) d) :
    ueaBaseChange K n x ∈ uFilt K (LieAlgebra.Symplectic.sp (Fin n) K) d := by
  rw [uFilt_repr_sum ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) hx, map_sum]
  apply Submodule.sum_mem; intro α hα
  rw [ueaBaseChange_smul, ueaBaseChange_umon]
  exact Submodule.smul_mem _ _ (umon_mem_uFilt K (LieAlgebra.Symplectic.sp (Fin n) K) (mem_degBox.mp hα))

lemma pbwBasis_repr_ueaBaseChange (K : Type) [Field K] [CharZero K] (n : ℕ)
    (x : UniversalEnvelopingAlgebra ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ))
    (α : Fin (spDim n) → ℕ) :
    (pbwBasis K (LieAlgebra.Symplectic.sp (Fin n) K)).repr (ueaBaseChange K n x) α =
      (((pbwBasis ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ)).repr x α : ℚ) : K) := by
  rcases exists_mem_uFilt ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) x with ⟨d, hd⟩
  have hx := uFilt_repr_sum ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) hd
  conv_lhs => rw [hx]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ β ∈ degBox (spDim n) d,
      (pbwBasis K (LieAlgebra.Symplectic.sp (Fin n) K)).repr
        (ueaBaseChange K n ((pbwBasis ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ)).repr x β •
          umon ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) β)) α =
      if β = α then (((pbwBasis ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ)).repr x β : ℚ) : K) else 0 := by
    intro β _
    rw [ueaBaseChange_smul, ueaBaseChange_umon,
      ← pbwBasis_apply K (LieAlgebra.Symplectic.sp (Fin n) K), map_smul,
      Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    by_cases h : β = α
    · subst h; simp
    · simp [h]
  trans ∑ β ∈ degBox (spDim n) d,
      if β = α then (((pbwBasis ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ)).repr x β : ℚ) : K) else 0
  · exact Finset.sum_congr rfl hterm
  · by_cases hmem : α ∈ degBox (spDim n) d
    · rw [Finset.sum_ite_eq', if_pos hmem]
    · rw [Finset.sum_ite_eq', if_neg hmem]
      have hgt : d < udeg α := not_le.mp (fun h => hmem (mem_degBox.mpr h))
      rw [pbwBasis_repr_mem_uFilt ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) hd hgt, Rat.cast_zero]

lemma ueaBaseChange_adOp (K : Type) [Field K] [CharZero K] (n : ℕ)
    (r : Fin (spDim n))
    (x : UniversalEnvelopingAlgebra ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ)) :
    ueaBaseChange K n (adOp ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ) (spBasis ℚ n r) x) =
      adOp K (LieAlgebra.Symplectic.sp (Fin n) K) (spBasis K n r) (ueaBaseChange K n x) := by
  simp only [adOp_apply, map_sub, map_mul]
  have h1 : ueaBaseChange K n (UniversalEnvelopingAlgebra.ι ℚ (spBasis ℚ n r)) =
      UniversalEnvelopingAlgebra.ι K (spBasis K n r) := ueaBaseChange_ug K n r
  rw [h1]

end BaseChange

section CasimirReynolds

abbrev SpN (n : ℕ) : ℕ := spDim n

abbrev SpAlg (R : Type) [CommRing R] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) R

abbrev SpU (R : Type) [CommRing R] (n : ℕ) := UniversalEnvelopingAlgebra R (SpAlg R n)

noncomputable def spW (n : ℕ) (i : Fin (SpN n)) : ℚ := (spWeight ((spEquiv n).symm i) : ℚ)

noncomputable def spS (n : ℕ) (i : Fin (SpN n)) : ℤ := spSgn ((spEquiv n).symm i)

lemma spW_pos (n : ℕ) (i : Fin (SpN n)) : 0 < spW n i :=
  Nat.cast_pos.mpr (spWeight_pos _)

lemma spS_sq (n : ℕ) (i : Fin (SpN n)) : (spS n i) ^ 2 = 1 :=
  spSgn_sq _

lemma spS_mul_self_rat (n : ℕ) (i : Fin (SpN n)) : (spS n i : ℚ) * (spS n i : ℚ) = 1 := by
  exact_mod_cast spSgn_mul_self ((spEquiv n).symm i)

abbrev WordIdx (N d : ℕ) := Σ k : Fin (d + 1), (Fin k.1 → Fin N)

abbrev TLe (N d : ℕ) := WordIdx N d → ℚ

noncomputable def wordWeight (n d : ℕ) (idx : WordIdx (SpN n) d) : ℚ :=
  ∏ t : Fin idx.1.1, spW n (idx.2 t)

lemma wordWeight_pos (n d : ℕ) (idx : WordIdx (SpN n) d) : 0 < wordWeight n d idx :=
  Finset.prod_pos fun t _ => spW_pos n (idx.2 t)

noncomputable def tDot (n d : ℕ) (f g : TLe (SpN n) d) : ℚ :=
  ∑ idx : WordIdx (SpN n) d, wordWeight n d idx * f idx * g idx

lemma tDot_comm (n d : ℕ) (f g : TLe (SpN n) d) : tDot n d f g = tDot n d g f := by
  simp only [tDot]; refine Finset.sum_congr rfl fun _ _ => by ring

lemma tDot_add_left (n d : ℕ) (f₁ f₂ g : TLe (SpN n) d) :
    tDot n d (f₁ + f₂) g = tDot n d f₁ g + tDot n d f₂ g := by
  simp only [tDot, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma tDot_smul_left (n d : ℕ) (c : ℚ) (f g : TLe (SpN n) d) :
    tDot n d (c • f) g = c * tDot n d f g := by
  simp only [tDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma tDot_add_right (n d : ℕ) (f g₁ g₂ : TLe (SpN n) d) :
    tDot n d f (g₁ + g₂) = tDot n d f g₁ + tDot n d f g₂ := by
  rw [tDot_comm, tDot_add_left, tDot_comm n d g₁, tDot_comm n d g₂]

lemma tDot_smul_right (n d : ℕ) (c : ℚ) (f g : TLe (SpN n) d) :
    tDot n d f (c • g) = c * tDot n d f g := by
  rw [tDot_comm, tDot_smul_left, tDot_comm]

lemma tDot_self_nonneg (n d : ℕ) (f : TLe (SpN n) d) : 0 ≤ tDot n d f f := by
  apply Finset.sum_nonneg; intro idx _
  have hsq : 0 ≤ f idx * f idx := mul_self_nonneg (f idx)
  have hw := (wordWeight_pos n d idx).le
  have : wordWeight n d idx * f idx * f idx = wordWeight n d idx * (f idx * f idx) := by ring
  rw [this]
  exact mul_nonneg hw hsq

lemma tDot_self_eq_zero_iff (n d : ℕ) (f : TLe (SpN n) d) :
    tDot n d f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext idx
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (WordIdx (SpN n) d)),
        0 ≤ wordWeight n d j * f j * f j := fun j _ => by
      have : wordWeight n d j * f j * f j = wordWeight n d j * (f j * f j) := by ring
      rw [this]; exact mul_nonneg (wordWeight_pos n d j).le (mul_self_nonneg _)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h idx (Finset.mem_univ idx)
    have hmul : wordWeight n d idx * (f idx * f idx) = 0 := by linarith
    have hsq0 : f idx * f idx = 0 := (mul_eq_zero.mp hmul).resolve_left (wordWeight_pos n d idx).ne'
    exact mul_self_eq_zero.mp hsq0
  · rintro rfl; simp [tDot]

noncomputable def wordProdLen (n : ℕ) (k : ℕ) (v : Fin k → Fin (SpN n)) : SpU ℚ n :=
  (List.ofFn (fun t : Fin k => ug ℚ (SpAlg ℚ n) (v t))).prod

lemma wordProdLen_mem_uFilt (n : ℕ) : ∀ (k : ℕ) (v : Fin k → Fin (SpN n)),
    wordProdLen n k v ∈ uFilt ℚ (SpAlg ℚ n) k := by
  intro k
  induction k with
  | zero =>
    intro v
    simpa [wordProdLen] using one_mem_uFilt ℚ (SpAlg ℚ n) 0
  | succ k ih =>
    intro v
    rw [wordProdLen, List.ofFn_succ, List.prod_cons]
    have h1 : ug ℚ (SpAlg ℚ n) (v 0) ∈ uFilt ℚ (SpAlg ℚ n) 1 := ug_mem_uFilt ℚ (SpAlg ℚ n) (v 0)
    have h2 : wordProdLen n k (fun t => v t.succ) ∈ uFilt ℚ (SpAlg ℚ n) k := ih _
    have hmul := uFilt_mul_mem ℚ (SpAlg ℚ n) h1 h2
    exact uFilt_mono ℚ (SpAlg ℚ n) (by omega) hmul

private lemma list_ofFn_snoc {α : Type} :
    ∀ {m : ℕ} (v : Fin m → α) (a : α),
      List.ofFn (Fin.snoc (α := fun _ => α) v a) = List.ofFn v ++ [a] := by
  intro m
  induction m with
  | zero =>
    intro v a
    rw [List.ofFn_succ, List.ofFn_zero, List.ofFn_zero, List.nil_append]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  | succ m ih =>
    intro v a
    conv_lhs => rw [List.ofFn_succ]
    conv_rhs => rw [List.ofFn_succ, List.cons_append]
    have hhead : Fin.snoc (α := fun _ => α) v a 0 = v 0 := by
      have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
    have htail : (fun t : Fin (m + 1) => Fin.snoc (α := fun _ => α) v a t.succ) =
        Fin.snoc (α := fun _ => α) (fun t : Fin m => v t.succ) a := by
      ext t
      refine Fin.lastCases ?_ ?_ t
      · simp [Fin.snoc_last]
      · intro s
        rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [hhead, htail, ih]

lemma exists_wordProdLen_eq_umon (n : ℕ) :
    ∀ (m : ℕ) (α : Fin (SpN n) → ℕ), udeg α = m →
      ∃ v : Fin m → Fin (SpN n), wordProdLen n m v = umon ℚ (SpAlg ℚ n) α := by
  intro m
  induction m with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext j
      have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [udeg] at hα; simp only [Pi.zero_apply]; omega
    subst hα0
    refine ⟨Fin.elim0, ?_⟩
    simp [wordProdLen, umon_zero]
  | succ m ih =>
    intro α hα
    let T := Finset.univ.filter (fun j : Fin (SpN n) => 0 < α j)
    have hT : T.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : udeg α = 0 := by
        apply Finset.sum_eq_zero; intro j _
        by_contra hne
        have hmem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
        rw [hemp] at hmem; simp at hmem
      omega
    let j := T.max' hT
    have hj_pos : 0 < α j := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
    let α' : Fin (SpN n) → ℕ := Function.update α j (α j - 1)
    have hα_eq : α' + Pi.single j 1 = α := by
      ext t
      by_cases ht : t = j
      · subst ht; simp [α']; omega
      · simp [α', Function.update_of_ne ht, Pi.single_eq_of_ne ht]
    have hα'_deg : udeg α' = m := by
      have h1 : udeg α = udeg α' + 1 := by
        conv_lhs => rw [← hα_eq]
        have hs1 : udeg (Pi.single j 1 : Fin (SpN n) → ℕ) = 1 := by simp [udeg]
        rw [udeg_add, hs1]
      omega
    have hα'_gt_j : ∀ t : Fin (SpN n), j.1 < t.1 → t.1 < SpN n → α' t = 0 := by
      intro t ht _
      have hne : t ≠ j := fun h => Nat.ne_of_gt ht (congrArg Fin.val h)
      dsimp only [α']
      rw [Function.update_of_ne hne]
      by_contra hne0
      have htm : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne0⟩
      exact not_le_of_gt ht (Finset.le_max' T t htm)
    have hsplit : umon ℚ (SpAlg ℚ n) α = umon ℚ (SpAlg ℚ n) α' * ug ℚ (SpAlg ℚ n) j := by
      have := umonAux_mul_ug_of_ge ℚ (SpAlg ℚ n) α' j (SpN n) le_rfl hα'_gt_j
      rw [if_pos j.2, hα_eq] at this
      exact this.symm
    rcases ih α' hα'_deg with ⟨v', hv'⟩
    refine ⟨Fin.snoc (α := fun _ => Fin (SpN n)) v' j, ?_⟩
    have hfn : (fun t : Fin (m + 1) =>
          ug ℚ (SpAlg ℚ n) (Fin.snoc (α := fun _ => Fin (SpN n)) v' j t)) =
        Fin.snoc (α := fun _ => SpU ℚ n)
          (fun t : Fin m => ug ℚ (SpAlg ℚ n) (v' t)) (ug ℚ (SpAlg ℚ n) j) := by
      ext t
      refine Fin.lastCases ?_ ?_ t
      · simp [Fin.snoc_last]
      · intro s; simp [Fin.snoc_castSucc]
    rw [wordProdLen, hfn, list_ofFn_snoc, List.prod_append, List.prod_singleton]
    change wordProdLen n m v' * ug ℚ (SpAlg ℚ n) j = _
    rw [hv', hsplit]

lemma adOp_wordProdLen (n : ℕ) (r : Fin (SpN n)) :
    ∀ (k : ℕ) (v : Fin k → Fin (SpN n)),
      adOp ℚ (SpAlg ℚ n) (spBasis ℚ n r) (wordProdLen n k v) =
        ∑ t : Fin k, ∑ a : Fin (SpN n),
          sc ℚ (SpAlg ℚ n) r (v t) a • wordProdLen n k (Function.update v t a) := by
  intro k
  induction k with
  | zero =>
    intro v
    simp [wordProdLen, adOp_one]
  | succ k ih =>
    intro v
    rw [wordProdLen, List.ofFn_succ, List.prod_cons, adOp_mul]
    have h1 : adOp ℚ (SpAlg ℚ n) (spBasis ℚ n r) (ug ℚ (SpAlg ℚ n) (v 0)) *
        wordProdLen n k (fun t => v t.succ) =
        ∑ a : Fin (SpN n), sc ℚ (SpAlg ℚ n) r (v 0) a •
          wordProdLen n (k + 1) (Function.update v 0 a) := by
      change adOp ℚ (SpAlg ℚ n) (lBasis ℚ (SpAlg ℚ n) r) (ug ℚ (SpAlg ℚ n) (v 0)) * _ = _
      rw [adOp_ug, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_mul_assoc]
      congr 1
      have htail : (fun t : Fin k => ug ℚ (SpAlg ℚ n) (Function.update v 0 a t.succ)) =
          (fun t : Fin k => ug ℚ (SpAlg ℚ n) (v t.succ)) := by
        ext t; rw [Function.update_of_ne (Fin.succ_ne_zero t)]
      conv_rhs => rw [wordProdLen, List.ofFn_succ, List.prod_cons, Function.update_self, htail]
      rfl
    have h2 : ug ℚ (SpAlg ℚ n) (v 0) *
        adOp ℚ (SpAlg ℚ n) (spBasis ℚ n r) (wordProdLen n k (fun t => v t.succ)) =
        ∑ t : Fin k, ∑ a : Fin (SpN n), sc ℚ (SpAlg ℚ n) r (v t.succ) a •
          wordProdLen n (k + 1) (Function.update v t.succ a) := by
      rw [ih (fun t => v t.succ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_smul_comm]
      congr 1
      have htail : (fun s : Fin k => ug ℚ (SpAlg ℚ n) (Function.update v t.succ a s.succ)) =
          (fun s : Fin k => ug ℚ (SpAlg ℚ n) (Function.update (fun u => v u.succ) t a s)) := by
        ext s
        by_cases hs : s = t
        · subst hs; simp
        · simp [Function.update_of_ne hs, Function.update_of_ne (Fin.succ_injective _ |>.ne hs)]
      conv_rhs => rw [wordProdLen, List.ofFn_succ, List.prod_cons,
        Function.update_of_ne (Ne.symm (Fin.succ_ne_zero t)), htail]
      rfl
    change adOp ℚ (SpAlg ℚ n) (spBasis ℚ n r) (ug ℚ (SpAlg ℚ n) (v 0)) *
        wordProdLen n k (fun t => v t.succ) +
      ug ℚ (SpAlg ℚ n) (v 0) *
        adOp ℚ (SpAlg ℚ n) (spBasis ℚ n r) (wordProdLen n k (fun t => v t.succ)) = _
    rw [h1, h2, Fin.sum_univ_succ]

noncomputable def wordProd (n d : ℕ) (idx : WordIdx (SpN n) d) : SpU ℚ n :=
  wordProdLen n idx.1.1 idx.2

lemma wordProd_mem_uFilt (n d : ℕ) (idx : WordIdx (SpN n) d) :
    wordProd n d idx ∈ uFilt ℚ (SpAlg ℚ n) d :=
  uFilt_mono ℚ (SpAlg ℚ n) (Nat.le_of_lt_succ idx.1.2) (wordProdLen_mem_uFilt n idx.1.1 idx.2)

noncomputable def tQuot (n d : ℕ) :
    TLe (SpN n) d →ₗ[ℚ] uFilt ℚ (SpAlg ℚ n) d where
  toFun f := ⟨∑ idx : WordIdx (SpN n) d, f idx • wordProd n d idx,
    Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (wordProd_mem_uFilt n d idx)⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
      smul_smul]

lemma tQuot_surjective (n d : ℕ) : Function.Surjective (tQuot n d) := by
  intro ⟨x, hx⟩
  have hex : ∀ α ∈ degBox (SpN n) d, ∃ f : TLe (SpN n) d,
      (tQuot n d f).1 = umon ℚ (SpAlg ℚ n) α := by
    intro α hα
    have hle : udeg α ≤ d := mem_degBox.mp hα
    rcases exists_wordProdLen_eq_umon n (udeg α) α rfl with ⟨v, hv⟩
    let idx₀ : WordIdx (SpN n) d := ⟨⟨udeg α, Nat.lt_succ_of_le hle⟩, v⟩
    refine ⟨Pi.single idx₀ 1, ?_⟩
    simp only [tQuot, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single idx₀]
    · simp [idx₀, wordProd, hv]
    · intro idx _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ idx₀) h
  choose f hf using hex
  refine ⟨∑ α ∈ (degBox (SpN n) d).attach,
    (pbwBasis ℚ (SpAlg ℚ n)).repr x α.1 • f α.1 α.2, ?_⟩
  apply Subtype.ext
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  have hterm : ∀ α : {a // a ∈ degBox (SpN n) d},
      (tQuot n d ((pbwBasis ℚ (SpAlg ℚ n)).repr x α.1 • f α.1 α.2)).1 =
      (pbwBasis ℚ (SpAlg ℚ n)).repr x α.1 • umon ℚ (SpAlg ℚ n) α.1 := fun α => by
    rw [map_smul, SetLike.val_smul, hf α.1 α.2]
  simp_rw [hterm]
  exact (Finset.sum_attach (degBox (SpN n) d) fun α =>
    (pbwBasis ℚ (SpAlg ℚ n)).repr x α • umon ℚ (SpAlg ℚ n) α).trans
    (uFilt_repr_sum ℚ (SpAlg ℚ n) hx).symm

noncomputable def adOpFilt (R : Type) [Field R] [CharZero R] (n d : ℕ) (r : Fin (SpN n)) :
    Module.End R (uFilt R (SpAlg R n) d) where
  toFun x := ⟨adOp R (SpAlg R n) (spBasis R n r) x.1,
    adOp_basis_mem_uFilt R (SpAlg R n) r x.2⟩
  map_add' x y := by apply Subtype.ext; exact map_add _ x.1 y.1
  map_smul' c x := by apply Subtype.ext; exact map_smul _ c x.1

noncomputable def tAd (n d : ℕ) (r : Fin (SpN n)) : Module.End ℚ (TLe (SpN n) d) where
  toFun f idx := ∑ t : Fin idx.1.1, ∑ j : Fin (SpN n),
    sc ℚ (SpAlg ℚ n) r j (idx.2 t) * f ⟨idx.1, Function.update idx.2 t j⟩
  map_add' f g := by
    ext idx
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring

lemma tQuot_tAd (n d : ℕ) (r : Fin (SpN n)) (f : TLe (SpN n) d) :
    tQuot n d (tAd n d r f) = adOpFilt ℚ n d r (tQuot n d f) := by
  apply Subtype.ext
  change ∑ idx : WordIdx (SpN n) d, (tAd n d r f idx) • wordProd n d idx =
    adOp ℚ (SpAlg ℚ n) (spBasis ℚ n r) (∑ idx : WordIdx (SpN n) d, f idx • wordProd n d idx)
  rw [map_sum]
  simp only [map_smul, wordProd, adOp_wordProdLen, Fintype.sum_sigma, tAd, LinearMap.coe_mk,
    AddHom.coe_mk]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  -- Swap sums to put t : Fin k.1 outermost on both sides
  have hlhs : (∑ v : Fin k.1 → Fin (SpN n), ∑ t : Fin k.1, ∑ j : Fin (SpN n),
      (sc ℚ (SpAlg ℚ n) r j (v t) * f ⟨k, Function.update v t j⟩) • wordProdLen n k.1 v) =
      ∑ t : Fin k.1, ∑ v : Fin k.1 → Fin (SpN n), ∑ j : Fin (SpN n),
      (sc ℚ (SpAlg ℚ n) r j (v t) * f ⟨k, Function.update v t j⟩) • wordProdLen n k.1 v :=
    Finset.sum_comm
  have hrhs : (∑ v : Fin k.1 → Fin (SpN n), ∑ t : Fin k.1, ∑ a : Fin (SpN n),
      (f ⟨k, v⟩ * sc ℚ (SpAlg ℚ n) r (v t) a) • wordProdLen n k.1 (Function.update v t a)) =
      ∑ t : Fin k.1, ∑ v : Fin k.1 → Fin (SpN n), ∑ a : Fin (SpN n),
      (f ⟨k, v⟩ * sc ℚ (SpAlg ℚ n) r (v t) a) • wordProdLen n k.1 (Function.update v t a) :=
    Finset.sum_comm
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun t _ => ?_
  -- Apply the involution (v, j) ↦ (Function.update v t j, v t) on (Fin k.1 → Fin N) × Fin N!
  let e : ((Fin k.1 → Fin (SpN n)) × Fin (SpN n)) ≃ ((Fin k.1 → Fin (SpN n)) × Fin (SpN n)) :=
    { toFun := fun p => (Function.update p.1 t p.2, p.1 t)
      invFun := fun p => (Function.update p.1 t p.2, p.1 t)
      left_inv := fun ⟨v, j⟩ => by
        ext s
        · by_cases hs : s = t
          · subst hs; simp
          · simp [Function.update_of_ne hs]
        · simp
      right_inv := fun ⟨v, j⟩ => by
        ext s
        · by_cases hs : s = t
          · subst hs; simp
          · simp [Function.update_of_ne hs]
        · simp }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun ⟨v, j⟩ => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hupd : Function.update (Function.update v t j) t (v t) = v := by
    ext s; by_cases hs : s = t
    · subst hs; simp
    · simp [Function.update_of_ne hs]
  rw [Function.update_self, hupd, mul_comm]

lemma tDot_tAd_adjoint (n d : ℕ) (r : Fin (SpN n)) (f g : TLe (SpN n) d) :
    tDot n d (tAd n d r f) g = (spS n r : ℚ) * tDot n d f (tAd n d r g) := by
  simp only [tDot, Fintype.sum_sigma, tAd, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  have hlhs : (∑ v : Fin k.1 → Fin (SpN n),
      wordWeight n d ⟨k, v⟩ *
        (∑ t : Fin k.1, ∑ j : Fin (SpN n), sc ℚ (SpAlg ℚ n) r j (v t) * f ⟨k, Function.update v t j⟩) *
        g ⟨k, v⟩) =
      ∑ t : Fin k.1, ∑ p : (Fin k.1 → Fin (SpN n)) × Fin (SpN n),
        wordWeight n d ⟨k, p.1⟩ * sc ℚ (SpAlg ℚ n) r p.2 (p.1 t) *
          f ⟨k, Function.update p.1 t p.2⟩ * g ⟨k, p.1⟩ := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => by ring
  have hrhs : (∑ v : Fin k.1 → Fin (SpN n),
      (spS n r : ℚ) * (wordWeight n d ⟨k, v⟩ * f ⟨k, v⟩ *
        ∑ t : Fin k.1, ∑ j : Fin (SpN n), sc ℚ (SpAlg ℚ n) r j (v t) * g ⟨k, Function.update v t j⟩)) =
      ∑ t : Fin k.1, ∑ p : (Fin k.1 → Fin (SpN n)) × Fin (SpN n),
        (spS n r : ℚ) * wordWeight n d ⟨k, p.1⟩ * sc ℚ (SpAlg ℚ n) r p.2 (p.1 t) *
          f ⟨k, p.1⟩ * g ⟨k, Function.update p.1 t p.2⟩ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun t _ => ?_
  let e : ((Fin k.1 → Fin (SpN n)) × Fin (SpN n)) ≃ ((Fin k.1 → Fin (SpN n)) × Fin (SpN n)) :=
    { toFun := fun p => (Function.update p.1 t p.2, p.1 t)
      invFun := fun p => (Function.update p.1 t p.2, p.1 t)
      left_inv := fun ⟨v, j⟩ => by
        ext s
        · by_cases hs : s = t
          · subst hs; simp
          · simp [Function.update_of_ne hs]
        · simp
      right_inv := fun ⟨v, j⟩ => by
        ext s
        · by_cases hs : s = t
          · subst hs; simp
          · simp [Function.update_of_ne hs]
        · simp }
  refine Fintype.sum_equiv e _ _ fun ⟨v, j⟩ => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hupd : Function.update (Function.update v t j) t (v t) = v := by
    ext s; by_cases hs : s = t
    · subst hs; simp
    · simp [Function.update_of_ne hs]
  rw [Function.update_self, hupd]
  -- Compare wordWeight ⟨k, v⟩ * sc r j (v t) with spS r * wordWeight ⟨k, update v t j⟩ * sc r (v t) j
  have hw_eq : wordWeight n d ⟨k, v⟩ * sc ℚ (SpAlg ℚ n) r j (v t) =
      (spS n r : ℚ) * wordWeight n d ⟨k, Function.update v t j⟩ * sc ℚ (SpAlg ℚ n) r (v t) j := by
    simp only [wordWeight]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), Function.update_self]
    have herase : ∏ s ∈ Finset.univ.erase t, spW n (Function.update v t j s) =
        ∏ s ∈ Finset.univ.erase t, spW n (v s) :=
      Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [herase]
    have hadj : spW n (v t) * sc ℚ (SpAlg ℚ n) r j (v t) =
        (spS n r : ℚ) * spW n j * sc ℚ (SpAlg ℚ n) r (v t) j :=
      spBasis_sc_adjoint n r j (v t)
    calc spW n (v t) * (∏ s ∈ Finset.univ.erase t, spW n (v s)) * sc ℚ (SpAlg ℚ n) r j (v t)
        = (∏ s ∈ Finset.univ.erase t, spW n (v s)) * (spW n (v t) * sc ℚ (SpAlg ℚ n) r j (v t)) := by ring
      _ = (∏ s ∈ Finset.univ.erase t, spW n (v s)) *
          ((spS n r : ℚ) * spW n j * sc ℚ (SpAlg ℚ n) r (v t) j) := by rw [hadj]
      _ = _ := by ring
  calc wordWeight n d ⟨k, v⟩ * sc ℚ (SpAlg ℚ n) r j (v t) * f ⟨k, Function.update v t j⟩ * g ⟨k, v⟩
      = (wordWeight n d ⟨k, v⟩ * sc ℚ (SpAlg ℚ n) r j (v t)) * f ⟨k, Function.update v t j⟩ * g ⟨k, v⟩ := by ring
    _ = ((spS n r : ℚ) * wordWeight n d ⟨k, Function.update v t j⟩ * sc ℚ (SpAlg ℚ n) r (v t) j) *
        f ⟨k, Function.update v t j⟩ * g ⟨k, v⟩ := by rw [hw_eq]
    _ = _ := by ring

noncomputable def casimirFilt (R : Type) [Field R] [CharZero R] (n d : ℕ) :
    Module.End R (uFilt R (SpAlg R n) d) :=
  ∑ r : Fin (SpN n),
    (((spS n r : ℚ) / spW n r : ℚ) : R) • (adOpFilt R n d r ∘ₗ adOpFilt R n d r)

lemma casimirFilt_Q_properties (n d : ℕ) :
    (∀ x : uFilt ℚ (SpAlg ℚ n) d,
      casimirFilt ℚ n d x = 0 ↔ ∀ r : Fin (SpN n), adOpFilt ℚ n d r x = 0) ∧
    (∀ x : uFilt ℚ (SpAlg ℚ n) d,
      casimirFilt ℚ n d (casimirFilt ℚ n d x) = 0 → casimirFilt ℚ n d x = 0) := by
  let Kd : Submodule ℚ (TLe (SpN n) d) := LinearMap.ker (tQuot n d)
  let Kperp : Submodule ℚ (TLe (SpN n) d) :=
    { carrier := { v | ∀ u ∈ Kd, tDot n d v u = 0 }
      zero_mem' := fun u _ => by simp [tDot]
      add_mem' := fun hv₁ hv₂ u hu => by rw [tDot_add_left, hv₁ u hu, hv₂ u hu, add_zero]
      smul_mem' := fun c v hv u hu => by rw [tDot_smul_left, hv u hu, mul_zero] }
  have : FiniteDimensional ℚ (uFilt ℚ (SpAlg ℚ n) d) :=
    Module.Finite.of_surjective (tQuot n d) (tQuot_surjective n d)
  let rest : Kperp →ₗ[ℚ] uFilt ℚ (SpAlg ℚ n) d := (tQuot n d).comp Kperp.subtype
  have hrest_inj : Function.Injective rest := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hv⟩ h0
    apply Subtype.ext
    have hvk : v ∈ Kd := h0
    exact (tDot_self_eq_zero_iff n d v).mp (hv v hvk)
  have hfinrank_eq : Module.finrank ℚ Kperp = Module.finrank ℚ (uFilt ℚ (SpAlg ℚ n) d) := by
    let φ : TLe (SpN n) d →ₗ[ℚ] Module.Dual ℚ Kd :=
      { toFun := fun v =>
          { toFun := fun u => tDot n d v u.1
            map_add' := fun u₁ u₂ => tDot_add_right n d v u₁.1 u₂.1
            map_smul' := fun c u => by
              simp only [SetLike.val_smul, RingHom.id_apply]; exact tDot_smul_right n d c v u.1 }
        map_add' := fun v₁ v₂ => by ext u; exact tDot_add_left n d v₁ v₂ u.1
        map_smul' := fun c v => by ext u; exact tDot_smul_left n d c v u.1 }
    have hker_φ : LinearMap.ker φ = Kperp := by
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Kperp]
      constructor
      · intro hv u hu
        have := congrArg (fun f => f ⟨u, hu⟩) hv
        simpa [φ] using this
      · intro hv
        ext ⟨u, hu⟩
        simpa [φ] using hv u hu
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker_φ] at h1
    have h2 : Module.finrank ℚ (LinearMap.range φ) ≤ Module.finrank ℚ (Module.Dual ℚ Kd) :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℚ (Module.Dual ℚ Kd) = Module.finrank ℚ Kd :=
      Subspace.dual_finrank_eq
    have h4 : Module.finrank ℚ (uFilt ℚ (SpAlg ℚ n) d) + Module.finrank ℚ Kd =
        Module.finrank ℚ (TLe (SpN n) d) := by
      have h := LinearMap.finrank_range_add_finrank_ker (tQuot n d)
      have hrange : LinearMap.range (tQuot n d) = ⊤ :=
        LinearMap.range_eq_top.mpr (tQuot_surjective n d)
      rw [hrange, finrank_top] at h
      exact h
    have h5 : Module.finrank ℚ Kperp ≤ Module.finrank ℚ (uFilt ℚ (SpAlg ℚ n) d) :=
      LinearMap.finrank_le_finrank_of_injective hrest_inj
    omega
  have hrest_bij : Function.Bijective rest :=
    ⟨hrest_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank_eq).mp hrest_inj⟩
  let eqv : Kperp ≃ₗ[ℚ] uFilt ℚ (SpAlg ℚ n) d := LinearEquiv.ofBijective rest hrest_bij
  have hKperp_tAd : ∀ (r : Fin (SpN n)) (v : TLe (SpN n) d), v ∈ Kperp → tAd n d r v ∈ Kperp := by
    intro r v hv u hu
    rw [tDot_tAd_adjoint]
    have hu' : tAd n d r u ∈ Kd := by
      change tQuot n d (tAd n d r u) = 0
      rw [tQuot_tAd, hu, map_zero]
    rw [hv _ hu', mul_zero]
  have heqv_symm_ad : ∀ (r : Fin (SpN n)) (x : uFilt ℚ (SpAlg ℚ n) d),
      (eqv.symm (adOpFilt ℚ n d r x)).1 = tAd n d r (eqv.symm x).1 := by
    intro r x
    have hmem : tAd n d r (eqv.symm x).1 ∈ Kperp := hKperp_tAd r _ (eqv.symm x).2
    have happ : eqv ⟨tAd n d r (eqv.symm x).1, hmem⟩ = adOpFilt ℚ n d r x := by
      change tQuot n d (tAd n d r (eqv.symm x).1) = adOpFilt ℚ n d r x
      rw [tQuot_tAd]
      have hre : tQuot n d (eqv.symm x).1 = x := eqv.apply_symm_apply x
      rw [hre]
    have := congrArg (fun y => (eqv.symm y).1) happ
    simpa using this.symm
  let uDot : uFilt ℚ (SpAlg ℚ n) d → uFilt ℚ (SpAlg ℚ n) d → ℚ :=
    fun x y => tDot n d (eqv.symm x).1 (eqv.symm y).1
  have huDot_nonneg : ∀ x, 0 ≤ uDot x x := fun x => tDot_self_nonneg n d _
  have huDot_eq_zero : ∀ x, uDot x x = 0 ↔ x = 0 := fun x => by
    simp only [uDot, tDot_self_eq_zero_iff]
    constructor
    · intro h
      have h0 : eqv.symm x = 0 := Subtype.ext h
      exact eqv.symm.injective (by simpa using h0)
    · rintro rfl; simp
  have huDot_ad : ∀ r x y, uDot (adOpFilt ℚ n d r x) y = (spS n r : ℚ) * uDot x (adOpFilt ℚ n d r y) := by
    intro r x y
    simp only [uDot, heqv_symm_ad]
    exact tDot_tAd_adjoint n d r _ _
  have huDot_sum_left : ∀ {ι : Type} (s : Finset ι) (f : ι → uFilt ℚ (SpAlg ℚ n) d)
      (y : uFilt ℚ (SpAlg ℚ n) d),
      uDot (∑ i ∈ s, f i) y = ∑ i ∈ s, uDot (f i) y := by
    intro ι s f y
    classical
    induction s using Finset.induction with
    | empty => simp [uDot, tDot]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simp only [uDot, map_add, Submodule.coe_add, tDot_add_left, ih]
  have huDot_smul_left : ∀ c x y, uDot (c • x) y = c * uDot x y := by
    intro c x y
    simp only [uDot, map_smul, SetLike.val_smul, tDot_smul_left]
  have huDot_cas_self : ∀ x, uDot (casimirFilt ℚ n d x) x =
      ∑ r : Fin (SpN n), (1 / spW n r) * uDot (adOpFilt ℚ n d r x) (adOpFilt ℚ n d r x) := by
    intro x
    simp only [casimirFilt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Rat.cast_id, huDot_sum_left, huDot_smul_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [huDot_ad]
    have hs2 := spS_mul_self_rat n r
    calc (spS n r : ℚ) / spW n r * ((spS n r : ℚ) * uDot (adOpFilt ℚ n d r x) (adOpFilt ℚ n d r x))
        = ((spS n r : ℚ) * (spS n r : ℚ)) / spW n r *
          uDot (adOpFilt ℚ n d r x) (adOpFilt ℚ n d r x) := by ring
      _ = (1 / spW n r) * uDot (adOpFilt ℚ n d r x) (adOpFilt ℚ n d r x) := by rw [hs2]
  have huDot_cas_symm : ∀ x y, uDot (casimirFilt ℚ n d x) y = uDot x (casimirFilt ℚ n d y) := by
    intro x y
    have hcomm : ∀ a b, uDot a b = uDot b a := fun a b => tDot_comm n d _ _
    have hsum_r : ∀ {ι : Type} (s : Finset ι) (f : ι → uFilt ℚ (SpAlg ℚ n) d) (a : uFilt ℚ (SpAlg ℚ n) d),
        uDot a (∑ i ∈ s, f i) = ∑ i ∈ s, uDot a (f i) := by
      intro ι s f a; rw [hcomm, huDot_sum_left]; refine Finset.sum_congr rfl fun i _ => hcomm _ _
    have hsmul_r : ∀ c a b, uDot a (c • b) = c * uDot a b := fun c a b => by
      rw [hcomm, huDot_smul_left, hcomm]
    simp only [casimirFilt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Rat.cast_id, huDot_sum_left, huDot_smul_left, hsum_r, hsmul_r]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [huDot_ad, huDot_ad, ← mul_assoc, ← mul_assoc]
    have hs2 := spS_mul_self_rat n r
    calc (spS n r : ℚ) / spW n r * (spS n r : ℚ) * (spS n r : ℚ) *
          uDot x (adOpFilt ℚ n d r (adOpFilt ℚ n d r y))
        = (spS n r : ℚ) / spW n r * ((spS n r : ℚ) * (spS n r : ℚ)) *
          uDot x (adOpFilt ℚ n d r (adOpFilt ℚ n d r y)) := by ring
      _ = _ := by rw [hs2, mul_one]
  constructor
  · intro x
    constructor
    · intro h0 r
      have hdot0 : uDot (casimirFilt ℚ n d x) x = 0 := by rw [h0]; simp [uDot, tDot]
      rw [huDot_cas_self] at hdot0
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (SpN n))),
          0 ≤ (1 / spW n i) * uDot (adOpFilt ℚ n d i x) (adOpFilt ℚ n d i x) := fun i _ =>
        mul_nonneg (one_div_nonneg.mpr (spW_pos n i).le) (huDot_nonneg _)
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdot0 r (Finset.mem_univ r)
      have hwne : (1 / spW n r) ≠ 0 := one_div_ne_zero (spW_pos n r).ne'
      exact (huDot_eq_zero _).mp ((mul_eq_zero.mp hterm0).resolve_left hwne)
    · intro hall
      simp only [casimirFilt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      apply Finset.sum_eq_zero; intro r _
      rw [hall r, map_zero, smul_zero]
  · intro x hsq
    have hdot : uDot (casimirFilt ℚ n d x) (casimirFilt ℚ n d x) = 0 := by
      rw [huDot_cas_symm, hsq]
      simp [uDot, tDot]
    exact (huDot_eq_zero _).mp hdot

lemma exists_reynolds_poly (n d : ℕ) :
    ∃ P : Polynomial ℚ, P.eval 0 = 1 ∧
      Polynomial.aeval (casimirFilt ℚ n d) (Polynomial.X * P) = 0 := by
  have : FiniteDimensional ℚ (uFilt ℚ (SpAlg ℚ n) d) :=
    Module.Finite.of_surjective (tQuot n d) (tQuot_surjective n d)
  let C := casimirFilt ℚ n d
  have hint : IsIntegral ℚ C := Algebra.IsIntegral.isIntegral C
  let μ : Polynomial ℚ := minpoly ℚ C
  have hμ_ne : μ ≠ 0 := minpoly.ne_zero hint
  have hμ_aeval : Polynomial.aeval C μ = 0 := minpoly.aeval ℚ C
  by_cases h0 : μ.eval 0 = 0
  · have hdvd : Polynomial.X ∣ μ := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact h0
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q.eval 0 ≠ 0 := by
      intro hq0
      have hdvdq : Polynomial.X ∣ q := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hq0
      rcases hdvdq with ⟨r, hr⟩
      have hμ_eq : μ = Polynomial.X * (Polynomial.X * r) := by rw [hq, hr]
      have hXr_aeval : Polynomial.aeval C (Polynomial.X * r) = 0 := by
        ext x
        have hsq : C (C (Polynomial.aeval C r x)) = 0 := by
          have h := congrArg (fun f => f x) hμ_aeval
          rw [hμ_eq, map_mul, map_mul, Polynomial.aeval_X] at h
          simpa [Module.End.mul_apply] using h
        have h1 := (casimirFilt_Q_properties n d).2 (Polynomial.aeval C r x) hsq
        rw [map_mul, Polynomial.aeval_X]
        simpa [Module.End.mul_apply] using h1
      have hμ_dvd : μ ∣ Polynomial.X * r := minpoly.dvd ℚ C hXr_aeval
      have hXr_ne : Polynomial.X * r ≠ 0 := by
        intro hzero; rw [hzero, mul_zero] at hμ_eq; exact hμ_ne hμ_eq
      have hdeg_le : μ.natDegree ≤ (Polynomial.X * r).natDegree :=
        Polynomial.natDegree_le_of_dvd hμ_dvd hXr_ne
      have hdeg_eq : μ.natDegree = (Polynomial.X * r).natDegree + 1 := by
        rw [hμ_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hXr_ne, Polynomial.natDegree_X]
        omega
      omega
    refine ⟨Polynomial.C (q.eval 0)⁻¹ * q, ?_, ?_⟩
    · simp [Polynomial.eval_mul, Polynomial.eval_C, inv_mul_cancel₀ hq0]
    · have : Polynomial.X * (Polynomial.C (q.eval 0)⁻¹ * q) =
          Polynomial.C (q.eval 0)⁻¹ * μ := by rw [hq]; ring
      rw [this, map_mul, hμ_aeval, mul_zero]
  · refine ⟨Polynomial.C (μ.eval 0)⁻¹ * μ, ?_, ?_⟩
    · simp [Polynomial.eval_mul, Polynomial.eval_C, inv_mul_cancel₀ h0]
    · rw [map_mul, map_mul, hμ_aeval, mul_zero, mul_zero]

lemma ueaBaseChange_casimirFilt (K : Type) [Field K] [CharZero K] (n d : ℕ)
    (x : uFilt ℚ (SpAlg ℚ n) d) :
    ueaBaseChange K n (casimirFilt ℚ n d x).1 =
      (casimirFilt K n d ⟨ueaBaseChange K n x.1, ueaBaseChange_mem_uFilt K n d x.2⟩).1 := by
  simp only [casimirFilt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Rat.cast_id, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, ueaBaseChange_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  change ueaBaseChange K n (adOp ℚ (SpAlg ℚ n) (spBasis ℚ n r)
      (adOp ℚ (SpAlg ℚ n) (spBasis ℚ n r) x.1)) =
    adOp K (SpAlg K n) (spBasis K n r)
      (adOp K (SpAlg K n) (spBasis K n r) (ueaBaseChange K n x.1))
  rw [ueaBaseChange_adOp, ueaBaseChange_adOp]

lemma ueaBaseChange_casimirFilt_pow (K : Type) [Field K] [CharZero K] (n d : ℕ) :
    ∀ (k : ℕ) (x : uFilt ℚ (SpAlg ℚ n) d),
      ueaBaseChange K n (((casimirFilt ℚ n d) ^ k) x).1 =
        (((casimirFilt K n d) ^ k) ⟨ueaBaseChange K n x.1, ueaBaseChange_mem_uFilt K n d x.2⟩).1 := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rw [ueaBaseChange_casimirFilt]
    exact congrArg Subtype.val (congrArg (casimirFilt K n d) (Subtype.ext (ih x)))

lemma ueaBaseChange_aeval_casimirFilt (K : Type) [Field K] [CharZero K] (n d : ℕ)
    (P : Polynomial ℚ) (x : uFilt ℚ (SpAlg ℚ n) d) :
    ueaBaseChange K n (Polynomial.aeval (casimirFilt ℚ n d) P x).1 =
      (Polynomial.aeval (casimirFilt K n d) (P.map (algebraMap ℚ K))
        ⟨ueaBaseChange K n x.1, ueaBaseChange_mem_uFilt K n d x.2⟩).1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    simp only [Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply, SetLike.val_smul, eq_ratCast]
    rw [ueaBaseChange_smul, ueaBaseChange_casimirFilt_pow]

lemma casimirFilt_K_aeval_reynolds (K : Type) [Field K] [CharZero K] (n d : ℕ)
    (P : Polynomial ℚ) (hP : Polynomial.aeval (casimirFilt ℚ n d) (Polynomial.X * P) = 0)
    (x : uFilt K (SpAlg K n) d) :
    casimirFilt K n d
      (Polynomial.aeval (casimirFilt K n d) (P.map (algebraMap ℚ K)) x) = 0 := by
  have hx : x = ∑ α ∈ (degBox (SpN n) d).attach,
      (pbwBasis K (SpAlg K n)).repr x.1 α.1 •
        (⟨umon K (SpAlg K n) α.1, umon_mem_uFilt K (SpAlg K n) (mem_degBox.mp α.2)⟩ :
          uFilt K (SpAlg K n) d) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul]
    exact (uFilt_repr_sum K (SpAlg K n) x.2).trans
      (Finset.sum_attach (degBox (SpN n) d)
        (fun α => (pbwBasis K (SpAlg K n)).repr x.1 α • umon K (SpAlg K n) α)).symm
  rw [hx, map_sum, map_sum]
  apply Finset.sum_eq_zero; intro α _
  rw [map_smul, map_smul]
  suffices h0 : casimirFilt K n d (Polynomial.aeval (casimirFilt K n d) (P.map (algebraMap ℚ K))
      ⟨umon K (SpAlg K n) α.1, umon_mem_uFilt K (SpAlg K n) (mem_degBox.mp α.2)⟩) = 0 by
    rw [h0, smul_zero]
  apply Subtype.ext
  let yQ : uFilt ℚ (SpAlg ℚ n) d :=
    ⟨umon ℚ (SpAlg ℚ n) α.1, umon_mem_uFilt ℚ (SpAlg ℚ n) (mem_degBox.mp α.2)⟩
  have hQ0 : (Polynomial.aeval (casimirFilt ℚ n d) (Polynomial.X * P) yQ).1 = 0 := by
    rw [hP]; rfl
  have hXP := ueaBaseChange_aeval_casimirFilt K n d (Polynomial.X * P) yQ
  rw [hQ0, map_zero] at hXP
  simp only [Polynomial.map_mul, Polynomial.map_X, map_mul, Polynomial.aeval_X,
    Module.End.mul_apply] at hXP
  have hy_eq : (⟨ueaBaseChange K n yQ.1, ueaBaseChange_mem_uFilt K n d yQ.2⟩ :
      uFilt K (SpAlg K n) d) =
      ⟨umon K (SpAlg K n) α.1, umon_mem_uFilt K (SpAlg K n) (mem_degBox.mp α.2)⟩ := by
    apply Subtype.ext; exact ueaBaseChange_umon K n α.1
  rw [hy_eq] at hXP
  exact hXP.symm

lemma casimirFilt_K_eq_zero_imp_adOp_zero (K : Type) [Field K] [CharZero K] (n d : ℕ)
    (x : uFilt K (SpAlg K n) d) (hx : casimirFilt K n d x = 0) (r : Fin (SpN n)) :
    adOp K (SpAlg K n) (spBasis K n r) x.1 = 0 := by
  classical
  -- Express x.1 in a finite ℚ-basis of the span of its PBW coordinates
  let coords : Finset K := (degBox (SpN n) d).image (fun α => (pbwBasis K (SpAlg K n)).repr x.1 α)
  let V : Submodule ℚ K := Submodule.span ℚ (coords : Set K)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ coords.finite_toSet
  let m := Module.finrank ℚ V
  let b : Module.Basis (Fin m) ℚ V := Module.finBasis ℚ V
  have hmem : ∀ α ∈ degBox (SpN n) d, (pbwBasis K (SpAlg K n)).repr x.1 α ∈ V := fun α hα =>
    Submodule.subset_span (Finset.mem_image.mpr ⟨α, hα, rfl⟩)
  let cQ : Fin m → (Fin (SpN n) → ℕ) → ℚ := fun s α =>
    if hα : α ∈ degBox (SpN n) d then b.repr ⟨(pbwBasis K (SpAlg K n)).repr x.1 α, hmem α hα⟩ s else 0
  let xQ : Fin m → uFilt ℚ (SpAlg ℚ n) d := fun s =>
    ⟨∑ α ∈ degBox (SpN n) d, cQ s α • umon ℚ (SpAlg ℚ n) α,
      Submodule.sum_mem _ fun α hα =>
        Submodule.smul_mem _ _ (umon_mem_uFilt ℚ (SpAlg ℚ n) (mem_degBox.mp hα))⟩
  have hx_decomp : x = ∑ s : Fin m, (b s : K) •
      (⟨ueaBaseChange K n (xQ s).1, ueaBaseChange_mem_uFilt K n d (xQ s).2⟩ :
        uFilt K (SpAlg K n) d) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul, xQ, map_sum, ueaBaseChange_smul, ueaBaseChange_umon,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    conv_lhs => rw [uFilt_repr_sum K (SpAlg K n) x.2]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [← Finset.sum_smul]
    congr 1
    have hrepr := (b.sum_repr ⟨(pbwBasis K (SpAlg K n)).repr x.1 α, hmem α hα⟩).symm
    have hval := congrArg Subtype.val hrepr
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Algebra.smul_def,
      eq_ratCast] at hval
    rw [hval]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [cQ, dif_pos hα]
    exact mul_comm _ _
  have hcas_sum : (∑ s : Fin m, (b s : K) • ueaBaseChange K n (casimirFilt ℚ n d (xQ s)).1) = 0 := by
    have h1 := congrArg Subtype.val hx
    rw [hx_decomp, map_sum, AddSubmonoidClass.coe_finsetSum] at h1
    simp only [map_smul, SetLike.val_smul, Submodule.coe_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ueaBaseChange_casimirFilt]
  have hcasQ_zero : ∀ s : Fin m, casimirFilt ℚ n d (xQ s) = 0 := by
    have hli : LinearIndependent ℚ (fun s : Fin m => (b s : K)) :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    have hcoord0 : ∀ α : Fin (SpN n) → ℕ, ∀ s : Fin m,
        (pbwBasis ℚ (SpAlg ℚ n)).repr (casimirFilt ℚ n d (xQ s)).1 α = 0 := by
      intro α
      have hrep := congrArg (fun y => (pbwBasis K (SpAlg K n)).repr y α) hcas_sum
      rw [map_sum, map_zero, Finsupp.finsetSum_apply, Finsupp.zero_apply] at hrep
      have hlin : ∑ s : Fin m,
          ((pbwBasis ℚ (SpAlg ℚ n)).repr (casimirFilt ℚ n d (xQ s)).1 α) • (b s : K) = 0 := by
        rw [← hrep]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pbwBasis_repr_ueaBaseChange,
          Algebra.smul_def, eq_ratCast, mul_comm]
      exact Fintype.linearIndependent_iff.mp hli _ hlin
    intro s
    apply Subtype.ext
    apply (pbwBasis ℚ (SpAlg ℚ n)).repr.injective
    ext α
    rw [Submodule.coe_zero, map_zero, Finsupp.zero_apply]
    exact hcoord0 α s
  have hadQ_zero : ∀ s : Fin m, adOp ℚ (SpAlg ℚ n) (spBasis ℚ n r) (xQ s).1 = 0 := fun s =>
    congrArg Subtype.val (((casimirFilt_Q_properties n d).1 (xQ s)).mp (hcasQ_zero s) r)
  have hx1 : x.1 = ∑ s : Fin m, (b s : K) • ueaBaseChange K n (xQ s).1 := by
    have := congrArg Subtype.val hx_decomp
    simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
  rw [hx1, map_sum]
  apply Finset.sum_eq_zero; intro s _
  rw [map_smul, ← ueaBaseChange_adOp, hadQ_zero s, map_zero, smul_zero]

end CasimirReynolds

section FischerHermite

/-- Double factorial moment M(a) = (a-1)!! for even a, 0 for odd a. -/
def dfMoment : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n + 1 : ℕ) : ℚ) * dfMoment n

/-- Hermite coefficient H(a, m) = C(a, m) * M(a - m). -/
def hermCoeff (a m : ℕ) : ℚ :=
  if m ≤ a then (Nat.choose a m : ℚ) * dfMoment (a - m) else 0

lemma dfMoment_eq_factorial (k : ℕ) :
    dfMoment (2 * k) = ((2 * k).factorial : ℚ) / (2 ^ k * (k.factorial : ℚ)) := by
  induction k with
  | zero => simp [dfMoment]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h2, dfMoment, ih]
    have hfac : (2 * k + 2).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
    have hkfac : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hne1 : (2 : ℚ) ^ k * (k.factorial : ℚ) ≠ 0 := by positivity
    have hne2 : (2 : ℚ) ^ (k + 1) * ((k + 1).factorial : ℚ) ≠ 0 := by positivity
    rw [hfac, hkfac]
    push_cast
    field_simp
    ring

lemma dfMoment_odd (k : ℕ) : dfMoment (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [h2, dfMoment, ih, mul_zero]

lemma hermCoeff_gt {a m : ℕ} (h : a < m) : hermCoeff a m = 0 := by
  simp [hermCoeff, not_le.mpr h]

lemma hermCoeff_self (a : ℕ) : hermCoeff a a = 1 := by
  simp [hermCoeff, dfMoment]

lemma hermCoeff_zero_right (a : ℕ) : hermCoeff a 0 = dfMoment a := by
  simp [hermCoeff]

lemma hermCoeff_succ_zero (a : ℕ) : hermCoeff (a + 1) 0 = hermCoeff a 1 := by
  cases a with
  | zero => simp [hermCoeff, dfMoment]
  | succ a =>
    simp only [hermCoeff, ↓reduceIte, Nat.choose_zero_right, Nat.sub_zero,
      Nat.cast_one, one_mul, Nat.le_add_left, Nat.choose_one_right, Nat.add_sub_cancel]
    rw [dfMoment]

lemma hermCoeff_succ_succ (a m : ℕ) :
    hermCoeff (a + 1) (m + 1) =
      hermCoeff a m + ((m + 2 : ℕ) : ℚ) * hermCoeff a (m + 2) := by
  by_cases hm : a < m
  · have h1 : a + 1 < m + 1 := by omega
    have h2 : a < m + 2 := by omega
    simp [hermCoeff_gt h1, hermCoeff_gt hm, hermCoeff_gt h2]
  · by_cases hma : m = a
    · subst hma
      have h2 : m < m + 2 := by omega
      simp [hermCoeff_self, hermCoeff_gt h2]
    · by_cases hma1 : m + 1 = a
      · have h2 : a < m + 2 := by omega
        rw [hermCoeff_gt h2, mul_zero, add_zero]
        simp only [hermCoeff, show m + 1 ≤ a + 1 by omega, show m ≤ a by omega, ↓reduceIte]
        have hd1 : a + 1 - (m + 1) = 1 := by omega
        have hd2 : a - m = 1 := by omega
        rw [hd1, hd2, dfMoment, mul_zero, mul_zero]
      · have hle : m + 2 ≤ a := by omega
        simp only [hermCoeff, show m + 1 ≤ a + 1 by omega, show m ≤ a by omega, hle, ↓reduceIte]
        have hd1 : a + 1 - (m + 1) = a - m := by omega
        have hd2 : a - m = (a - (m + 2)) + 2 := by omega
        rw [hd1, hd2, dfMoment]
        have hch1 : ((a + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) =
            ((a + 1 : ℕ) : ℚ) * (a.choose m : ℚ) := by
          have hstep0 : a.choose (m + 1) * (m + 1) = a.choose m * (a - m) := by
            have := Nat.choose_succ_right_eq a m; omega
          have hnat : (a + 1).choose (m + 1) * (m + 1) = (a + 1) * a.choose m := by
            rw [Nat.choose_succ_succ, add_mul, hstep0]
            have : (m + 1) + (a - m) = a + 1 := by omega
            calc a.choose m * (m + 1) + a.choose m * (a - m)
                = a.choose m * ((m + 1) + (a - m)) := by ring
              _ = (a + 1) * a.choose m := by rw [this, mul_comm]
          exact_mod_cast hnat
        have hch2 : (a.choose (m + 2) : ℚ) * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) =
            (a.choose m : ℚ) * ((a - m : ℕ) : ℚ) * ((a - m - 1 : ℕ) : ℚ) := by
          have hstep1 : a.choose (m + 1) * (m + 1) = a.choose m * (a - m) := by
            have := Nat.choose_succ_right_eq a m; omega
          have hstep2 : a.choose (m + 2) * (m + 2) = a.choose (m + 1) * (a - (m + 1)) := by
            have := Nat.choose_succ_right_eq a (m + 1); omega
          have hnat : a.choose (m + 2) * (m + 2) * (m + 1) =
              a.choose m * (a - m) * (a - m - 1) := by
            calc a.choose (m + 2) * (m + 2) * (m + 1)
                = a.choose (m + 1) * (a - (m + 1)) * (m + 1) := by rw [hstep2]
              _ = a.choose (m + 1) * (m + 1) * (a - (m + 1)) := by ring
              _ = a.choose m * (a - m) * (a - m - 1) := by rw [hstep1]; rfl
          exact_mod_cast hnat
        have hpos : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        apply mul_right_cancel₀ hpos
        have heq1 : ((a - (m + 2) + 1 : ℕ) : ℚ) = ((a - m - 1 : ℕ) : ℚ) := by congr 1; omega
        have heq2 : ((a - m : ℕ) : ℚ) + ((m + 1 : ℕ) : ℚ) = ((a + 1 : ℕ) : ℚ) := by
          exact_mod_cast (show a - m + (m + 1) = a + 1 by omega)
        calc ((a + 1).choose (m + 1) : ℚ) * (((a - (m + 2) + 1 : ℕ) : ℚ) * dfMoment (a - (m + 2))) *
              ((m + 1 : ℕ) : ℚ)
            = (((a + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ)) *
              (((a - m - 1 : ℕ) : ℚ) * dfMoment (a - (m + 2))) := by rw [heq1]; ring
          _ = ((a + 1 : ℕ) : ℚ) * (a.choose m : ℚ) *
              (((a - m - 1 : ℕ) : ℚ) * dfMoment (a - (m + 2))) := by rw [hch1]
          _ = (((a - m : ℕ) : ℚ) + ((m + 1 : ℕ) : ℚ)) * (a.choose m : ℚ) *
              (((a - m - 1 : ℕ) : ℚ) * dfMoment (a - (m + 2))) := by rw [← heq2]
          _ = (a.choose m : ℚ) * (((a - m - 1 : ℕ) : ℚ) * dfMoment (a - (m + 2))) *
                ((m + 1 : ℕ) : ℚ) +
              ((a.choose m : ℚ) * ((a - m : ℕ) : ℚ) * ((a - m - 1 : ℕ) : ℚ)) *
                dfMoment (a - (m + 2)) := by ring
          _ = (a.choose m : ℚ) * (((a - (m + 2) + 1 : ℕ) : ℚ) * dfMoment (a - (m + 2))) *
                ((m + 1 : ℕ) : ℚ) +
              ((a.choose (m + 2) : ℚ) * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ)) *
                dfMoment (a - (m + 2)) := by rw [← hch2, heq1]
          _ = ((a.choose m : ℚ) * (((a - (m + 2) + 1 : ℕ) : ℚ) * dfMoment (a - (m + 2))) +
              ((m + 2 : ℕ) : ℚ) * ((a.choose (m + 2) : ℚ) * dfMoment (a - (m + 2)))) *
              ((m + 1 : ℕ) : ℚ) := by ring

lemma dfMoment_add_eq_sum (a b N : ℕ) (hN : a + b ≤ N) :
    dfMoment (a + b) =
      ∑ m ∈ Finset.range (N + 1), (m.factorial : ℚ) * hermCoeff a m * hermCoeff b m := by
  induction a generalizing b with
  | zero =>
    rw [zero_add]
    have h0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [hermCoeff_self, hermCoeff_zero_right]
    · intro m _ hm
      have hgt : 0 < m := Nat.pos_of_ne_zero hm
      simp [hermCoeff_gt hgt]
    · intro h; exact absurd h0 h
  | succ a ih =>
    have hstep : ∑ m ∈ Finset.range (N + 1),
        (m.factorial : ℚ) * hermCoeff (a + 1) m * hermCoeff b m =
        ∑ m ∈ Finset.range (N + 1),
        (m.factorial : ℚ) * hermCoeff a m * hermCoeff (b + 1) m := by
      have hsplit : ∀ m ∈ Finset.range (N + 1),
          (m.factorial : ℚ) * hermCoeff (a + 1) m * hermCoeff b m =
          (match m with
           | 0 => 0
           | k + 1 => ((k + 1).factorial : ℚ) * hermCoeff a k * hermCoeff b (k + 1)) +
          (((m + 1).factorial : ℚ) * hermCoeff a (m + 1) * hermCoeff b m) := by
        intro m _
        cases m with
        | zero =>
          simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, Nat.factorial_one]
          rw [hermCoeff_succ_zero]
        | succ k =>
          rw [hermCoeff_succ_succ]
          have hfac : ((k + 2).factorial : ℚ) = ((k + 2 : ℕ) : ℚ) * ((k + 1).factorial : ℚ) := by
            exact_mod_cast Nat.factorial_succ (k + 1)
          rw [hfac]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hsum1 : ∑ m ∈ Finset.range (N + 1),
          (match m with
           | 0 => (0 : ℚ)
           | k + 1 => ((k + 1).factorial : ℚ) * hermCoeff a k * hermCoeff b (k + 1)) =
          ∑ k ∈ Finset.range N, ((k + 1).factorial : ℚ) * hermCoeff a k * hermCoeff b (k + 1) := by
        rw [Finset.sum_range_succ']
        simp
      have hsum2 : ∑ m ∈ Finset.range (N + 1),
          ((m + 1).factorial : ℚ) * hermCoeff a (m + 1) * hermCoeff b m =
          ∑ k ∈ Finset.range N, ((k + 1).factorial : ℚ) * hermCoeff a (k + 1) * hermCoeff b k := by
        rw [Finset.sum_range_succ]
        have hzero : hermCoeff a (N + 1) = 0 := hermCoeff_gt (by omega)
        simp [hzero]
      have hsum1_ext : ∑ k ∈ Finset.range N,
          ((k + 1).factorial : ℚ) * hermCoeff a k * hermCoeff b (k + 1) =
          ∑ k ∈ Finset.range (N + 1),
          ((k + 1).factorial : ℚ) * hermCoeff a k * hermCoeff b (k + 1) := by
        rw [Finset.sum_range_succ]
        have hzero : hermCoeff b (N + 1) = 0 := hermCoeff_gt (by omega)
        simp [hzero]
      have hsum2_ext : ∑ k ∈ Finset.range N,
          ((k + 1).factorial : ℚ) * hermCoeff a (k + 1) * hermCoeff b k =
          ∑ m ∈ Finset.range (N + 1),
          (match m with
           | 0 => (0 : ℚ)
           | k + 1 => ((k + 1).factorial : ℚ) * hermCoeff a (k + 1) * hermCoeff b k) := by
        rw [Finset.sum_range_succ']
        simp
      rw [hsum1, hsum2, hsum1_ext, hsum2_ext, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      cases m with
      | zero =>
        simp [hermCoeff_succ_zero]
      | succ k =>
        rw [hermCoeff_succ_succ]
        have hfac : ((k + 2).factorial : ℚ) = ((k + 2 : ℕ) : ℚ) * ((k + 1).factorial : ℚ) := by
          exact_mod_cast Nat.factorial_succ (k + 1)
        rw [hfac]; ring
    rw [hstep, ← ih (b + 1) (by omega)]
    congr 1; omega

/-- Signed Hermite weight for variable with sign sgn and weight w. -/
def hermWeight (sgn : ℤ) (w : ℚ) (a m : ℕ) : ℚ :=
  if m ≤ a ∧ (a - m) % 2 = 0 then
    hermCoeff a m * ((sgn : ℚ) * w) ^ ((a - m) / 2)
  else 0

lemma hermWeight_self (sgn : ℤ) (w : ℚ) (a : ℕ) : hermWeight sgn w a a = 1 := by
  simp [hermWeight, hermCoeff_self]

lemma hermWeight_gt {sgn : ℤ} {w : ℚ} {a m : ℕ} (h : a < m) : hermWeight sgn w a m = 0 := by
  simp [hermWeight, not_le.mpr h]

lemma dfMoment_weighted_sum (sgn : ℤ) (hsgn : sgn ^ 2 = 1) (w : ℚ) (a b N : ℕ) (hN : a + b ≤ N) :
    (if (a + b) % 2 = 0 then dfMoment (a + b) * ((sgn : ℚ) * w) ^ ((a + b) / 2) * (sgn : ℚ) ^ b else 0) =
      ∑ m ∈ Finset.range (N + 1),
        (m.factorial : ℚ) * w ^ m * hermWeight sgn w a m * hermWeight sgn w b m := by
  have hsgnQ : (sgn : ℚ) * (sgn : ℚ) = 1 := by exact_mod_cast (show sgn * sgn = 1 by nlinarith)
  have hsgn_pow_two : ∀ k : ℕ, ((sgn : ℚ) ^ (2 * k)) = 1 := by
    intro k; rw [pow_mul, sq, hsgnQ, one_pow]
  by_cases hpar : (a + b) % 2 = 0
  · rw [if_pos hpar, dfMoment_add_eq_sum a b N hN, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hcond : m ≤ a ∧ (a - m) % 2 = 0
    · by_cases hmb : m ≤ b
      · have hparb : (b - m) % 2 = 0 := by omega
        have hk : (a + b) / 2 = (a - m) / 2 + (b - m) / 2 + m := by omega
        have hb_eq : b = m + 2 * ((b - m) / 2) := by omega
        simp only [hermWeight, hcond, and_self, ↓reduceIte, hmb, hparb]
        rw [hk, pow_add, pow_add]
        simp only [mul_pow]
        have hsgn_b : (sgn : ℚ) ^ b = (sgn : ℚ) ^ m := by
          rw [hb_eq, pow_add, hsgn_pow_two, mul_one]
        rw [hsgn_b]
        have hsgn_m2 : (sgn : ℚ) ^ m * (sgn : ℚ) ^ m = 1 := by
          rw [← pow_add, ← two_mul, hsgn_pow_two]
        calc (m.factorial : ℚ) * hermCoeff a m * hermCoeff b m *
              ((sgn : ℚ) ^ ((a - m) / 2) * w ^ ((a - m) / 2) *
                ((sgn : ℚ) ^ ((b - m) / 2) * w ^ ((b - m) / 2)) *
                ((sgn : ℚ) ^ m * w ^ m)) * (sgn : ℚ) ^ m
            = (m.factorial : ℚ) * w ^ m *
              (hermCoeff a m * ((sgn : ℚ) ^ ((a - m) / 2) * w ^ ((a - m) / 2))) *
              (hermCoeff b m * ((sgn : ℚ) ^ ((b - m) / 2) * w ^ ((b - m) / 2))) *
              ((sgn : ℚ) ^ m * (sgn : ℚ) ^ m) := by ring
          _ = _ := by rw [hsgn_m2, mul_one]
      · simp [hermWeight, hmb, hermCoeff_gt (not_le.mp hmb)]
    · by_cases hma : m ≤ a
      · have hodd : (a - m) % 2 = 1 := by omega
        have hzero : dfMoment (a - m) = 0 := by
          rw [show a - m = 2 * ((a - m) / 2) + 1 by omega]; exact dfMoment_odd _
        simp [hermWeight, hermCoeff, hma, hzero]
      · simp [hermWeight, hcond, hermCoeff_gt (not_le.mp hma)]
  · rw [if_neg hpar]
    symm
    apply Finset.sum_eq_zero
    intro m _
    by_cases h1 : m ≤ a ∧ (a - m) % 2 = 0
    · have h2 : ¬ (m ≤ b ∧ (b - m) % 2 = 0) := by intro hb; omega
      simp [hermWeight, h2]
    · simp [hermWeight, h1]

noncomputable def fischerDot {N : ℕ} (w : Fin N → ℚ)
    (P Q : MvPolynomial (Fin N) ℚ) : ℚ :=
  ∑ α ∈ P.support, P.coeff α * Q.coeff α *
    ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i)

noncomputable def transposePoly {N : ℕ} (sgn : Fin N → ℤ) :
    MvPolynomial (Fin N) ℚ →ₐ[ℚ] MvPolynomial (Fin N) ℚ :=
  MvPolynomial.aeval fun i => (sgn i : ℚ) • MvPolynomial.X i

lemma transposePoly_coeff {N : ℕ} (sgn : Fin N → ℤ) (P : MvPolynomial (Fin N) ℚ)
    (α : Fin N →₀ ℕ) :
    (transposePoly sgn P).coeff α = P.coeff α * ∏ i : Fin N, (sgn i : ℚ) ^ (α i) := by
  induction P using MvPolynomial.induction_on' with
  | monomial β c =>
    have hmon : transposePoly sgn (MvPolynomial.monomial β c) =
        MvPolynomial.monomial β (c * ∏ i : Fin N, (sgn i : ℚ) ^ (β i)) := by
      rw [transposePoly, MvPolynomial.aeval_monomial]
      have hprod : (∏ i ∈ β.support, ((sgn i : ℚ) • MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ β i) =
          MvPolynomial.monomial β (∏ i : Fin N, (sgn i : ℚ) ^ (β i)) := by
        have h1 : ∀ i : Fin N,
            (((sgn i : ℚ) • MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ β i) =
            MvPolynomial.C ((sgn i : ℚ) ^ β i) * (MvPolynomial.X i) ^ β i := by
          intro i
          rw [MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow]
        simp_rw [h1, Finset.prod_mul_distrib, ← map_prod]
        have hsupp : (∏ i ∈ β.support, (sgn i : ℚ) ^ β i) = ∏ i : Fin N, (sgn i : ℚ) ^ β i := by
          apply Finset.prod_subset (Finset.subset_univ _)
          intro i _ hi
          have h0 : β i = 0 := Finsupp.notMem_support_iff.mp hi
          simp [h0]
        rw [hsupp, MvPolynomial.monomial_eq, Finsupp.prod]
      rw [Finsupp.prod, hprod, Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one,
        MvPolynomial.C_mul_monomial]
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : β = α
    · subst h; simp
    · simp [h]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]; ring

noncomputable def casimirPoly {N : ℕ} (sgn : Fin N → ℤ) (w : Fin N → ℚ) :
    MvPolynomial (Fin N) ℚ :=
  ∑ i : Fin N, ((sgn i : ℚ) / w i) • (MvPolynomial.X i) ^ 2

lemma isHomogeneous_sum_eq {N d : ℕ} {P : MvPolynomial (Fin N) ℚ}
    (hP : P.IsHomogeneous d) {α : Fin N →₀ ℕ} (hα : α ∈ P.support) :
    ∑ i : Fin N, α i = d := by
  have h : Finsupp.weight 1 α = d := hP (MvPolynomial.mem_support_iff.mp hα)
  rw [← h]
  simp only [Finsupp.weight, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply,
    Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    Finsupp.notMem_support_iff.mp hi).symm

lemma fischerDot_mul_casimirPoly_pow {N : ℕ} (sgn : Fin N → ℤ) (hsgn : ∀ i, sgn i ^ 2 = 1)
    (w : Fin N → ℚ) (hw : ∀ i, 0 < w i) (d : ℕ)
    (P : MvPolynomial (Fin N) ℚ) (hP : P.IsHomogeneous d) (hPne : P ≠ 0) :
    0 < fischerDot w (P * transposePoly sgn P) ((casimirPoly sgn w) ^ d) := by
  have hwne : ∀ i, w i ≠ 0 := fun i => (hw i).ne'
  -- Compute coeff of (casimirPoly sgn w)^d explicitly using multinomial / induction on d!
  have hcas_coeff : ∀ (k : ℕ) (γ : Fin N →₀ ℕ),
      ((casimirPoly sgn w) ^ k).coeff γ *
        (∏ i : Fin N, ((γ i).factorial : ℚ) * (w i) ^ (γ i)) =
      if (∑ i : Fin N, γ i) = 2 * k ∧ ∀ i : Fin N, γ i % 2 = 0 then
        (2 : ℚ) ^ k * (k.factorial : ℚ) *
          ∏ i : Fin N, dfMoment (γ i) * ((sgn i : ℚ) * w i) ^ (γ i / 2)
      else 0 := by
    intro k
    induction k with
    | zero =>
      intro γ
      simp only [pow_zero, MvPolynomial.coeff_one, mul_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one]
      by_cases h0 : γ = 0
      · subst h0; simp [dfMoment]
      · have hne : ∑ i : Fin N, γ i ≠ 0 := by
          intro hsum
          apply h0; ext i
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          have := Finset.single_le_sum (f := fun j => γ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        simp [Ne.symm h0, hne]
    | succ k ih =>
      intro γ
      have hpow_sum : (casimirPoly sgn w) ^ (k + 1) =
          ∑ j : Fin N, (casimirPoly sgn w) ^ k * (((sgn j : ℚ) / w j) • (MvPolynomial.X j) ^ 2) := by
        rw [pow_succ]
        conv_lhs => rhs; rw [casimirPoly]
        rw [Finset.mul_sum]
      rw [hpow_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ j : Fin N,
          (((casimirPoly sgn w) ^ k * (((sgn j : ℚ) / w j) • (MvPolynomial.X j) ^ 2)).coeff γ) *
            (∏ i : Fin N, ((γ i).factorial : ℚ) * (w i) ^ (γ i)) =
          if 2 ≤ γ j then
            let γ' := γ - Finsupp.single j 2
            (((casimirPoly sgn w) ^ k).coeff γ' *
              (∏ i : Fin N, ((γ' i).factorial : ℚ) * (w i) ^ (γ' i))) *
              ((sgn j : ℚ) * w j * ((γ j : ℚ) * ((γ j - 1 : ℕ) : ℚ)))
          else 0 := by
        intro j
        have hX2 : (((sgn j : ℚ) / w j) • (MvPolynomial.X j : MvPolynomial (Fin N) ℚ) ^ 2) =
            MvPolynomial.monomial (Finsupp.single j 2) ((sgn j : ℚ) / w j) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hX2, MvPolynomial.coeff_mul_monomial']
        by_cases hge : 2 ≤ γ j
        · have hle : Finsupp.single j 2 ≤ γ := by
            intro i
            by_cases hi : i = j
            · subst hi; simpa using hge
            · simp [Finsupp.single_eq_of_ne hi]
          rw [if_pos hle, if_pos hge]
          set γ' := γ - Finsupp.single j 2
          have hprod_eq : (∏ i : Fin N, ((γ i).factorial : ℚ) * (w i) ^ (γ i)) =
              (∏ i : Fin N, ((γ' i).factorial : ℚ) * (w i) ^ (γ' i)) *
              (((γ j : ℚ) * ((γ j - 1 : ℕ) : ℚ)) * (w j) ^ 2) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
            have herase : ∏ i ∈ Finset.univ.erase j, ((γ i).factorial : ℚ) * (w i) ^ (γ i) =
                ∏ i ∈ Finset.univ.erase j, ((γ' i).factorial : ℚ) * (w i) ^ (γ' i) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i ≠ j := Finset.ne_of_mem_erase hi
              have hgi : γ' i = γ i := by simp [γ', Finsupp.single_eq_of_ne hne]
              rw [hgi]
            rw [herase]
            have hgj : γ j = γ' j + 2 := by simp [γ']; omega
            have hfac : (γ j).factorial = γ j * (γ j - 1) * (γ' j).factorial := by
              have h1 : γ j - 1 = γ' j + 1 := by omega
              conv_lhs => rw [hgj]
              rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc, ← hgj, ← h1]
            have hpow : (w j) ^ (γ j) = (w j) ^ (γ' j) * (w j) ^ 2 := by rw [hgj, pow_add]
            rw [hfac, hpow]; push_cast; ring
          rw [hprod_eq]
          have hwj := hwne j
          field_simp
        · have hnle : ¬ (Finsupp.single j 2 ≤ γ) := fun h => hge (by simpa using h j)
          rw [if_neg hnle, if_neg hge, zero_mul]
      rw [Finset.sum_mul]
      simp_rw [hterm]
      by_cases hcond : (∑ i : Fin N, γ i) = 2 * (k + 1) ∧ ∀ i : Fin N, γ i % 2 = 0
      · rw [if_pos hcond]
        rcases hcond with ⟨hsum, heven⟩
        have hstep_j : ∀ j : Fin N,
            (if 2 ≤ γ j then
              let γ' : Fin N →₀ ℕ := γ - Finsupp.single j 2
              (((casimirPoly sgn w) ^ k).coeff γ' *
                (∏ i : Fin N, ((γ' i).factorial : ℚ) * (w i) ^ (γ' i))) *
                ((sgn j : ℚ) * w j * ((γ j : ℚ) * ((γ j - 1 : ℕ) : ℚ)))
            else 0) =
            ((γ j : ℚ) / 2) * ((2 : ℚ) ^ k * (k.factorial : ℚ) *
              ∏ i : Fin N, dfMoment (γ i) * ((sgn i : ℚ) * w i) ^ (γ i / 2)) * 2 := by
          intro j
          by_cases hge : 2 ≤ γ j
          · rw [if_pos hge]
            set γ' : Fin N →₀ ℕ := γ - Finsupp.single j 2
            dsimp only
            rw [ih γ']
            have hcond' : (∑ i : Fin N, γ' i) = 2 * k ∧
                ∀ i : Fin N, γ' i % 2 = 0 := by
              constructor
              · have hsum_sub : (∑ i : Fin N, γ' i) + 2 = ∑ i : Fin N, γ i := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
                      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
                  have herase : ∑ i ∈ Finset.univ.erase j, γ' i =
                      ∑ i ∈ Finset.univ.erase j, γ i := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    simp [γ', Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
                  rw [herase]; simp [γ']; omega
                omega
              · intro i
                by_cases hi : i = j
                · subst hi; simp [γ']; have := heven i; omega
                · simp [γ', Finsupp.single_eq_of_ne hi, heven i]
            rw [if_pos hcond']
            have hprod_j : (∏ i : Fin N, dfMoment (γ i) * ((sgn i : ℚ) * w i) ^ (γ i / 2)) =
                (∏ i : Fin N, dfMoment (γ' i) *
                  ((sgn i : ℚ) * w i) ^ (γ' i / 2)) *
                (((γ j - 1 : ℕ) : ℚ) * ((sgn j : ℚ) * w j)) := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
              have herase : ∏ i ∈ Finset.univ.erase j,
                    dfMoment (γ i) * ((sgn i : ℚ) * w i) ^ (γ i / 2) =
                  ∏ i ∈ Finset.univ.erase j,
                    dfMoment (γ' i) *
                      ((sgn i : ℚ) * w i) ^ (γ' i / 2) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                simp [γ', Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
              rw [herase]
              have hgj : γ j = γ' j + 2 := by simp [γ']; omega
              have hdf : dfMoment (γ j) = ((γ j - 1 : ℕ) : ℚ) * dfMoment (γ' j) := by
                conv_lhs => rw [hgj]
                rw [dfMoment]
                congr 2; omega
              have hdiv : γ j / 2 = γ' j / 2 + 1 := by omega
              rw [hdf, hdiv, pow_succ]; ring
            rw [hprod_j]; ring
          · rw [if_neg hge]
            have hgj0 : γ j = 0 := by have := heven j; omega
            simp [hgj0]
        rw [Finset.sum_congr rfl fun j _ => hstep_j j, ← Finset.sum_mul, ← Finset.sum_mul,
          ← Finset.sum_div]
        have hsumQ : (∑ j : Fin N, (γ j : ℚ)) = ((2 * (k + 1) : ℕ) : ℚ) := by
          exact_mod_cast hsum
        rw [hsumQ]
        have hfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
          exact_mod_cast Nat.factorial_succ k
        rw [hfac, pow_succ]
        push_cast; ring
      · rw [if_neg hcond]
        apply Finset.sum_eq_zero
        intro j _
        by_cases hge : 2 ≤ γ j
        · rw [if_pos hge]
          set γ' : Fin N →₀ ℕ := γ - Finsupp.single j 2
          rw [ih γ']
          have hnc : ¬ ((∑ i : Fin N, γ' i) = 2 * k ∧
              ∀ i : Fin N, γ' i % 2 = 0) := by
            rintro ⟨hs', he'⟩
            apply hcond
            constructor
            · have hsum_sub : (∑ i : Fin N, γ' i) + 2 = ∑ i : Fin N, γ i := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
                    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
                have herase : ∑ i ∈ Finset.univ.erase j, γ' i =
                    ∑ i ∈ Finset.univ.erase j, γ i := by
                  refine Finset.sum_congr rfl fun i hi => ?_
                  simp [γ', Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
                rw [herase]; simp [γ']; omega
              omega
            · intro i
              by_cases hi : i = j
              · subst hi; have := he' i; simp [γ'] at this; omega
              · have := he' i; simpa [γ', Finsupp.single_eq_of_ne hi] using this
          rw [if_neg hnc, zero_mul]
        · rw [if_neg hge]
  -- Now evaluate fischerDot w (P * transposePoly sgn P) ((casimirPoly sgn w) ^ d)
  let F := P * transposePoly sgn P
  have hF_hom : F.IsHomogeneous (d + d) := by
    have hPT : (transposePoly sgn P).IsHomogeneous d := by
      intro α hα
      have hne : (transposePoly sgn P).coeff α ≠ 0 := hα
      rw [transposePoly_coeff] at hne
      exact hP (left_ne_zero_of_mul hne)
    exact hP.mul hPT
  have hfisch : fischerDot w F ((casimirPoly sgn w) ^ d) =
      (2 : ℚ) ^ d * (d.factorial : ℚ) *
      ∑ α ∈ P.support, ∑ β ∈ P.support,
        P.coeff α * P.coeff β *
        ∏ i : Fin N,
          if (α i + β i) % 2 = 0 then
            dfMoment (α i + β i) * ((sgn i : ℚ) * w i) ^ ((α i + β i) / 2) * (sgn i : ℚ) ^ (β i)
          else 0 := by
    unfold fischerDot
    have hstep1 : ∀ γ ∈ F.support,
        F.coeff γ * ((casimirPoly sgn w) ^ d).coeff γ *
          (∏ i : Fin N, ((γ i).factorial : ℚ) * (w i) ^ (γ i)) =
        (2 : ℚ) ^ d * (d.factorial : ℚ) *
          (F.coeff γ * ∏ i : Fin N,
            if γ i % 2 = 0 then dfMoment (γ i) * ((sgn i : ℚ) * w i) ^ (γ i / 2) else 0) := by
      intro γ hγ
      have hdeg : ∑ i : Fin N, γ i = 2 * d := by
        have h := isHomogeneous_sum_eq hF_hom hγ
        omega
      rw [mul_assoc, hcas_coeff d γ]
      by_cases hev : ∀ i : Fin N, γ i % 2 = 0
      · rw [if_pos ⟨hdeg, hev⟩]
        have hprod : (∏ i : Fin N,
            if γ i % 2 = 0 then dfMoment (γ i) * ((sgn i : ℚ) * w i) ^ (γ i / 2) else 0) =
            ∏ i : Fin N, dfMoment (γ i) * ((sgn i : ℚ) * w i) ^ (γ i / 2) :=
          Finset.prod_congr rfl fun i _ => if_pos (hev i)
        rw [hprod]; ring
      · rw [if_neg (fun h => hev h.2)]
        push Not at hev
        rcases hev with ⟨i₀, hi₀⟩
        have hprod0 : (∏ i : Fin N,
            if γ i % 2 = 0 then dfMoment (γ i) * ((sgn i : ℚ) * w i) ^ (γ i / 2) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
        rw [hprod0]; ring
    rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum]
    congr 1
    -- Expand F.coeff γ = ∑_{(α,β) ∈ P.support ×ˢ P.support, α+β=γ} P.coeff α * (transposePoly sgn P).coeff β
    let W : (Fin N →₀ ℕ) → ℚ := fun γ =>
      ∏ i : Fin N, if γ i % 2 = 0 then dfMoment (γ i) * ((sgn i : ℚ) * w i) ^ (γ i / 2) else 0
    have hsum_F : ∑ γ ∈ F.support, F.coeff γ * W γ =
        ∑ α ∈ P.support, ∑ β ∈ P.support,
          P.coeff α * (transposePoly sgn P).coeff β * W (α + β) := by
      let S := P.support ×ˢ (transposePoly sgn P).support
      have hsub : F.support ⊆ S.image (fun p => p.1 + p.2) := by
        intro γ hγ
        have hne := MvPolynomial.mem_support_iff.mp hγ
        rw [MvPolynomial.coeff_mul] at hne
        obtain ⟨⟨α, β⟩, hmem, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have hα : α ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
        have hβ : β ∈ (transposePoly sgn P).support :=
          MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
        exact Finset.mem_image.mpr ⟨(α, β), Finset.mem_product.mpr ⟨hα, hβ⟩,
          by simpa [Finset.mem_antidiagonal] using hmem⟩
      rw [Finset.sum_subset hsub (fun γ _ hγ => by simp [MvPolynomial.notMem_support_iff.mp hγ])]
      have hfiber : ∀ γ ∈ S.image (fun p => p.1 + p.2),
          F.coeff γ * W γ =
          ∑ p ∈ S.filter (fun p => p.1 + p.2 = γ), P.coeff p.1 * (transposePoly sgn P).coeff p.2 * W (p.1 + p.2) := by
        intro γ _
        rw [MvPolynomial.coeff_mul, Finset.sum_mul]
        symm
        calc ∑ p ∈ S.filter (fun p => p.1 + p.2 = γ), P.coeff p.1 * (transposePoly sgn P).coeff p.2 * W (p.1 + p.2)
            = ∑ p ∈ S.filter (fun p => p.1 + p.2 = γ), P.coeff p.1 * (transposePoly sgn P).coeff p.2 * W γ := by
              refine Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
          _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal γ, P.coeff x.1 * (transposePoly sgn P).coeff x.2 * W γ := by
              refine Finset.sum_subset (fun p hp => by
                have hadd : p.1 + p.2 = γ := (Finset.mem_filter.mp hp).2
                simpa [Finset.mem_antidiagonal] using hadd) (fun p hp hnot => ?_)
              have hadd : p.1 + p.2 = γ := by simpa [Finset.mem_antidiagonal] using hp
              by_cases h1 : p.1 ∈ P.support
              · by_cases h2 : p.2 ∈ (transposePoly sgn P).support
                · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hadd⟩) hnot
                · simp [MvPolynomial.notMem_support_iff.mp h2]
              · simp [MvPolynomial.notMem_support_iff.mp h1]
      rw [Finset.sum_congr rfl hfiber, ← Finset.sum_biUnion]
      · have hbi : (S.image (fun p => p.1 + p.2)).biUnion (fun γ => S.filter (fun p => p.1 + p.2 = γ)) = S := by
          ext p; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hp, _⟩; exact hp
          · intro hp; exact ⟨p.1 + p.2, ⟨p, hp, rfl⟩, hp, rfl⟩
        rw [hbi, Finset.sum_product]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hsupp_eq : (transposePoly sgn P).support = P.support := by
          ext β
          simp only [MvPolynomial.mem_support_iff, transposePoly_coeff]
          have hprod_ne : (∏ i : Fin N, (sgn i : ℚ) ^ (β i)) ≠ 0 := by
            apply Finset.prod_ne_zero_iff.mpr; intro i _
            apply pow_ne_zero
            intro h0
            have hsi : sgn i = 0 := by exact_mod_cast h0
            have hsq := hsgn i
            rw [hsi] at hsq
            norm_num at hsq
          exact ⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h hprod_ne⟩
        rw [hsupp_eq]
      · intro γ₁ _ γ₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
          hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hsum_F]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [transposePoly_coeff]
    have hrearr : P.coeff α * (P.coeff β * ∏ i : Fin N, (sgn i : ℚ) ^ β i) * W (α + β) =
        P.coeff α * P.coeff β * ((∏ i : Fin N, (sgn i : ℚ) ^ β i) * W (α + β)) := by ring
    have hcomm : (∏ i : Fin N, (sgn i : ℚ) ^ (β i)) * W (α + β) =
        ∏ i : Fin N,
          if (α i + β i) % 2 = 0 then
            dfMoment (α i + β i) * ((sgn i : ℚ) * w i) ^ ((α i + β i) / 2) * (sgn i : ℚ) ^ (β i)
          else 0 := by
      simp only [W, ← Finset.prod_mul_distrib, Finsupp.add_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : (α i + β i) % 2 = 0
      · simp [h]; ring
      · simp [h]
    rw [hrearr, hcomm]
  rw [hfisch]
  -- Now apply dfMoment_weighted_sum coordinatewise!
  let MBox : Finset (Fin N → ℕ) := Fintype.piFinset fun _ : Fin N => Finset.range (2 * d + 1)
  have hprod_expand : ∀ α ∈ P.support, ∀ β ∈ P.support,
      (∏ i : Fin N,
        if (α i + β i) % 2 = 0 then
          dfMoment (α i + β i) * ((sgn i : ℚ) * w i) ^ ((α i + β i) / 2) * (sgn i : ℚ) ^ (β i)
        else 0) =
      ∑ μ ∈ MBox,
        (∏ i : Fin N, ((μ i).factorial : ℚ) * (w i) ^ (μ i)) *
        (∏ i : Fin N, hermWeight (sgn i) (w i) (α i) (μ i)) *
        (∏ i : Fin N, hermWeight (sgn i) (w i) (β i) (μ i)) := by
    intro α hα β hβ
    have hle : ∀ i : Fin N, α i + β i ≤ 2 * d := by
      intro i
      have ha : ∑ j : Fin N, α j = d := isHomogeneous_sum_eq hP hα
      have hb : ∑ j : Fin N, β j = d := isHomogeneous_sum_eq hP hβ
      have h1 := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 := Finset.single_le_sum (f := fun j => β j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hcoord : ∀ i : Fin N,
        (if (α i + β i) % 2 = 0 then
          dfMoment (α i + β i) * ((sgn i : ℚ) * w i) ^ ((α i + β i) / 2) * (sgn i : ℚ) ^ (β i)
        else 0) =
        ∑ m ∈ Finset.range (2 * d + 1),
          (m.factorial : ℚ) * (w i) ^ m *
          hermWeight (sgn i) (w i) (α i) m * hermWeight (sgn i) (w i) (β i) m :=
      fun i => dfMoment_weighted_sum (sgn i) (hsgn i) (w i) (α i) (β i) (2 * d) (hle i)
    simp_rw [hcoord]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [← Finset.prod_mul_distrib]
  let cHerm : (Fin N → ℕ) → ℚ := fun μ =>
    ∑ α ∈ P.support, P.coeff α * ∏ i : Fin N, hermWeight (sgn i) (w i) (α i) (μ i)
  have hsum_sq : (∑ α ∈ P.support, ∑ β ∈ P.support,
      P.coeff α * P.coeff β *
      ∏ i : Fin N,
        if (α i + β i) % 2 = 0 then
          dfMoment (α i + β i) * ((sgn i : ℚ) * w i) ^ ((α i + β i) / 2) * (sgn i : ℚ) ^ (β i)
        else 0) =
      ∑ μ ∈ MBox, (∏ i : Fin N, ((μ i).factorial : ℚ) * (w i) ^ (μ i)) * (cHerm μ) ^ 2 := by
    have h1 : ∀ α ∈ P.support, ∀ β ∈ P.support,
        P.coeff α * P.coeff β *
        (∏ i : Fin N,
          if (α i + β i) % 2 = 0 then
            dfMoment (α i + β i) * ((sgn i : ℚ) * w i) ^ ((α i + β i) / 2) * (sgn i : ℚ) ^ (β i)
          else 0) =
        ∑ μ ∈ MBox, (∏ i : Fin N, ((μ i).factorial : ℚ) * (w i) ^ (μ i)) *
          (P.coeff α * ∏ i : Fin N, hermWeight (sgn i) (w i) (α i) (μ i)) *
          (P.coeff β * ∏ i : Fin N, hermWeight (sgn i) (w i) (β i) (μ i)) := by
      intro α hα β hβ
      rw [hprod_expand α hα β hβ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    calc (∑ α ∈ P.support, ∑ β ∈ P.support,
            P.coeff α * P.coeff β *
            ∏ i : Fin N,
              if (α i + β i) % 2 = 0 then
                dfMoment (α i + β i) * ((sgn i : ℚ) * w i) ^ ((α i + β i) / 2) * (sgn i : ℚ) ^ (β i)
              else 0)
        = ∑ α ∈ P.support, ∑ β ∈ P.support, ∑ μ ∈ MBox,
            (∏ i : Fin N, ((μ i).factorial : ℚ) * (w i) ^ (μ i)) *
            (P.coeff α * ∏ i : Fin N, hermWeight (sgn i) (w i) (α i) (μ i)) *
            (P.coeff β * ∏ i : Fin N, hermWeight (sgn i) (w i) (β i) (μ i)) := by
          refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => h1 α hα β hβ
      _ = ∑ α ∈ P.support, ∑ μ ∈ MBox, ∑ β ∈ P.support,
            (∏ i : Fin N, ((μ i).factorial : ℚ) * (w i) ^ (μ i)) *
            (P.coeff α * ∏ i : Fin N, hermWeight (sgn i) (w i) (α i) (μ i)) *
            (P.coeff β * ∏ i : Fin N, hermWeight (sgn i) (w i) (β i) (μ i)) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ μ ∈ MBox, ∑ α ∈ P.support, ∑ β ∈ P.support,
            (∏ i : Fin N, ((μ i).factorial : ℚ) * (w i) ^ (μ i)) *
            (P.coeff α * ∏ i : Fin N, hermWeight (sgn i) (w i) (α i) (μ i)) *
            (P.coeff β * ∏ i : Fin N, hermWeight (sgn i) (w i) (β i) (μ i)) := Finset.sum_comm
      _ = ∑ μ ∈ MBox, (∏ i : Fin N, ((μ i).factorial : ℚ) * (w i) ^ (μ i)) * (cHerm μ) ^ 2 := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          simp only [cHerm, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hsum_sq]
  apply mul_pos (by positivity)
  -- Pick any α₀ ∈ P.support; then μ₀ := (fun i => α₀ i) ∈ MBox has cHerm μ₀ = P.coeff α₀ ≠ 0!
  obtain ⟨α₀, hα₀⟩ : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
  let μ₀ : Fin N → ℕ := fun i => α₀ i
  have hα₀_deg : ∑ i : Fin N, α₀ i = d := isHomogeneous_sum_eq hP hα₀
  have hμ₀_mem : μ₀ ∈ MBox := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have := Finset.single_le_sum (f := fun j => α₀ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp only [μ₀]
    omega
  have hcHerm_eq : cHerm μ₀ = P.coeff α₀ := by
    dsimp only [cHerm]
    rw [Finset.sum_eq_single α₀]
    · have hprod1 : (∏ i : Fin N, hermWeight (sgn i) (w i) (α₀ i) (μ₀ i)) = 1 :=
        Finset.prod_eq_one fun i _ => hermWeight_self (sgn i) (w i) (α₀ i)
      rw [hprod1, mul_one]
    · intro α hα hne
      have hα_deg : ∑ i : Fin N, α i = d := isHomogeneous_sum_eq hP hα
      -- Since ∑ α i = ∑ α₀ i = d and α ≠ α₀, there is some i with α i < α₀ i = μ₀ i!
      have hex : ∃ i : Fin N, α i < μ₀ i := by
        by_contra hall
        push Not at hall
        have hge : ∀ i : Fin N, α₀ i ≤ α i := hall
        have heq : ∀ i : Fin N, α i = α₀ i := by
          intro i
          by_contra hnei
          have hlt : α₀ i < α i := lt_of_le_of_ne (hge i) (Ne.symm hnei)
          have hsum_lt : ∑ j : Fin N, α₀ j < ∑ j : Fin N, α j :=
            Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ i, hlt⟩
          omega
        exact hne (Finsupp.ext heq)
      rcases hex with ⟨i₀, hi₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hermWeight_gt hi₀), mul_zero]
    · intro h; exact absurd hα₀ h
  have hterm_pos : 0 < (∏ i : Fin N, ((μ₀ i).factorial : ℚ) * (w i) ^ (μ₀ i)) * (cHerm μ₀) ^ 2 := by
    rw [hcHerm_eq]
    have hprod_pos : 0 < ∏ i : Fin N, ((μ₀ i).factorial : ℚ) * (w i) ^ (μ₀ i) :=
      Finset.prod_pos fun i _ => mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (hw i) _)
    have hsq_pos : 0 < (P.coeff α₀) ^ 2 := sq_pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hα₀)
    exact mul_pos hprod_pos hsq_pos
  have hnonneg : ∀ μ ∈ MBox, 0 ≤ (∏ i : Fin N, ((μ i).factorial : ℚ) * (w i) ^ (μ i)) * (cHerm μ) ^ 2 := by
    intro μ _
    apply mul_nonneg
    · exact Finset.prod_nonneg fun i _ =>
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hw i).le _)
    · exact sq_nonneg _
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg hμ₀_mem)

end FischerHermite


section FischerAdjoint

lemma fischerDot_comm {N : ℕ} (w : Fin N → ℚ) (P Q : MvPolynomial (Fin N) ℚ) :
    fischerDot w P Q = fischerDot w Q P := by
  unfold fischerDot
  classical
  have h1 : (∑ α ∈ P.support, P.coeff α * Q.coeff α *
      ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i)) =
      ∑ α ∈ P.support ∪ Q.support, P.coeff α * Q.coeff α *
        ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i) :=
    Finset.sum_subset Finset.subset_union_left fun α _ hα => by
      simp [MvPolynomial.notMem_support_iff.mp hα]
  have h2 : (∑ α ∈ Q.support, Q.coeff α * P.coeff α *
      ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i)) =
      ∑ α ∈ P.support ∪ Q.support, Q.coeff α * P.coeff α *
        ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i) :=
    Finset.sum_subset Finset.subset_union_right fun α _ hα => by
      simp [MvPolynomial.notMem_support_iff.mp hα]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma fischerDot_zero_left {N : ℕ} (w : Fin N → ℚ) (Q : MvPolynomial (Fin N) ℚ) :
    fischerDot w 0 Q = 0 := by
  simp [fischerDot]

lemma fischerDot_zero_right {N : ℕ} (w : Fin N → ℚ) (P : MvPolynomial (Fin N) ℚ) :
    fischerDot w P 0 = 0 := by
  rw [fischerDot_comm, fischerDot_zero_left]

lemma fischerDot_add_left {N : ℕ} (w : Fin N → ℚ) (P₁ P₂ Q : MvPolynomial (Fin N) ℚ) :
    fischerDot w (P₁ + P₂) Q = fischerDot w P₁ Q + fischerDot w P₂ Q := by
  unfold fischerDot
  classical
  let S := P₁.support ∪ P₂.support
  have hsub : (P₁ + P₂).support ⊆ S := MvPolynomial.support_add
  have h0 : (∑ α ∈ (P₁ + P₂).support, (P₁ + P₂).coeff α * Q.coeff α *
      ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i)) =
      ∑ α ∈ S, (P₁ + P₂).coeff α * Q.coeff α *
        ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i) :=
    Finset.sum_subset hsub fun α _ hα => by simp [MvPolynomial.notMem_support_iff.mp hα]
  have h1 : (∑ α ∈ P₁.support, P₁.coeff α * Q.coeff α *
      ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i)) =
      ∑ α ∈ S, P₁.coeff α * Q.coeff α *
        ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i) :=
    Finset.sum_subset Finset.subset_union_left fun α _ hα => by
      simp [MvPolynomial.notMem_support_iff.mp hα]
  have h2 : (∑ α ∈ P₂.support, P₂.coeff α * Q.coeff α *
      ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i)) =
      ∑ α ∈ S, P₂.coeff α * Q.coeff α *
        ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i) :=
    Finset.sum_subset Finset.subset_union_right fun α _ hα => by
      simp [MvPolynomial.notMem_support_iff.mp hα]
  rw [h0, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => by rw [MvPolynomial.coeff_add]; ring

lemma fischerDot_smul_left {N : ℕ} (w : Fin N → ℚ) (c : ℚ) (P Q : MvPolynomial (Fin N) ℚ) :
    fischerDot w (c • P) Q = c * fischerDot w P Q := by
  unfold fischerDot
  have hsub : (c • P).support ⊆ P.support := MvPolynomial.support_smul
  rw [Finset.sum_subset hsub (fun α _ hα => by simp [MvPolynomial.notMem_support_iff.mp hα]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring

lemma fischerDot_add_right {N : ℕ} (w : Fin N → ℚ) (P Q₁ Q₂ : MvPolynomial (Fin N) ℚ) :
    fischerDot w P (Q₁ + Q₂) = fischerDot w P Q₁ + fischerDot w P Q₂ := by
  rw [fischerDot_comm, fischerDot_add_left, fischerDot_comm w Q₁, fischerDot_comm w Q₂]

lemma fischerDot_smul_right {N : ℕ} (w : Fin N → ℚ) (c : ℚ) (P Q : MvPolynomial (Fin N) ℚ) :
    fischerDot w P (c • Q) = c * fischerDot w P Q := by
  rw [fischerDot_comm, fischerDot_smul_left, fischerDot_comm]

lemma fischerDot_sum_left {N : ℕ} {ι : Type} (s : Finset ι) (w : Fin N → ℚ)
    (f : ι → MvPolynomial (Fin N) ℚ) (Q : MvPolynomial (Fin N) ℚ) :
    fischerDot w (∑ i ∈ s, f i) Q = ∑ i ∈ s, fischerDot w (f i) Q := by
  classical
  induction s using Finset.induction with
  | empty => simp [fischerDot_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, fischerDot_add_left, ih, Finset.sum_insert ha]

lemma fischerDot_sum_right {N : ℕ} {ι : Type} (s : Finset ι) (w : Fin N → ℚ)
    (P : MvPolynomial (Fin N) ℚ) (f : ι → MvPolynomial (Fin N) ℚ) :
    fischerDot w P (∑ i ∈ s, f i) = ∑ i ∈ s, fischerDot w P (f i) := by
  rw [fischerDot_comm, fischerDot_sum_left]
  refine Finset.sum_congr rfl fun i _ => fischerDot_comm w _ _

lemma fischerDot_monomial {N : ℕ} (w : Fin N → ℚ) (α β : Fin N →₀ ℕ) :
    fischerDot w (MvPolynomial.monomial α (1 : ℚ)) (MvPolynomial.monomial β (1 : ℚ)) =
      if α = β then ∏ i : Fin N, ((α i).factorial : ℚ) * (w i) ^ (α i) else 0 := by
  unfold fischerDot
  have hsupp : (MvPolynomial.monomial α (1 : ℚ)).support = {α} := by
    rw [MvPolynomial.support_monomial, if_neg (by norm_num)]
  rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl,
    MvPolynomial.coeff_monomial, one_mul]
  by_cases h : α = β
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), zero_mul]

lemma fischerDot_lieDeriv_adjoint (n : ℕ) (r : Fin (SpN n))
    (P Q : MvPolynomial (Fin (SpN n)) ℚ) :
    fischerDot (spW n) (lieDeriv (sc ℚ (SpAlg ℚ n)) r P) Q =
      (spS n r : ℚ) * fischerDot (spW n) P (lieDeriv (sc ℚ (SpAlg ℚ n)) r Q) := by
  induction P using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, fischerDot_add_left, fischerDot_add_left, hp₁, hp₂]; ring
  | monomial α c =>
    induction Q using MvPolynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [map_add, fischerDot_add_right, fischerDot_add_right, hq₁, hq₂]; ring
    | monomial β d =>
      have hP : MvPolynomial.monomial α c = c • MvPolynomial.monomial α (1 : ℚ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hQ : MvPolynomial.monomial β d = d • MvPolynomial.monomial β (1 : ℚ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hP, hQ, map_smul, map_smul, fischerDot_smul_left, fischerDot_smul_right,
        fischerDot_smul_left, fischerDot_smul_right]
      suffices h1 : fischerDot (spW n) (lieDeriv (sc ℚ (SpAlg ℚ n)) r (MvPolynomial.monomial α 1))
            (MvPolynomial.monomial β 1) =
          (spS n r : ℚ) * fischerDot (spW n) (MvPolynomial.monomial α 1)
            (lieDeriv (sc ℚ (SpAlg ℚ n)) r (MvPolynomial.monomial β 1)) by
        rw [h1]; ring
      rw [lieDeriv_monomial, lieDeriv_monomial]
      simp only [one_mul, fischerDot_sum_left, fischerDot_sum_right, fischerDot_smul_left,
        fischerDot_smul_right, fischerDot_monomial, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : i = k
      · subst hik
        have hsc0 : sc ℚ (SpAlg ℚ n) r i i = 0 := spBasis_sc_self_zero n r i
        simp [hsc0]
      · by_cases hαi : α i = 0
        · have hne : α ≠ β - Finsupp.single k 1 + Finsupp.single i 1 := by
            intro heq
            have hi := congrArg (fun f : Fin (SpN n) →₀ ℕ => f i) heq
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hik, hαi] at hi
            omega
          simp [hαi, hne]
        · by_cases hβk : β k = 0
          · have hne : α - Finsupp.single i 1 + Finsupp.single k 1 ≠ β := by
              intro heq
              have hk := congrArg (fun f : Fin (SpN n) →₀ ℕ => f k) heq
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (Ne.symm hik), hβk] at hk
              omega
            simp [hβk, hne]
          · by_cases hstep : α - Finsupp.single i 1 + Finsupp.single k 1 = β
            · have hrev : α = β - Finsupp.single k 1 + Finsupp.single i 1 := by
                ext t
                have ht := congrArg (fun f : Fin (SpN n) →₀ ℕ => f t) hstep
                simp only [Finsupp.add_apply, Finsupp.tsub_apply] at ht ⊢
                by_cases hti : t = i
                · subst hti
                  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hik] at ht ⊢
                  omega
                · by_cases htk : t = k
                  · subst htk
                    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hik)] at ht ⊢
                    omega
                  · simp only [Finsupp.single_eq_of_ne hti, Finsupp.single_eq_of_ne htk] at ht ⊢
                    omega
              rw [if_pos hstep, if_pos hrev, hstep]
              let Pα : ℚ := ∏ t : Fin (SpN n), ((α t).factorial : ℚ) * (spW n t) ^ (α t)
              let Pβ : ℚ := ∏ t : Fin (SpN n), ((β t).factorial : ℚ) * (spW n t) ^ (β t)
              have hβi : α i = β i + 1 := by
                have := congrArg (fun f : Fin (SpN n) →₀ ℕ => f i) hstep
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne hik] at this
                omega
              have hβk_eq : β k = α k + 1 := by
                have := congrArg (fun f : Fin (SpN n) →₀ ℕ => f k) hstep
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne (Ne.symm hik)] at this
                omega
              have hother : ∀ t : Fin (SpN n), t ≠ i → t ≠ k → β t = α t := by
                intro t hti htk
                have := congrArg (fun f : Fin (SpN n) →₀ ℕ => f t) hstep
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hti,
                  Finsupp.single_eq_of_ne htk, Nat.sub_zero, add_zero] at this
                exact this.symm
              have hprod_eq : Pβ * ((α i : ℚ) * spW n i) = Pα * ((β k : ℚ) * spW n k) := by
                dsimp only [Pα, Pβ]
                have hk_mem : k ∈ (Finset.univ : Finset (Fin (SpN n))).erase i :=
                  Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
                have hβ1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin (SpN n)))
                  (fun t => ((β t).factorial : ℚ) * (spW n t) ^ (β t)) (Finset.mem_univ i)
                have hβ2 := Finset.mul_prod_erase ((Finset.univ : Finset (Fin (SpN n))).erase i)
                  (fun t => ((β t).factorial : ℚ) * (spW n t) ^ (β t)) hk_mem
                have hα1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin (SpN n)))
                  (fun t => ((α t).factorial : ℚ) * (spW n t) ^ (α t)) (Finset.mem_univ i)
                have hα2 := Finset.mul_prod_erase ((Finset.univ : Finset (Fin (SpN n))).erase i)
                  (fun t => ((α t).factorial : ℚ) * (spW n t) ^ (α t)) hk_mem
                rw [← hβ1, ← hβ2, ← hα1, ← hα2]
                have hrest :
                    (∏ t ∈ ((Finset.univ : Finset (Fin (SpN n))).erase i).erase k,
                      ((β t).factorial : ℚ) * (spW n t) ^ (β t)) =
                    (∏ t ∈ ((Finset.univ : Finset (Fin (SpN n))).erase i).erase k,
                      ((α t).factorial : ℚ) * (spW n t) ^ (α t)) := by
                  refine Finset.prod_congr rfl fun t ht => ?_
                  have htk : t ≠ k := Finset.ne_of_mem_erase ht
                  have hti : t ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
                  rw [hother t hti htk]
                rw [hrest]
                have hfaci : ((α i).factorial : ℚ) = (α i : ℚ) * ((β i).factorial : ℚ) := by
                  rw [hβi, Nat.factorial_succ]; push_cast; ring
                have hfack : ((β k).factorial : ℚ) = (β k : ℚ) * ((α k).factorial : ℚ) := by
                  rw [hβk_eq, Nat.factorial_succ]; push_cast; ring
                have hpowi : (spW n i) ^ (α i) = spW n i * (spW n i) ^ (β i) := by
                  rw [hβi, pow_succ']
                have hpowk : (spW n k) ^ (β k) = spW n k * (spW n k) ^ (α k) := by
                  rw [hβk_eq, pow_succ']
                rw [hfaci, hfack, hpowi, hpowk]; ring
              have hadj : spW n k * sc ℚ (SpAlg ℚ n) r i k =
                  (spS n r : ℚ) * spW n i * sc ℚ (SpAlg ℚ n) r k i :=
                spBasis_sc_adjoint n r i k
              have hwi : spW n i ≠ 0 := (spW_pos n i).ne'
              have hP1 : Pβ * (α i : ℚ) = (Pα * ((β k : ℚ) * spW n k)) / spW n i := by
                rw [eq_div_iff hwi]; linarith
              have hdiv : ((spS n r : ℚ) * spW n i * sc ℚ (SpAlg ℚ n) r k i) / spW n i =
                  (spS n r : ℚ) * sc ℚ (SpAlg ℚ n) r k i := by
                rw [show (spS n r : ℚ) * spW n i * sc ℚ (SpAlg ℚ n) r k i =
                    ((spS n r : ℚ) * sc ℚ (SpAlg ℚ n) r k i) * spW n i by ring,
                  mul_div_cancel_right₀ _ hwi]
              change (α i : ℚ) * sc ℚ (SpAlg ℚ n) r i k * Pβ =
                (spS n r : ℚ) * ((β k : ℚ) * sc ℚ (SpAlg ℚ n) r k i * Pα)
              calc (α i : ℚ) * sc ℚ (SpAlg ℚ n) r i k * Pβ
                  = sc ℚ (SpAlg ℚ n) r i k * (Pβ * (α i : ℚ)) := by ring
                _ = sc ℚ (SpAlg ℚ n) r i k * ((Pα * ((β k : ℚ) * spW n k)) / spW n i) := by rw [hP1]
                _ = ((spW n k * sc ℚ (SpAlg ℚ n) r i k) / spW n i) * (β k : ℚ) * Pα := by ring
                _ = (((spS n r : ℚ) * spW n i * sc ℚ (SpAlg ℚ n) r k i) / spW n i) * (β k : ℚ) * Pα := by
                    rw [hadj]
                _ = (spS n r : ℚ) * ((β k : ℚ) * sc ℚ (SpAlg ℚ n) r k i * Pα) := by
                    rw [hdiv]; ring
            · have hrev_ne : α ≠ β - Finsupp.single k 1 + Finsupp.single i 1 := by
                intro heq
                apply hstep
                ext t
                have ht := congrArg (fun f : Fin (SpN n) →₀ ℕ => f t) heq
                simp only [Finsupp.add_apply, Finsupp.tsub_apply] at ht ⊢
                by_cases hti : t = i
                · subst hti
                  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hik] at ht ⊢
                  omega
                · by_cases htk : t = k
                  · subst htk
                    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hik)] at ht ⊢
                    omega
                  · simp only [Finsupp.single_eq_of_ne hti, Finsupp.single_eq_of_ne htk] at ht ⊢
                    omega
              rw [if_neg hstep, if_neg hrev_ne]; ring

noncomputable def casimirPolyOp (R : Type) [Field R] [CharZero R] (n : ℕ) :
    Module.End R (MvPolynomial (Fin (SpN n)) R) :=
  ∑ r : Fin (SpN n),
    (((spS n r : ℚ) / spW n r : ℚ) : R) •
      (lieDeriv (sc R (SpAlg R n)) r ∘ₗ lieDeriv (sc R (SpAlg R n)) r)

lemma fischerDot_casimirPolyOp_symm (n : ℕ) (P Q : MvPolynomial (Fin (SpN n)) ℚ) :
    fischerDot (spW n) (casimirPolyOp ℚ n P) Q =
      fischerDot (spW n) P (casimirPolyOp ℚ n Q) := by
  simp only [casimirPolyOp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Rat.cast_id, fischerDot_sum_left, fischerDot_sum_right, fischerDot_smul_left,
    fischerDot_smul_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [fischerDot_lieDeriv_adjoint, fischerDot_lieDeriv_adjoint]
  have hs2 := spS_mul_self_rat n r
  calc (spS n r : ℚ) / spW n r * ((spS n r : ℚ) * ((spS n r : ℚ) *
        fischerDot (spW n) P (lieDeriv (sc ℚ (SpAlg ℚ n)) r (lieDeriv (sc ℚ (SpAlg ℚ n)) r Q))))
      = (spS n r : ℚ) / spW n r * ((spS n r : ℚ) * (spS n r : ℚ)) *
        fischerDot (spW n) P (lieDeriv (sc ℚ (SpAlg ℚ n)) r (lieDeriv (sc ℚ (SpAlg ℚ n)) r Q)) := by ring
    _ = _ := by rw [hs2, mul_one]

lemma fischerDot_casimirPolyOp_pow_symm (n : ℕ) :
    ∀ (k : ℕ) (P Q : MvPolynomial (Fin (SpN n)) ℚ),
      fischerDot (spW n) (((casimirPolyOp ℚ n) ^ k) P) Q =
        fischerDot (spW n) P (((casimirPolyOp ℚ n) ^ k) Q) := by
  intro k
  induction k with
  | zero => intro P Q; rfl
  | succ k ih =>
    intro P Q
    conv_lhs => rw [pow_succ', Module.End.mul_apply]
    rw [fischerDot_casimirPolyOp_symm, ih, ← Module.End.mul_apply, ← pow_succ]

lemma fischerDot_aeval_casimirPolyOp_symm (n : ℕ) (p : Polynomial ℚ)
    (P Q : MvPolynomial (Fin (SpN n)) ℚ) :
    fischerDot (spW n) (Polynomial.aeval (casimirPolyOp ℚ n) p P) Q =
      fischerDot (spW n) P (Polynomial.aeval (casimirPolyOp ℚ n) p Q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, LinearMap.add_apply, fischerDot_add_left, fischerDot_add_right, hp₁, hp₂]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, fischerDot_smul_left, fischerDot_smul_right]
    rw [fischerDot_casimirPolyOp_pow_symm]

lemma lieDeriv_casimirPoly_eq_zero (n : ℕ) (r : Fin (SpN n)) :
    lieDeriv (sc ℚ (SpAlg ℚ n)) r (casimirPoly (spS n) (spW n)) = 0 := by
  have hexpand : lieDeriv (sc ℚ (SpAlg ℚ n)) r (casimirPoly (spS n) (spW n)) =
      ∑ i : Fin (SpN n), ∑ k : Fin (SpN n),
        ((2 : ℚ) * ((spS n i : ℚ) / spW n i) * sc ℚ (SpAlg ℚ n) r i k) •
          (MvPolynomial.X i * MvPolynomial.X k) := by
    rw [lieDeriv_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpderiv : MvPolynomial.pderiv i (casimirPoly (spS n) (spW n)) =
        ((2 : ℚ) * ((spS n i : ℚ) / spW n i)) • MvPolynomial.X i := by
      unfold casimirPoly
      rw [map_sum, Finset.sum_eq_single i]
      · rw [Derivation.map_smul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
          MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_ofNat]
        norm_num; ring
      · intro j _ hne
        rw [Derivation.map_smul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hne,
          mul_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hpderiv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (MvPolynomial.X k)]
    congr 1; ring
  rw [hexpand]
  let S : MvPolynomial (Fin (SpN n)) ℚ :=
    ∑ i : Fin (SpN n), ∑ k : Fin (SpN n),
      ((2 : ℚ) * ((spS n i : ℚ) / spW n i) * sc ℚ (SpAlg ℚ n) r i k) •
        (MvPolynomial.X i * MvPolynomial.X k)
  have hS_swap : S = ∑ i : Fin (SpN n), ∑ k : Fin (SpN n),
      ((2 : ℚ) * ((spS n k : ℚ) / spW n k) * sc ℚ (SpAlg ℚ n) r k i) •
        (MvPolynomial.X i * MvPolynomial.X k) := by
    dsimp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (MvPolynomial.X k)]
  have h2S : S + S = 0 := by
    conv_lhs => rhs; rw [hS_swap]
    dsimp only [S]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro k _
    rw [← add_smul]
    have hcoeff : (2 : ℚ) * ((spS n i : ℚ) / spW n i) * sc ℚ (SpAlg ℚ n) r i k +
        (2 : ℚ) * ((spS n k : ℚ) / spW n k) * sc ℚ (SpAlg ℚ n) r k i = 0 := by
      have hskew := spBasis_sc_casimir_skew n r i k
      change ((spS n i : ℚ) / spW n i) * sc ℚ (SpAlg ℚ n) r i k +
        ((spS n k : ℚ) / spW n k) * sc ℚ (SpAlg ℚ n) r k i = 0 at hskew
      linarith
    rw [hcoeff, zero_smul]
  have h2smul : (2 : ℚ) • S = 0 := by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]; exact h2S
  exact (smul_eq_zero.mp h2smul).resolve_left (by norm_num)

lemma casimirPolyOp_casimirPoly_pow (n d : ℕ) :
    casimirPolyOp ℚ n ((casimirPoly (spS n) (spW n)) ^ d) = 0 := by
  simp only [casimirPolyOp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  apply Finset.sum_eq_zero; intro r _
  rw [lieDeriv_pow, lieDeriv_casimirPoly_eq_zero, mul_zero, smul_zero, map_zero, smul_zero]

lemma aeval_casimirPolyOp_casimirPoly_pow (n d : ℕ) (p : Polynomial ℚ) :
    Polynomial.aeval (casimirPolyOp ℚ n) p ((casimirPoly (spS n) (spW n)) ^ d) =
      (p.eval 0) • (casimirPoly (spS n) (spW n)) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, hp₁, hp₂]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, Polynomial.eval_monomial]
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ, Module.End.mul_apply, casimirPolyOp_casimirPoly_pow, map_zero, smul_zero]
      simp

lemma symMap_casimirFilt (K : Type) [Field K] [CharZero K] (n d : ℕ)
    (x : uFilt K (SpAlg K n) d) :
    symMap K (SpAlg K n) d (casimirFilt K n d x).1 =
      casimirPolyOp K n (symMap K (SpAlg K n) d x.1) := by
  simp only [casimirFilt, casimirPolyOp, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  change symMap K (SpAlg K n) d
      (adOp K (SpAlg K n) (lBasis K (SpAlg K n) r)
        (adOp K (SpAlg K n) (lBasis K (SpAlg K n) r) x.1)) = _
  rw [symMap_adOp K (SpAlg K n) r (adOp_basis_mem_uFilt K (SpAlg K n) r x.2),
    symMap_adOp K (SpAlg K n) r x.2]

lemma symMap_casimirFilt_pow (K : Type) [Field K] [CharZero K] (n d : ℕ) :
    ∀ (k : ℕ) (x : uFilt K (SpAlg K n) d),
      symMap K (SpAlg K n) d (((casimirFilt K n d) ^ k) x).1 =
        ((casimirPolyOp K n) ^ k) (symMap K (SpAlg K n) d x.1) := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      symMap_casimirFilt, ih]

lemma symMap_aeval_casimirFilt (K : Type) [Field K] [CharZero K] (n d : ℕ)
    (q : Polynomial K) (x : uFilt K (SpAlg K n) d) :
    symMap K (SpAlg K n) d (Polynomial.aeval (casimirFilt K n d) q x).1 =
      Polynomial.aeval (casimirPolyOp K n) q (symMap K (SpAlg K n) d x.1) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ hq₁ hq₂ =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hq₁, hq₂]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, SetLike.val_smul, map_smul]
    rw [symMap_casimirFilt_pow]

lemma casimirPolyOp_map (K : Type) [Field K] [CharZero K] (n : ℕ)
    (P : MvPolynomial (Fin (SpN n)) ℚ) :
    casimirPolyOp K n (MvPolynomial.map (algebraMap ℚ K) P) =
      MvPolynomial.map (algebraMap ℚ K) (casimirPolyOp ℚ n P) := by
  have hsc : ∀ r i k, sc K (SpAlg K n) r i k = algebraMap ℚ K (sc ℚ (SpAlg ℚ n) r i k) :=
    fun r i k => (spBasis_sc_ratCast K n r i k).trans (eq_ratCast (algebraMap ℚ K) _).symm
  simp only [casimirPolyOp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Rat.cast_id, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lieDeriv_map (algebraMap ℚ K) _ _ hsc, lieDeriv_map (algebraMap ℚ K) _ _ hsc,
    eq_ratCast]

lemma casimirPolyOp_pow_map (K : Type) [Field K] [CharZero K] (n : ℕ) :
    ∀ (k : ℕ) (P : MvPolynomial (Fin (SpN n)) ℚ),
      ((casimirPolyOp K n) ^ k) (MvPolynomial.map (algebraMap ℚ K) P) =
        MvPolynomial.map (algebraMap ℚ K) (((casimirPolyOp ℚ n) ^ k) P) := by
  intro k
  induction k with
  | zero => intro P; rfl
  | succ k ih =>
    intro P
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, casimirPolyOp_map]

lemma aeval_casimirPolyOp_map (K : Type) [Field K] [CharZero K] (n : ℕ)
    (p : Polynomial ℚ) (P : MvPolynomial (Fin (SpN n)) ℚ) :
    Polynomial.aeval (casimirPolyOp K n) (p.map (algebraMap ℚ K))
        (MvPolynomial.map (algebraMap ℚ K) P) =
      MvPolynomial.map (algebraMap ℚ K) (Polynomial.aeval (casimirPolyOp ℚ n) p P) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hp₁, hp₂]
  | monomial k a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    simp only [Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
      casimirPolyOp_pow_map]

end FischerAdjoint

section MainProof

lemma mem_center_of_adOp_basis_eq_zero (K : Type) [Field K] [CharZero K] (n : ℕ)
    {z : SpU K n} (hz : ∀ r : Fin (SpN n), adOp K (SpAlg K n) (spBasis K n r) z = 0) :
    z ∈ Subalgebra.center K (SpU K n) := by
  have hcomm_ι : ∀ g : SpAlg K n,
      UniversalEnvelopingAlgebra.ι K g * z = z * UniversalEnvelopingAlgebra.ι K g := by
    intro g
    have hg : g = ∑ r : Fin (SpN n), (spBasis K n).repr g r • spBasis K n r :=
      ((spBasis K n).sum_repr g).symm
    rw [hg, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
    congr 1
    exact sub_eq_zero.mp (hz r)
  have hcomm_tensor : ∀ y : TensorAlgebra K (SpAlg K n),
      UniversalEnvelopingAlgebra.mkAlgHom K (SpAlg K n) y * z =
        z * UniversalEnvelopingAlgebra.mkAlgHom K (SpAlg K n) y := by
    intro y
    induction y using TensorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes, Algebra.commutes]
    | ι g =>
      exact hcomm_ι g
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add, add_mul, mul_add, h₁, h₂]
    | mul y₁ y₂ h₁ h₂ =>
      rw [map_mul, mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]
  rw [Subalgebra.mem_center_iff]
  intro y
  rcases Quotient.exists_rep y with ⟨t, rfl⟩
  exact hcomm_tensor t

end MainProof

end OMA.P_mo_365710_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1.H2 := by
  open OMA.P_mo_365710_R1_H4_R1_H2 in
  intro K _ _ _ n _ D _ _ f hf x hx
  let U := SpU K n
  have hfinj : Function.Injective f := hf.1
  have hf_ne_zero : ∀ {y : U}, y ≠ 0 → f y ≠ 0 := fun hy h0 =>
    hy (hfinj (by rw [h0, map_zero]))
  have hx_comm : ∀ d : D, d * x = x * d := fun d => (Subring.mem_center_iff.mp hx d)
  -- Two-sided denominator ideal J = { b : U | ∃ a : U, f a = f b * x }
  let J : Set U := { b | ∃ a : U, f a = f b * x }
  have hJ_zero : (0 : U) ∈ J := ⟨0, by simp⟩
  have hJ_add : ∀ {b₁ b₂ : U}, b₁ ∈ J → b₂ ∈ J → b₁ + b₂ ∈ J := by
    rintro b₁ b₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    exact ⟨a₁ + a₂, by rw [map_add, map_add, add_mul, h₁, h₂]⟩
  have hJ_sub : ∀ {b₁ b₂ : U}, b₁ ∈ J → b₂ ∈ J → b₁ - b₂ ∈ J := by
    rintro b₁ b₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    exact ⟨a₁ - a₂, by rw [map_sub, map_sub, sub_mul, h₁, h₂]⟩
  have hJ_smul : ∀ (c : K) {b : U}, b ∈ J → c • b ∈ J := by
    rintro c b ⟨a, ha⟩
    exact ⟨c • a, by rw [map_smul, map_smul, smul_mul_assoc, ha]⟩
  have hJ_mul_left : ∀ (y : U) {b : U}, b ∈ J → y * b ∈ J := by
    rintro y b ⟨a, ha⟩
    exact ⟨y * a, by rw [map_mul, map_mul, mul_assoc, ha]⟩
  have hJ_mul_right : ∀ {b : U} (y : U), b ∈ J → b * y ∈ J := by
    rintro b y ⟨a, ha⟩
    exact ⟨a * y, by rw [map_mul, map_mul, ha, mul_assoc, ← hx_comm (f y), ← mul_assoc]⟩
  have hJ_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → U), (∀ i ∈ s, g i ∈ J) → (∑ i ∈ s, g i) ∈ J := by
    intro ι s g hg
    classical
    induction s using Finset.induction with
    | empty => simpa using hJ_zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hJ_add (hg i (Finset.mem_insert_self i s))
        (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
  have hJ_adOp : ∀ (g : SpAlg K n) {b : U}, b ∈ J → adOp K (SpAlg K n) g b ∈ J := fun g b hb =>
    hJ_sub (hJ_mul_left _ hb) (hJ_mul_right _ hb)
  have hJ_casimir : ∀ (m : ℕ) (y : uFilt K (SpAlg K n) m),
      y.1 ∈ J → (casimirFilt K n m y).1 ∈ J := by
    intro m y hy
    simp only [casimirFilt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    exact hJ_sum Finset.univ _ fun r _ => hJ_smul _ (hJ_adOp _ (hJ_adOp _ hy))
  have hJ_casimir_pow : ∀ (m k : ℕ) (y : uFilt K (SpAlg K n) m),
      y.1 ∈ J → (((casimirFilt K n m) ^ k) y).1 ∈ J := by
    intro m k
    induction k with
    | zero => intro y hy; exact hy
    | succ k ih =>
      intro y hy
      rw [pow_succ', Module.End.mul_apply]
      exact hJ_casimir m _ (ih y hy)
  have hJ_aeval : ∀ (m : ℕ) (q : Polynomial K) (y : uFilt K (SpAlg K n) m),
      y.1 ∈ J → (Polynomial.aeval (casimirFilt K n m) q y).1 ∈ J := by
    intro m q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      intro y hy
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
      exact hJ_add (hq₁ y hy) (hq₂ y hy)
    | monomial k a =>
      intro y hy
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
        LinearMap.smul_apply, Module.End.one_apply, SetLike.val_smul]
      exact hJ_smul a (hJ_casimir_pow m k y hy)
  -- Pick a nonzero b₀ ∈ J from IsFractionEmbedding
  rcases hf.2 x with ⟨a₀, b₀, hb₀_ne, hx_eq⟩
  change x = f a₀ * (f b₀)⁻¹ at hx_eq
  have hb₀_J : b₀ ∈ J := by
    refine ⟨a₀, ?_⟩
    have hfb₀ : f b₀ ≠ 0 := hf_ne_zero hb₀_ne
    calc f a₀ = f a₀ * (f b₀)⁻¹ * f b₀ := by rw [mul_assoc, inv_mul_cancel₀ hfb₀, mul_one]
      _ = x * f b₀ := by rw [← hx_eq]
      _ = f b₀ * x := (hx_comm (f b₀)).symm
  -- Take minimal filtration degree d of b₀ so its leading symbol P = symMap d b₀ is nonzero
  classical
  let d : ℕ := Nat.find (exists_mem_uFilt K (SpAlg K n) b₀)
  have hb₀_filt : b₀ ∈ uFilt K (SpAlg K n) d := Nat.find_spec (exists_mem_uFilt K (SpAlg K n) b₀)
  let P : MvPolynomial (Fin (SpN n)) K := symMap K (SpAlg K n) d b₀
  have hP_hom : P.IsHomogeneous d := symMap_isHomogeneous K (SpAlg K n) d b₀
  have hP_ne : P ≠ 0 := by
    intro h0
    rcases (symMap_eq_zero_iff K (SpAlg K n) hb₀_filt).mp h0 with ⟨_, hb0⟩ | ⟨hd1, hlt⟩
    · exact hb₀_ne hb0
    · exact Nat.find_min (exists_mem_uFilt K (SpAlg K n) b₀) (show d - 1 < d by omega) hlt
  -- Decompose P over a finite ℚ-basis of the ℚ-span of its coefficients in K
  let coeffs : Finset K := P.support.image P.coeff
  let V : Submodule ℚ K := Submodule.span ℚ (coeffs : Set K)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ coeffs.finite_toSet
  let m := Module.finrank ℚ V
  let e : Module.Basis (Fin m) ℚ V := Module.finBasis ℚ V
  have hcoeff_mem : ∀ α ∈ P.support, P.coeff α ∈ V := fun α hα =>
    Submodule.subset_span (Finset.mem_image.mpr ⟨α, hα, rfl⟩)
  let Ps : Fin m → MvPolynomial (Fin (SpN n)) ℚ := fun s =>
    ∑ α ∈ P.support.attach,
      MvPolynomial.monomial α.1 (e.repr ⟨P.coeff α.1, hcoeff_mem α.1 α.2⟩ s)
  have hP_decomp : P = ∑ s : Fin m, (e s : K) • MvPolynomial.map (algebraMap ℚ K) (Ps s) := by
    ext β
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_map, eq_ratCast]
    by_cases hβ : β ∈ P.support
    · have hPs_coeff : ∀ s : Fin m, (Ps s).coeff β = e.repr ⟨P.coeff β, hcoeff_mem β hβ⟩ s := by
        intro s
        simp only [Ps, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single ⟨β, hβ⟩]
        · simp
        · intro α _ hne
          have : α.1 ≠ β := fun h => hne (Subtype.ext h)
          rw [if_neg this]
        · intro h; exact absurd (Finset.mem_attach _ _) h
      simp_rw [hPs_coeff]
      have hrepr := (e.sum_repr ⟨P.coeff β, hcoeff_mem β hβ⟩).symm
      have hval := congrArg Subtype.val hrepr
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Algebra.smul_def,
        eq_ratCast] at hval
      conv_lhs => rw [hval]
      refine Finset.sum_congr rfl fun s _ => mul_comm _ _
    · have hPβ : P.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
      rw [hPβ]
      symm
      apply Finset.sum_eq_zero; intro s _
      have hPs0 : (Ps s).coeff β = 0 := by
        simp only [Ps, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        apply Finset.sum_eq_zero; intro α _
        have : α.1 ≠ β := fun h => hβ (h ▸ α.2)
        rw [if_neg this]
      rw [hPs0, Rat.cast_zero, mul_zero]
  have hPs_hom : ∀ s : Fin m, (Ps s).IsHomogeneous d := by
    intro s α hα
    have hmem : α ∈ P.support := by
      by_contra hnot
      apply hα
      simp only [Ps, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      apply Finset.sum_eq_zero; intro β _
      have : β.1 ≠ α := fun h => hnot (h ▸ β.2)
      rw [if_neg this]
    exact hP_hom (MvPolynomial.mem_support_iff.mp hmem)
  have hex_s₀ : ∃ s₀ : Fin m, Ps s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP_ne
    rw [hP_decomp]
    apply Finset.sum_eq_zero; intro s _
    rw [hall s, map_zero, smul_zero]
  rcases hex_s₀ with ⟨s₀, hPs₀_ne⟩
  -- Lift transposePoly (spS n) (Ps s₀) to u ∈ uFilt K _ d
  let Q₀ : MvPolynomial (Fin (SpN n)) ℚ := transposePoly (spS n) (Ps s₀)
  have hQ₀_hom : Q₀.IsHomogeneous d := by
    intro α hα
    rw [transposePoly_coeff] at hα
    exact hPs_hom s₀ (left_ne_zero_of_mul hα)
  have hQ₀K_hom : (MvPolynomial.map (algebraMap ℚ K) Q₀).IsHomogeneous d := by
    intro α hα
    rw [MvPolynomial.coeff_map] at hα
    exact hQ₀_hom (fun h0 => hα (by rw [h0, map_zero]))
  rcases symMap_surjective K (SpAlg K n) d (MvPolynomial.map (algebraMap ℚ K) Q₀) hQ₀K_hom with
    ⟨u, hu_filt, hu_sym⟩
  -- Apply the Reynolds projector for degree d + d to b₀ * u
  rcases exists_reynolds_poly n (d + d) with ⟨Prey, hPrey_eval0, hPrey_ann⟩
  have hbu_filt : b₀ * u ∈ uFilt K (SpAlg K n) (d + d) :=
    uFilt_mul_mem K (SpAlg K n) hb₀_filt hu_filt
  let zFilt : uFilt K (SpAlg K n) (d + d) :=
    Polynomial.aeval (casimirFilt K n (d + d)) (Prey.map (algebraMap ℚ K)) ⟨b₀ * u, hbu_filt⟩
  let z : U := zFilt.1
  have hz_J : z ∈ J := hJ_aeval (d + d) (Prey.map (algebraMap ℚ K)) ⟨b₀ * u, hbu_filt⟩
    (hJ_mul_right u hb₀_J)
  have hz_center : z ∈ Subalgebra.center K U := by
    apply mem_center_of_adOp_basis_eq_zero K n
    intro r
    have hcas0 : casimirFilt K n (d + d) zFilt = 0 :=
      casimirFilt_K_aeval_reynolds K n (d + d) Prey hPrey_ann ⟨b₀ * u, hbu_filt⟩
    exact casimirFilt_K_eq_zero_imp_adOp_zero K n (d + d) zFilt hcas0 r
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hsym0 : symMap K (SpAlg K n) (d + d) z = 0 := by rw [hz0, map_zero]
    rw [show z = zFilt.1 from rfl, symMap_aeval_casimirFilt,
      symMap_mul K (SpAlg K n) hb₀_filt hu_filt, hu_sym] at hsym0
    change Polynomial.aeval (casimirPolyOp K n) (Prey.map (algebraMap ℚ K))
        (P * MvPolynomial.map (algebraMap ℚ K) Q₀) = 0 at hsym0
    rw [hP_decomp, Finset.sum_mul, map_sum] at hsym0
    have hterm_eq : ∀ s : Fin m,
        Polynomial.aeval (casimirPolyOp K n) (Prey.map (algebraMap ℚ K))
          (((e s : K) • MvPolynomial.map (algebraMap ℚ K) (Ps s)) *
            MvPolynomial.map (algebraMap ℚ K) Q₀) =
        (e s : K) • MvPolynomial.map (algebraMap ℚ K)
          (Polynomial.aeval (casimirPolyOp ℚ n) Prey (Ps s * Q₀)) := by
      intro s
      rw [smul_mul_assoc, map_smul, ← map_mul, aeval_casimirPolyOp_map]
    simp_rw [hterm_eq] at hsym0
    -- Use ℚ-linear independence of e to deduce aeval casimirPolyOp Prey (Ps s₀ * Q₀) = 0
    have hli : LinearIndependent ℚ (fun s : Fin m => (e s : K)) :=
      e.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    have hPs₀_zero : Polynomial.aeval (casimirPolyOp ℚ n) Prey (Ps s₀ * Q₀) = 0 := by
      ext α
      rw [MvPolynomial.coeff_zero]
      have hc := congrArg (MvPolynomial.coeff α) hsym0
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
      have hlin : ∑ s : Fin m,
          ((Polynomial.aeval (casimirPolyOp ℚ n) Prey (Ps s * Q₀)).coeff α) • (e s : K) = 0 := by
        rw [← hc]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_map, Algebra.smul_def,
          eq_ratCast, mul_comm]
      exact Fintype.linearIndependent_iff.mp hli _ hlin s₀
    -- Contradict positivity of fischerDot (Ps s₀ * Q₀) (casimirPoly ^ d)
    have hpos : 0 < fischerDot (spW n) (Ps s₀ * Q₀) ((casimirPoly (spS n) (spW n)) ^ d) :=
      fischerDot_mul_casimirPoly_pow (spS n) (spS_sq n) (spW n) (spW_pos n) d
        (Ps s₀) (hPs_hom s₀) hPs₀_ne
    have hzero : fischerDot (spW n) (Ps s₀ * Q₀) ((casimirPoly (spS n) (spW n)) ^ d) = 0 := by
      calc fischerDot (spW n) (Ps s₀ * Q₀) ((casimirPoly (spS n) (spW n)) ^ d)
          = fischerDot (spW n) (Ps s₀ * Q₀)
              ((Prey.eval 0) • (casimirPoly (spS n) (spW n)) ^ d) := by
            rw [hPrey_eval0, one_smul]
        _ = fischerDot (spW n) (Ps s₀ * Q₀)
              (Polynomial.aeval (casimirPolyOp ℚ n) Prey ((casimirPoly (spS n) (spW n)) ^ d)) := by
            rw [aeval_casimirPolyOp_casimirPoly_pow]
        _ = fischerDot (spW n)
              (Polynomial.aeval (casimirPolyOp ℚ n) Prey (Ps s₀ * Q₀))
              ((casimirPoly (spS n) (spW n)) ^ d) := by
            rw [fischerDot_aeval_casimirPolyOp_symm]
        _ = 0 := by rw [hPs₀_zero, fischerDot_zero_left]
    linarith
  -- Extract numerator a ∈ Subalgebra.center K U with f a = f z * x
  rcases hz_J with ⟨a, ha_eq⟩
  have ha_center : a ∈ Subalgebra.center K U := by
    rw [Subalgebra.mem_center_iff]
    intro y
    apply hfinj
    have hyz : y * z = z * y := (Subalgebra.mem_center_iff.mp hz_center y)
    calc f (y * a) = f y * f a := map_mul f y a
      _ = f y * (f z * x) := by rw [ha_eq]
      _ = (f y * f z) * x := by rw [mul_assoc]
      _ = f (y * z) * x := by rw [map_mul]
      _ = f (z * y) * x := by rw [hyz]
      _ = (f z * f y) * x := by rw [map_mul]
      _ = f z * (f y * x) := by rw [mul_assoc]
      _ = f z * (x * f y) := by rw [hx_comm (f y)]
      _ = (f z * x) * f y := by rw [mul_assoc]
      _ = f a * f y := by rw [ha_eq]
      _ = f (a * y) := (map_mul f a y).symm
  refine ⟨a, ha_center, z, hz_center, hz_ne, ?_⟩
  have hfz : f z ≠ 0 := hf_ne_zero hz_ne
  calc x = x * (f z * (f z)⁻¹) := by rw [mul_inv_cancel₀ hfz, mul_one]
    _ = (x * f z) * (f z)⁻¹ := by rw [mul_assoc]
    _ = (f z * x) * (f z)⁻¹ := by rw [hx_comm (f z)]
    _ = f a * (f z)⁻¹ := by rw [ha_eq]

