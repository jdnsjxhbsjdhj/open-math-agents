import OMAReductions.R_oeis_a351984_R1_H1_R1

/-
Proof of `oeis-a351984.R1.H1.R1.H1` (Spezia's factorial question for `n = 6`
symmetric binary matrices, OEIS A351984):
`Nat.card {A : BinaryMatrix 6 // Maximizer A} = Nat.factorial 6`.

Strategy:
1. Simultaneous row/column permutation `conj σ A = A.submatrix σ σ` preserves
   symmetry, determinant, adjugate squared Frobenius norm, and `Maximizer`.
2. The `S_6`-invariant vertex key
   `vkey A i = (A i i).toNat * 10000 + deg A i * 100 + deg2 A i`
   satisfies `vkey (conj σ A) i = vkey A (σ i)`. By `Tuple.sort`, every
   symmetric `6 × 6` binary matrix is conjugate to one with `Monotone (vkey M)`.
3. Out of all `2^21` symmetric `6 × 6` binary matrices, only `7,034` satisfy
   `Monotone (vkey M)`. Using a zero-skipping raw-Boolean cofactor evaluator
   proved equal to `M.det` and `∑ i, ∑ j, M.adjugate i j ^ 2`, `decide +kernel`
   over the 7 diagonal-weight slices certifies that every invertible
   `vkey`-sorted matrix satisfies `S ≤ 138 * D^2`, with equality uniquely at a
   single matrix `A*` (`w = 3`, `D = 1`, `S = 138`).
4. Because `vkey A* = (320, 321, 322, 10319, 10322, 10428)` is strictly
   increasing (`StrictMono (vkey A*)`), the stabilizer of `A*` in `S_6` is
   trivial (`σ ↦ conj σ A*` is injective), and every maximizer lies in the
   `S_6`-orbit of `A*`. Thus `Equiv.Perm (Fin 6) ≃ {A // Maximizer A}`, giving
   cardinality `Nat.factorial 6`.
-/

namespace OMA.P_oeis_a351984_R1_H1_R1_H1

open OMA.S_oeis_a351984 OMA.R_oeis_a351984_R1

/- Section 1: Conjugation invariance of determinant, adjugate norm, and vkey. -/

private def conj (σ : Equiv.Perm (Fin 6)) (A : BinaryMatrix 6) : BinaryMatrix 6 :=
  A.submatrix σ σ

private theorem conj_symm (σ : Equiv.Perm (Fin 6)) {A : BinaryMatrix 6}
    (hA : ∀ i j, A i j = A j i) : ∀ i j, conj σ A i j = conj σ A j i :=
  fun i j => hA (σ i) (σ j)

private theorem map_conj (σ : Equiv.Perm (Fin 6)) (A : BinaryMatrix 6) :
    (conj σ A).map Bool.toInt = (A.map Bool.toInt).submatrix σ σ := by
  ext i j; rfl

private theorem det_conj (σ : Equiv.Perm (Fin 6)) (A : BinaryMatrix 6) :
    ((conj σ A).map Bool.toInt).det = (A.map Bool.toInt).det := by
  rw [map_conj, Matrix.det_submatrix_equiv_self]

private theorem adjugate_submatrix_equiv_self (σ : Equiv.Perm (Fin 6))
    (M : Matrix (Fin 6) (Fin 6) ℤ) (hM : M.det ≠ 0) :
    (M.submatrix σ σ).adjugate = M.adjugate.submatrix σ σ := by
  let B := M.adjugate.submatrix σ σ
  have hmul : M.submatrix σ σ * B = M.det • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, B, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [Equiv.sum_comp σ (fun k => M (σ i) k * M.adjugate k (σ j))]
    have hma := congr_fun (congr_fun (Matrix.mul_adjugate M) (σ i)) (σ j)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hma
    rw [hma]
    simp [σ.injective.eq_iff]
  have hdet : (M.submatrix σ σ).det = M.det := Matrix.det_submatrix_equiv_self σ M
  have h1 : (M.submatrix σ σ).adjugate * (M.submatrix σ σ * B) =
      (M.submatrix σ σ).adjugate * (M.det • (1 : Matrix (Fin 6) (Fin 6) ℤ)) :=
    congrArg ((M.submatrix σ σ).adjugate * ·) hmul
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hdet, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at h1
  ext i j
  have hij := congr_fun (congr_fun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact (mul_left_cancel₀ hM hij).symm

private theorem adjSq_conj (σ : Equiv.Perm (Fin 6)) (A : BinaryMatrix 6)
    (hdet : (A.map Bool.toInt).det ≠ 0) :
    ∑ i, ∑ j, ((conj σ A).map Bool.toInt).adjugate i j ^ 2 =
      ∑ i, ∑ j, (A.map Bool.toInt).adjugate i j ^ 2 := by
  rw [map_conj, adjugate_submatrix_equiv_self σ (A.map Bool.toInt) hdet]
  simp only [Matrix.submatrix_apply]
  rw [Equiv.sum_comp σ (fun i => ∑ j, (A.map Bool.toInt).adjugate i (σ j) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp σ (fun j => (A.map Bool.toInt).adjugate i j ^ 2)

private theorem admissible_conj (σ : Equiv.Perm (Fin 6)) (A : BinaryMatrix 6) :
    Admissible (conj σ A) ↔ Admissible A := by
  rw [admissible_iff, admissible_iff, det_conj]
  constructor
  · rintro ⟨hs, hd⟩
    refine ⟨fun i j => ?_, hd⟩
    have := hs (σ.symm i) (σ.symm j)
    simpa [conj] using this
  · rintro ⟨hs, hd⟩
    exact ⟨conj_symm σ hs, hd⟩

private def deg (A : BinaryMatrix 6) (i : Fin 6) : ℕ :=
  ∑ j : Fin 6, (A i j).toNat

private def deg2 (A : BinaryMatrix 6) (i : Fin 6) : ℕ :=
  ∑ j : Fin 6, (A i j).toNat * (2 * deg A j + (A j j).toNat)

private def vkey (A : BinaryMatrix 6) (i : Fin 6) : ℕ :=
  (A i i).toNat * 10000 + deg A i * 100 + deg2 A i

private theorem deg_conj (σ : Equiv.Perm (Fin 6)) (A : BinaryMatrix 6) (i : Fin 6) :
    deg (conj σ A) i = deg A (σ i) := by
  unfold deg conj
  exact Equiv.sum_comp σ (fun j => (A (σ i) j).toNat)

private theorem deg2_conj (σ : Equiv.Perm (Fin 6)) (A : BinaryMatrix 6) (i : Fin 6) :
    deg2 (conj σ A) i = deg2 A (σ i) := by
  unfold deg2
  have h1 : ∀ j, (conj σ A i j).toNat * (2 * deg (conj σ A) j + (conj σ A j j).toNat) =
      (A (σ i) (σ j)).toNat * (2 * deg A (σ j) + (A (σ j) (σ j)).toNat) := by
    intro j
    rw [deg_conj]
    rfl
  simp_rw [h1]
  exact Equiv.sum_comp σ (fun j => (A (σ i) j).toNat * (2 * deg A j + (A j j).toNat))

private theorem vkey_conj (σ : Equiv.Perm (Fin 6)) (A : BinaryMatrix 6) (i : Fin 6) :
    vkey (conj σ A) i = vkey A (σ i) := by
  unfold vkey
  rw [deg_conj, deg2_conj]
  rfl

private theorem exists_monotone_vkey (A : BinaryMatrix 6) :
    ∃ σ : Equiv.Perm (Fin 6), Monotone (vkey (conj σ A)) := by
  refine ⟨Tuple.sort (vkey A), ?_⟩
  intro i j hij
  rw [vkey_conj, vkey_conj]
  exact Tuple.monotone_sort (vkey A) hij

private theorem deg_le_six (A : BinaryMatrix 6) (i : Fin 6) : deg A i ≤ 6 := by
  unfold deg
  calc ∑ j : Fin 6, (A i j).toNat
      ≤ ∑ _j : Fin 6, 1 := Finset.sum_le_sum fun j _ => by cases A i j <;> decide
    _ = 6 := by decide

private theorem deg2_le_78 (A : BinaryMatrix 6) (i : Fin 6) : deg2 A i ≤ 78 := by
  unfold deg2
  calc ∑ j : Fin 6, (A i j).toNat * (2 * deg A j + (A j j).toNat)
      ≤ ∑ _j : Fin 6, 13 := Finset.sum_le_sum fun j _ => by
        have hdj := deg_le_six A j
        cases A i j <;> cases A j j <;> simp <;> omega
    _ = 78 := by decide

private theorem diag_monotone_of_vkey_monotone {A : BinaryMatrix 6}
    (hm : Monotone (vkey A)) : Monotone (fun i => (A i i).toNat) := by
  intro i j hij
  have hv := hm hij
  unfold vkey at hv
  have hd1 := deg_le_six A i
  have hd2 := deg_le_six A j
  have he1 := deg2_le_78 A i
  have he2 := deg2_le_78 A j
  cases hAi : A i i <;> cases hAj : A j j <;> simp_all
  omega

/- Section 2: Zero-skipping raw-Boolean determinant and symmetric adjugate norm. -/

private def det2 (a b c d : Bool) : ℤ :=
  (if a && d then 1 else 0) - (if b && c then 1 else 0)

private def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) : ℤ :=
  (if a00 then det2 a11 a12 a21 a22 else 0) -
  (if a01 then det2 a10 a12 a20 a22 else 0) +
  (if a02 then det2 a10 a11 a20 a21 else 0)

private def det4
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Bool) : ℤ :=
  (if a00 then det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 else 0) -
  (if a01 then det3 a10 a12 a13 a20 a22 a23 a30 a32 a33 else 0) +
  (if a02 then det3 a10 a11 a13 a20 a21 a23 a30 a31 a33 else 0) -
  (if a03 then det3 a10 a11 a12 a20 a21 a22 a30 a31 a32 else 0)

private def det5
    (a00 a01 a02 a03 a04
     a10 a11 a12 a13 a14
     a20 a21 a22 a23 a24
     a30 a31 a32 a33 a34
     a40 a41 a42 a43 a44 : Bool) : ℤ :=
  (if a00 then det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 else 0) -
  (if a01 then det4 a10 a12 a13 a14 a20 a22 a23 a24 a30 a32 a33 a34 a40 a42 a43 a44 else 0) +
  (if a02 then det4 a10 a11 a13 a14 a20 a21 a23 a24 a30 a31 a33 a34 a40 a41 a43 a44 else 0) -
  (if a03 then det4 a10 a11 a12 a14 a20 a21 a22 a24 a30 a31 a32 a34 a40 a41 a42 a44 else 0) +
  (if a04 then det4 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 a40 a41 a42 a43 else 0)

private theorem bool_mul_eq (b : Bool) (x : ℤ) : b.toInt * x = if b then x else 0 := by
  cases b <;> simp

private theorem det2_eq (a b c d : Bool) :
    a.toInt * d.toInt - b.toInt * c.toInt = det2 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem det3_eq (A : BinaryMatrix 6) (r c : Fin 3 → Fin 6) :
    ((A.map Bool.toInt).submatrix r c).det =
      det3 (A (r 0) (c 0)) (A (r 0) (c 1)) (A (r 0) (c 2))
           (A (r 1) (c 0)) (A (r 1) (c 1)) (A (r 1) (c 2))
           (A (r 2) (c 0)) (A (r 2) (c 1)) (A (r 2) (c 2)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Matrix.map_apply, det3, ← det2_eq, ← bool_mul_eq]
  ring

private theorem succAbove_vals_4 :
    ((0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧ (0 : Fin 4).succAbove 2 = 3) ∧
    ((1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3) ∧
    ((2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3) ∧
    ((3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2) := by
  decide

private theorem succAbove_vals_5 :
    ((0 : Fin 5).succAbove 0 = 1 ∧ (0 : Fin 5).succAbove 1 = 2 ∧ (0 : Fin 5).succAbove 2 = 3 ∧
     (0 : Fin 5).succAbove 3 = 4) ∧
    ((1 : Fin 5).succAbove 0 = 0 ∧ (1 : Fin 5).succAbove 1 = 2 ∧ (1 : Fin 5).succAbove 2 = 3 ∧
     (1 : Fin 5).succAbove 3 = 4) ∧
    ((2 : Fin 5).succAbove 0 = 0 ∧ (2 : Fin 5).succAbove 1 = 1 ∧ (2 : Fin 5).succAbove 2 = 3 ∧
     (2 : Fin 5).succAbove 3 = 4) ∧
    ((3 : Fin 5).succAbove 0 = 0 ∧ (3 : Fin 5).succAbove 1 = 1 ∧ (3 : Fin 5).succAbove 2 = 2 ∧
     (3 : Fin 5).succAbove 3 = 4) ∧
    ((4 : Fin 5).succAbove 0 = 0 ∧ (4 : Fin 5).succAbove 1 = 1 ∧ (4 : Fin 5).succAbove 2 = 2 ∧
     (4 : Fin 5).succAbove 3 = 3) := by
  decide

private theorem det4_eq (A : BinaryMatrix 6) (r c : Fin 4 → Fin 6) :
    ((A.map Bool.toInt).submatrix r c).det =
      det4 (A (r 0) (c 0)) (A (r 0) (c 1)) (A (r 0) (c 2)) (A (r 0) (c 3))
           (A (r 1) (c 0)) (A (r 1) (c 1)) (A (r 1) (c 2)) (A (r 1) (c 3))
           (A (r 2) (c 0)) (A (r 2) (c 1)) (A (r 2) (c 2)) (A (r 2) (c 3))
           (A (r 3) (c 0)) (A (r 3) (c 1)) (A (r 3) (c 2)) (A (r 3) (c 3)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hsub : ∀ k : Fin 4,
      (((A.map Bool.toInt).submatrix r c).submatrix Fin.succ k.succAbove) =
        (A.map Bool.toInt).submatrix (r ∘ (0 : Fin 4).succAbove) (c ∘ k.succAbove) := by
    intro k; ext i j; simp [Fin.succAbove_zero]
  simp only [hsub, det3_eq, Function.comp_apply, Matrix.submatrix_apply, Matrix.map_apply,
    succAbove_vals_4.1, succAbove_vals_4.2.1, succAbove_vals_4.2.2.1, succAbove_vals_4.2.2.2,
    mul_assoc, bool_mul_eq]
  unfold det4
  generalize (if A (r 0) (c 0) then det3 (A (r 1) (c 1)) (A (r 1) (c 2)) (A (r 1) (c 3))
    (A (r 2) (c 1)) (A (r 2) (c 2)) (A (r 2) (c 3)) (A (r 3) (c 1)) (A (r 3) (c 2)) (A (r 3) (c 3)) else 0) = t0
  generalize (if A (r 0) (c 1) then det3 (A (r 1) (c 0)) (A (r 1) (c 2)) (A (r 1) (c 3))
    (A (r 2) (c 0)) (A (r 2) (c 2)) (A (r 2) (c 3)) (A (r 3) (c 0)) (A (r 3) (c 2)) (A (r 3) (c 3)) else 0) = t1
  generalize (if A (r 0) (c 2) then det3 (A (r 1) (c 0)) (A (r 1) (c 1)) (A (r 1) (c 3))
    (A (r 2) (c 0)) (A (r 2) (c 1)) (A (r 2) (c 3)) (A (r 3) (c 0)) (A (r 3) (c 1)) (A (r 3) (c 3)) else 0) = t2
  generalize (if A (r 0) (c 3) then det3 (A (r 1) (c 0)) (A (r 1) (c 1)) (A (r 1) (c 2))
    (A (r 2) (c 0)) (A (r 2) (c 1)) (A (r 2) (c 2)) (A (r 3) (c 0)) (A (r 3) (c 1)) (A (r 3) (c 2)) else 0) = t3
  norm_num
  ring

private theorem det5_eq (A : BinaryMatrix 6) (r c : Fin 5 → Fin 6) :
    ((A.map Bool.toInt).submatrix r c).det =
      det5 (A (r 0) (c 0)) (A (r 0) (c 1)) (A (r 0) (c 2)) (A (r 0) (c 3)) (A (r 0) (c 4))
           (A (r 1) (c 0)) (A (r 1) (c 1)) (A (r 1) (c 2)) (A (r 1) (c 3)) (A (r 1) (c 4))
           (A (r 2) (c 0)) (A (r 2) (c 1)) (A (r 2) (c 2)) (A (r 2) (c 3)) (A (r 2) (c 4))
           (A (r 3) (c 0)) (A (r 3) (c 1)) (A (r 3) (c 2)) (A (r 3) (c 3)) (A (r 3) (c 4))
           (A (r 4) (c 0)) (A (r 4) (c 1)) (A (r 4) (c 2)) (A (r 4) (c 3)) (A (r 4) (c 4)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have hsub : ∀ k : Fin 5,
      (((A.map Bool.toInt).submatrix r c).submatrix Fin.succ k.succAbove) =
        (A.map Bool.toInt).submatrix (r ∘ (0 : Fin 5).succAbove) (c ∘ k.succAbove) := by
    intro k; ext i j; simp [Fin.succAbove_zero]
  simp only [hsub, det4_eq, Function.comp_apply, Matrix.submatrix_apply, Matrix.map_apply,
    succAbove_vals_5.1, succAbove_vals_5.2.1, succAbove_vals_5.2.2.1, succAbove_vals_5.2.2.2.1,
    succAbove_vals_5.2.2.2.2, mul_assoc, bool_mul_eq]
  unfold det5
  generalize (if A (r 0) (c 0) then det4 (A (r 1) (c 1)) (A (r 1) (c 2)) (A (r 1) (c 3)) (A (r 1) (c 4))
    (A (r 2) (c 1)) (A (r 2) (c 2)) (A (r 2) (c 3)) (A (r 2) (c 4))
    (A (r 3) (c 1)) (A (r 3) (c 2)) (A (r 3) (c 3)) (A (r 3) (c 4))
    (A (r 4) (c 1)) (A (r 4) (c 2)) (A (r 4) (c 3)) (A (r 4) (c 4)) else 0) = t0
  generalize (if A (r 0) (c 1) then det4 (A (r 1) (c 0)) (A (r 1) (c 2)) (A (r 1) (c 3)) (A (r 1) (c 4))
    (A (r 2) (c 0)) (A (r 2) (c 2)) (A (r 2) (c 3)) (A (r 2) (c 4))
    (A (r 3) (c 0)) (A (r 3) (c 2)) (A (r 3) (c 3)) (A (r 3) (c 4))
    (A (r 4) (c 0)) (A (r 4) (c 2)) (A (r 4) (c 3)) (A (r 4) (c 4)) else 0) = t1
  generalize (if A (r 0) (c 2) then det4 (A (r 1) (c 0)) (A (r 1) (c 1)) (A (r 1) (c 3)) (A (r 1) (c 4))
    (A (r 2) (c 0)) (A (r 2) (c 1)) (A (r 2) (c 3)) (A (r 2) (c 4))
    (A (r 3) (c 0)) (A (r 3) (c 1)) (A (r 3) (c 3)) (A (r 3) (c 4))
    (A (r 4) (c 0)) (A (r 4) (c 1)) (A (r 4) (c 3)) (A (r 4) (c 4)) else 0) = t2
  generalize (if A (r 0) (c 3) then det4 (A (r 1) (c 0)) (A (r 1) (c 1)) (A (r 1) (c 2)) (A (r 1) (c 4))
    (A (r 2) (c 0)) (A (r 2) (c 1)) (A (r 2) (c 2)) (A (r 2) (c 4))
    (A (r 3) (c 0)) (A (r 3) (c 1)) (A (r 3) (c 2)) (A (r 3) (c 4))
    (A (r 4) (c 0)) (A (r 4) (c 1)) (A (r 4) (c 2)) (A (r 4) (c 4)) else 0) = t3
  generalize (if A (r 0) (c 4) then det4 (A (r 1) (c 0)) (A (r 1) (c 1)) (A (r 1) (c 2)) (A (r 1) (c 3))
    (A (r 2) (c 0)) (A (r 2) (c 1)) (A (r 2) (c 2)) (A (r 2) (c 3))
    (A (r 3) (c 0)) (A (r 3) (c 1)) (A (r 3) (c 2)) (A (r 3) (c 3))
    (A (r 4) (c 0)) (A (r 4) (c 1)) (A (r 4) (c 2)) (A (r 4) (c 3)) else 0) = t4
  norm_num
  ring

private def det5Sub (A : BinaryMatrix 6) (i j : Fin 6) : ℤ :=
  det5 (A (j.succAbove 0) (i.succAbove 0)) (A (j.succAbove 0) (i.succAbove 1))
       (A (j.succAbove 0) (i.succAbove 2)) (A (j.succAbove 0) (i.succAbove 3))
       (A (j.succAbove 0) (i.succAbove 4))
       (A (j.succAbove 1) (i.succAbove 0)) (A (j.succAbove 1) (i.succAbove 1))
       (A (j.succAbove 1) (i.succAbove 2)) (A (j.succAbove 1) (i.succAbove 3))
       (A (j.succAbove 1) (i.succAbove 4))
       (A (j.succAbove 2) (i.succAbove 0)) (A (j.succAbove 2) (i.succAbove 1))
       (A (j.succAbove 2) (i.succAbove 2)) (A (j.succAbove 2) (i.succAbove 3))
       (A (j.succAbove 2) (i.succAbove 4))
       (A (j.succAbove 3) (i.succAbove 0)) (A (j.succAbove 3) (i.succAbove 1))
       (A (j.succAbove 3) (i.succAbove 2)) (A (j.succAbove 3) (i.succAbove 3))
       (A (j.succAbove 3) (i.succAbove 4))
       (A (j.succAbove 4) (i.succAbove 0)) (A (j.succAbove 4) (i.succAbove 1))
       (A (j.succAbove 4) (i.succAbove 2)) (A (j.succAbove 4) (i.succAbove 3))
       (A (j.succAbove 4) (i.succAbove 4))

private theorem adjugate_sq_eq (A : BinaryMatrix 6) (i j : Fin 6) :
    ((A.map Bool.toInt).adjugate i j) ^ 2 = (det5Sub A i j) ^ 2 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, det5_eq, det5Sub]
  have hsign : ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  rw [mul_pow, hsign, one_mul]

private theorem adjugate_symm {A : BinaryMatrix 6} (hsym : ∀ i j, A i j = A j i)
    (i j : Fin 6) : (A.map Bool.toInt).adjugate i j = (A.map Bool.toInt).adjugate j i := by
  have htr : Matrix.transpose (A.map Bool.toInt) = A.map Bool.toInt := by
    ext a b; simp [hsym b a]
  have h := congr_fun (congr_fun (Matrix.adjugate_transpose (A.map Bool.toInt)) j) i
  rw [htr] at h
  exact h

private theorem sym_sum_6 (f : Fin 6 → Fin 6 → ℤ) (hs : ∀ i j, f i j = f j i) :
    ∑ i : Fin 6, ∑ j : Fin 6, f i j =
      f 0 0 + f 1 1 + f 2 2 + f 3 3 + f 4 4 + f 5 5 +
      2 * (f 1 0 + f 2 0 + f 3 0 + f 4 0 + f 5 0 +
           f 2 1 + f 3 1 + f 4 1 + f 5 1 +
           f 3 2 + f 4 2 + f 5 2 +
           f 4 3 + f 5 3 +
           f 5 4) := by
  rw [Fin.sum_univ_six]
  simp only [Fin.sum_univ_six]
  rw [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5,
      hs 1 2, hs 1 3, hs 1 4, hs 1 5,
      hs 2 3, hs 2 4, hs 2 5,
      hs 3 4, hs 3 5,
      hs 4 5]
  ring

private def det6Raw (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) : ℤ :=
  (if d0 then det5 d1 x5 x6 x7 x8 x5 d2 x9 x10 x11 x6 x9 d3 x12 x13 x7 x10 x12 d4 x14 x8 x11 x13 x14 d5 else 0) -
  (if x0 then det5 x0 x5 x6 x7 x8 x1 d2 x9 x10 x11 x2 x9 d3 x12 x13 x3 x10 x12 d4 x14 x4 x11 x13 x14 d5 else 0) +
  (if x1 then det5 x0 d1 x6 x7 x8 x1 x5 x9 x10 x11 x2 x6 d3 x12 x13 x3 x7 x12 d4 x14 x4 x8 x13 x14 d5 else 0) -
  (if x2 then det5 x0 d1 x5 x7 x8 x1 x5 d2 x10 x11 x2 x6 x9 x12 x13 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5 else 0) +
  (if x3 then det5 x0 d1 x5 x6 x8 x1 x5 d2 x9 x11 x2 x6 x9 d3 x13 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5 else 0) -
  (if x4 then det5 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14 else 0)

private def adjSqRaw (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) : ℤ :=
  let c00 := det5 d1 x5 x6 x7 x8 x5 d2 x9 x10 x11 x6 x9 d3 x12 x13 x7 x10 x12 d4 x14 x8 x11 x13 x14 d5
  let c01 := det5 x0 x5 x6 x7 x8 x1 d2 x9 x10 x11 x2 x9 d3 x12 x13 x3 x10 x12 d4 x14 x4 x11 x13 x14 d5
  let c02 := det5 x0 d1 x6 x7 x8 x1 x5 x9 x10 x11 x2 x6 d3 x12 x13 x3 x7 x12 d4 x14 x4 x8 x13 x14 d5
  let c03 := det5 x0 d1 x5 x7 x8 x1 x5 d2 x10 x11 x2 x6 x9 x12 x13 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5
  let c04 := det5 x0 d1 x5 x6 x8 x1 x5 d2 x9 x11 x2 x6 x9 d3 x13 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5
  let c05 := det5 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14
  let c11 := det5 d0 x1 x2 x3 x4 x1 d2 x9 x10 x11 x2 x9 d3 x12 x13 x3 x10 x12 d4 x14 x4 x11 x13 x14 d5
  let c12 := det5 d0 x0 x2 x3 x4 x1 x5 x9 x10 x11 x2 x6 d3 x12 x13 x3 x7 x12 d4 x14 x4 x8 x13 x14 d5
  let c13 := det5 d0 x0 x1 x3 x4 x1 x5 d2 x10 x11 x2 x6 x9 x12 x13 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5
  let c14 := det5 d0 x0 x1 x2 x4 x1 x5 d2 x9 x11 x2 x6 x9 d3 x13 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5
  let c15 := det5 d0 x0 x1 x2 x3 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14
  let c22 := det5 d0 x0 x2 x3 x4 x0 d1 x6 x7 x8 x2 x6 d3 x12 x13 x3 x7 x12 d4 x14 x4 x8 x13 x14 d5
  let c23 := det5 d0 x0 x1 x3 x4 x0 d1 x5 x7 x8 x2 x6 x9 x12 x13 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5
  let c24 := det5 d0 x0 x1 x2 x4 x0 d1 x5 x6 x8 x2 x6 x9 d3 x13 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5
  let c25 := det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14
  let c33 := det5 d0 x0 x1 x3 x4 x0 d1 x5 x7 x8 x1 x5 d2 x10 x11 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5
  let c34 := det5 d0 x0 x1 x2 x4 x0 d1 x5 x6 x8 x1 x5 d2 x9 x11 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5
  let c35 := det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14
  let c44 := det5 d0 x0 x1 x2 x4 x0 d1 x5 x6 x8 x1 x5 d2 x9 x11 x2 x6 x9 d3 x13 x4 x8 x11 x13 d5
  let c45 := det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x4 x8 x11 x13 x14
  let c55 := det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4
  c00^2 + c11^2 + c22^2 + c33^2 + c44^2 + c55^2 +
  2 * (c01^2 + c02^2 + c03^2 + c04^2 + c05^2 +
       c12^2 + c13^2 + c14^2 + c15^2 +
       c23^2 + c24^2 + c25^2 +
       c34^2 + c35^2 +
       c45^2)

private def mkMat (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) : BinaryMatrix 6 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => d0 | 0, 1 => x0 | 0, 2 => x1 | 0, 3 => x2 | 0, 4 => x3 | 0, 5 => x4
    | 1, 0 => x0 | 1, 1 => d1 | 1, 2 => x5 | 1, 3 => x6 | 1, 4 => x7 | 1, 5 => x8
    | 2, 0 => x1 | 2, 1 => x5 | 2, 2 => d2 | 2, 3 => x9 | 2, 4 => x10 | 2, 5 => x11
    | 3, 0 => x2 | 3, 1 => x6 | 3, 2 => x9 | 3, 3 => d3 | 3, 4 => x12 | 3, 5 => x13
    | 4, 0 => x3 | 4, 1 => x7 | 4, 2 => x10 | 4, 3 => x12 | 4, 4 => d4 | 4, 5 => x14
    | _, 0 => x4 | _, 1 => x8 | _, 2 => x11 | _, 3 => x13 | _, 4 => x14 | _, _ => d5

private theorem mkMat_symm (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) :
    ∀ i j, mkMat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 i j =
           mkMat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 j i := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mkMat_of_symm {A : BinaryMatrix 6} (hsym : ∀ i j, A i j = A j i) :
    mkMat (A 0 0) (A 1 1) (A 2 2) (A 3 3) (A 4 4) (A 5 5)
      (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 0 5)
      (A 1 2) (A 1 3) (A 1 4) (A 1 5)
      (A 2 3) (A 2 4) (A 2 5)
      (A 3 4) (A 3 5)
      (A 4 5) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mkMat, hsym 1 0, hsym 2 0, hsym 3 0, hsym 4 0, hsym 5 0,
    hsym 2 1, hsym 3 1, hsym 4 1, hsym 5 1, hsym 3 2, hsym 4 2, hsym 5 2,
    hsym 4 3, hsym 5 3, hsym 5 4]

private theorem succAbove_vals :
    ((0 : Fin 6).succAbove 0 = 1 ∧ (0 : Fin 6).succAbove 1 = 2 ∧ (0 : Fin 6).succAbove 2 = 3 ∧
     (0 : Fin 6).succAbove 3 = 4 ∧ (0 : Fin 6).succAbove 4 = 5) ∧
    ((1 : Fin 6).succAbove 0 = 0 ∧ (1 : Fin 6).succAbove 1 = 2 ∧ (1 : Fin 6).succAbove 2 = 3 ∧
     (1 : Fin 6).succAbove 3 = 4 ∧ (1 : Fin 6).succAbove 4 = 5) ∧
    ((2 : Fin 6).succAbove 0 = 0 ∧ (2 : Fin 6).succAbove 1 = 1 ∧ (2 : Fin 6).succAbove 2 = 3 ∧
     (2 : Fin 6).succAbove 3 = 4 ∧ (2 : Fin 6).succAbove 4 = 5) ∧
    ((3 : Fin 6).succAbove 0 = 0 ∧ (3 : Fin 6).succAbove 1 = 1 ∧ (3 : Fin 6).succAbove 2 = 2 ∧
     (3 : Fin 6).succAbove 3 = 4 ∧ (3 : Fin 6).succAbove 4 = 5) ∧
    ((4 : Fin 6).succAbove 0 = 0 ∧ (4 : Fin 6).succAbove 1 = 1 ∧ (4 : Fin 6).succAbove 2 = 2 ∧
     (4 : Fin 6).succAbove 3 = 3 ∧ (4 : Fin 6).succAbove 4 = 5) ∧
    ((5 : Fin 6).succAbove 0 = 0 ∧ (5 : Fin 6).succAbove 1 = 1 ∧ (5 : Fin 6).succAbove 2 = 2 ∧
     (5 : Fin 6).succAbove 3 = 3 ∧ (5 : Fin 6).succAbove 4 = 4) := by
  decide

private theorem det_mkMat (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) :
    ((mkMat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14).map Bool.toInt).det =
      det6Raw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  simp only [← Fin.succAbove_zero, det5_eq, Matrix.map_apply,
    succAbove_vals.1, succAbove_vals.2.1, succAbove_vals.2.2.1, succAbove_vals.2.2.2.1,
    succAbove_vals.2.2.2.2.1, succAbove_vals.2.2.2.2.2]
  simp only [mkMat, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, mul_assoc, bool_mul_eq]
  unfold det6Raw
  generalize (if d0 then det5 d1 x5 x6 x7 x8 x5 d2 x9 x10 x11 x6 x9 d3 x12 x13 x7 x10 x12 d4 x14 x8 x11 x13 x14 d5 else 0) = t0
  generalize (if x0 then det5 x0 x5 x6 x7 x8 x1 d2 x9 x10 x11 x2 x9 d3 x12 x13 x3 x10 x12 d4 x14 x4 x11 x13 x14 d5 else 0) = t1
  generalize (if x1 then det5 x0 d1 x6 x7 x8 x1 x5 x9 x10 x11 x2 x6 d3 x12 x13 x3 x7 x12 d4 x14 x4 x8 x13 x14 d5 else 0) = t2
  generalize (if x2 then det5 x0 d1 x5 x7 x8 x1 x5 d2 x10 x11 x2 x6 x9 x12 x13 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5 else 0) = t3
  generalize (if x3 then det5 x0 d1 x5 x6 x8 x1 x5 d2 x9 x11 x2 x6 x9 d3 x13 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5 else 0) = t4
  generalize (if x4 then det5 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14 else 0) = t5
  norm_num
  ring

private theorem adjSq_mkMat (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) :
    ∑ i, ∑ j, (((mkMat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14).map Bool.toInt).adjugate i j) ^ 2 =
      adjSqRaw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 := by
  set A := mkMat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  have hsym := mkMat_symm d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  have hf : ∀ i j : Fin 6, ((A.map Bool.toInt).adjugate i j) ^ 2 =
      ((A.map Bool.toInt).adjugate j i) ^ 2 := fun i j => by rw [adjugate_symm hsym i j]
  rw [sym_sum_6 (fun i j => ((A.map Bool.toInt).adjugate i j) ^ 2) hf]
  simp only [adjugate_sq_eq, det5Sub,
    succAbove_vals.1, succAbove_vals.2.1, succAbove_vals.2.2.1, succAbove_vals.2.2.2.1,
    succAbove_vals.2.2.2.2.1, succAbove_vals.2.2.2.2.2]
  simp only [A, mkMat, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  rfl

/- Section 3: Fast modular kernel check over the 7 diagonal-weight slices. -/

private def Astar : BinaryMatrix 6 :=
  mkMat false false false true true true
    true false true true false
    true false false true
    true false true
    false false
    true

private def evalNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

private def evalInt {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | Int.ofNat n => k (Int.ofNat n)
  | Int.negSucc n => k (Int.negSucc n)

private def sqInt (x : ℤ) : ℕ :=
  match x with
  | Int.ofNat n => n * n
  | Int.negSucc n => (n + 1) * (n + 1)

private theorem evalNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : evalNat n k = k n := by
  cases n <;> rfl

private theorem evalInt_eq {α : Type} (x : ℤ) (k : ℤ → α) : evalInt x k = k x := by
  cases x <;> rfl

private theorem sqInt_cast (x : ℤ) : (sqInt x : ℤ) = x ^ 2 := by
  cases x with
  | ofNat n => simp [sqInt, sq]
  | negSucc n =>
    simp only [sqInt, Int.negSucc_eq, sq]
    push_cast
    ring

private def isVkeySorted (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) : Bool :=
  evalNat (d0.toNat + x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat) fun deg0 =>
  evalNat (x0.toNat + d1.toNat + x5.toNat + x6.toNat + x7.toNat + x8.toNat) fun deg1 =>
  evalNat (x1.toNat + x5.toNat + d2.toNat + x9.toNat + x10.toNat + x11.toNat) fun deg2 =>
  evalNat (x2.toNat + x6.toNat + x9.toNat + d3.toNat + x12.toNat + x13.toNat) fun deg3 =>
  evalNat (x3.toNat + x7.toNat + x10.toNat + x12.toNat + d4.toNat + x14.toNat) fun deg4 =>
  evalNat (x4.toNat + x8.toNat + x11.toNat + x13.toNat + x14.toNat + d5.toNat) fun deg5 =>
  if !(d0.toNat * 10 + deg0 ≤ d1.toNat * 10 + deg1 &&
       d1.toNat * 10 + deg1 ≤ d2.toNat * 10 + deg2 &&
       d2.toNat * 10 + deg2 ≤ d3.toNat * 10 + deg3 &&
       d3.toNat * 10 + deg3 ≤ d4.toNat * 10 + deg4 &&
       d4.toNat * 10 + deg4 ≤ d5.toNat * 10 + deg5) then false
  else
    evalNat (2 * deg0 + d0.toNat) fun w0 =>
    evalNat (2 * deg1 + d1.toNat) fun w1 =>
    evalNat (2 * deg2 + d2.toNat) fun w2 =>
    evalNat (2 * deg3 + d3.toNat) fun w3 =>
    evalNat (2 * deg4 + d4.toNat) fun w4 =>
    evalNat (2 * deg5 + d5.toNat) fun w5 =>
    evalNat (d0.toNat * 10000 + deg0 * 100 +
      ((if d0 then w0 else 0) + (if x0 then w1 else 0) + (if x1 then w2 else 0) +
       (if x2 then w3 else 0) + (if x3 then w4 else 0) + (if x4 then w5 else 0))) fun k0 =>
    evalNat (d1.toNat * 10000 + deg1 * 100 +
      ((if x0 then w0 else 0) + (if d1 then w1 else 0) + (if x5 then w2 else 0) +
       (if x6 then w3 else 0) + (if x7 then w4 else 0) + (if x8 then w5 else 0))) fun k1 =>
    if !(k0 ≤ k1) then false else
    evalNat (d2.toNat * 10000 + deg2 * 100 +
      ((if x1 then w0 else 0) + (if x5 then w1 else 0) + (if d2 then w2 else 0) +
       (if x9 then w3 else 0) + (if x10 then w4 else 0) + (if x11 then w5 else 0))) fun k2 =>
    if !(k1 ≤ k2) then false else
    evalNat (d3.toNat * 10000 + deg3 * 100 +
      ((if x2 then w0 else 0) + (if x6 then w1 else 0) + (if x9 then w2 else 0) +
       (if d3 then w3 else 0) + (if x12 then w4 else 0) + (if x13 then w5 else 0))) fun k3 =>
    if !(k2 ≤ k3) then false else
    evalNat (d4.toNat * 10000 + deg4 * 100 +
      ((if x3 then w0 else 0) + (if x7 then w1 else 0) + (if x10 then w2 else 0) +
       (if x12 then w3 else 0) + (if d4 then w4 else 0) + (if x14 then w5 else 0))) fun k4 =>
    if !(k3 ≤ k4) then false else
    evalNat (d5.toNat * 10000 + deg5 * 100 +
      ((if x4 then w0 else 0) + (if x8 then w1 else 0) + (if x11 then w2 else 0) +
       (if x13 then w3 else 0) + (if x14 then w4 else 0) + (if d5 then w5 else 0))) fun k5 =>
    decide (k4 ≤ k5)

private def isAStarBits (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) : Bool :=
  !d0 && !d1 && !d2 && d3 && d4 && d5 &&
  x0 && !x1 && x2 && x3 && !x4 &&
  x5 && !x6 && !x7 && x8 &&
  x9 && !x10 && x11 &&
  !x12 && !x13 && x14

private def checkMat (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) : Bool :=
  if !(isVkeySorted d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) then true
  else
    evalInt (det5 d1 x5 x6 x7 x8 x5 d2 x9 x10 x11 x6 x9 d3 x12 x13 x7 x10 x12 d4 x14 x8 x11 x13 x14 d5) fun c00 =>
    evalInt (det5 x0 x5 x6 x7 x8 x1 d2 x9 x10 x11 x2 x9 d3 x12 x13 x3 x10 x12 d4 x14 x4 x11 x13 x14 d5) fun c01 =>
    evalInt (det5 x0 d1 x6 x7 x8 x1 x5 x9 x10 x11 x2 x6 d3 x12 x13 x3 x7 x12 d4 x14 x4 x8 x13 x14 d5) fun c02 =>
    evalInt (det5 x0 d1 x5 x7 x8 x1 x5 d2 x10 x11 x2 x6 x9 x12 x13 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5) fun c03 =>
    evalInt (det5 x0 d1 x5 x6 x8 x1 x5 d2 x9 x11 x2 x6 x9 d3 x13 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5) fun c04 =>
    evalInt (det5 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14) fun c05 =>
    evalInt ((if d0 then c00 else 0) - (if x0 then c01 else 0) + (if x1 then c02 else 0) -
             (if x2 then c03 else 0) + (if x3 then c04 else 0) - (if x4 then c05 else 0)) fun D =>
    if D == 0 then true
    else
      evalNat (138 * sqInt D) fun rhs =>
      evalNat (sqInt c00 +
        sqInt (det5 d0 x1 x2 x3 x4 x1 d2 x9 x10 x11 x2 x9 d3 x12 x13 x3 x10 x12 d4 x14 x4 x11 x13 x14 d5) +
        sqInt (det5 d0 x0 x2 x3 x4 x0 d1 x6 x7 x8 x2 x6 d3 x12 x13 x3 x7 x12 d4 x14 x4 x8 x13 x14 d5) +
        sqInt (det5 d0 x0 x1 x3 x4 x0 d1 x5 x7 x8 x1 x5 d2 x10 x11 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5) +
        sqInt (det5 d0 x0 x1 x2 x4 x0 d1 x5 x6 x8 x1 x5 d2 x9 x11 x2 x6 x9 d3 x13 x4 x8 x11 x13 d5) +
        sqInt (det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4) +
        2 * (sqInt c01 + sqInt c02 + sqInt c03 + sqInt c04 + sqInt c05 +
             sqInt (det5 d0 x0 x2 x3 x4 x1 x5 x9 x10 x11 x2 x6 d3 x12 x13 x3 x7 x12 d4 x14 x4 x8 x13 x14 d5) +
             sqInt (det5 d0 x0 x1 x3 x4 x1 x5 d2 x10 x11 x2 x6 x9 x12 x13 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5) +
             sqInt (det5 d0 x0 x1 x2 x4 x1 x5 d2 x9 x11 x2 x6 x9 d3 x13 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5) +
             sqInt (det5 d0 x0 x1 x2 x3 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14) +
             sqInt (det5 d0 x0 x1 x3 x4 x0 d1 x5 x7 x8 x2 x6 x9 x12 x13 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5) +
             sqInt (det5 d0 x0 x1 x2 x4 x0 d1 x5 x6 x8 x2 x6 x9 d3 x13 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5) +
             sqInt (det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14) +
             sqInt (det5 d0 x0 x1 x2 x4 x0 d1 x5 x6 x8 x1 x5 d2 x9 x11 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5) +
             sqInt (det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14) +
             sqInt (det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x4 x8 x11 x13 x14))) fun S =>
      if S < rhs then true
      else (S == rhs) && isAStarBits d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14

private theorem checkMat_w0 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool,
    checkMat false false false false false false
      x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel

private theorem checkMat_w1 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool,
    checkMat false false false false false true
      x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel

private theorem checkMat_w2 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool,
    checkMat false false false false true true
      x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel

private theorem checkMat_w3 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool,
    checkMat false false false true true true
      x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel

private theorem checkMat_w4 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool,
    checkMat false false true true true true
      x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel

private theorem checkMat_w5 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool,
    checkMat false true true true true true
      x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel

private theorem checkMat_w6 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool,
    checkMat true true true true true true
      x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  decide +kernel

private theorem bool_toNat_mul (b : Bool) (w : ℕ) :
    b.toNat * w = if b then w else 0 := by
  cases b <;> simp

private theorem isVkeySorted_of_monotone (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool)
    (hm : Monotone (vkey (mkMat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14))) :
    isVkeySorted d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  set A := mkMat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  have hdeg0 : deg A 0 = d0.toNat + x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat := by
    simp [deg, Fin.sum_univ_six, A, mkMat]
  have hdeg1 : deg A 1 = x0.toNat + d1.toNat + x5.toNat + x6.toNat + x7.toNat + x8.toNat := by
    simp [deg, Fin.sum_univ_six, A, mkMat]
  have hdeg2 : deg A 2 = x1.toNat + x5.toNat + d2.toNat + x9.toNat + x10.toNat + x11.toNat := by
    simp [deg, Fin.sum_univ_six, A, mkMat]
  have hdeg3 : deg A 3 = x2.toNat + x6.toNat + x9.toNat + d3.toNat + x12.toNat + x13.toNat := by
    simp [deg, Fin.sum_univ_six, A, mkMat]
  have hdeg4 : deg A 4 = x3.toNat + x7.toNat + x10.toNat + x12.toNat + d4.toNat + x14.toNat := by
    simp [deg, Fin.sum_univ_six, A, mkMat]
  have hdeg5 : deg A 5 = x4.toNat + x8.toNat + x11.toNat + x13.toNat + x14.toNat + d5.toNat := by
    simp [deg, Fin.sum_univ_six, A, mkMat]
  have hd_le : ∀ i j : Fin 6, i ≤ j →
      (A i i).toNat * 10 + deg A i ≤ (A j j).toNat * 10 + deg A j := by
    intro i j hij
    have hv := hm hij
    unfold vkey at hv
    have he1 := deg2_le_78 A i
    have he2 := deg2_le_78 A j
    have hd1 := deg_le_six A i
    have hd2 := deg_le_six A j
    cases hAi : A i i <;> cases hAj : A j j <;> simp_all <;> omega
  have hvk : ∀ i : Fin 6, vkey A i =
      (A i i).toNat * 10000 + deg A i * 100 +
      ((if A i 0 then 2 * deg A 0 + (A 0 0).toNat else 0) +
       (if A i 1 then 2 * deg A 1 + (A 1 1).toNat else 0) +
       (if A i 2 then 2 * deg A 2 + (A 2 2).toNat else 0) +
       (if A i 3 then 2 * deg A 3 + (A 3 3).toNat else 0) +
       (if A i 4 then 2 * deg A 4 + (A 4 4).toNat else 0) +
       (if A i 5 then 2 * deg A 5 + (A 5 5).toNat else 0)) := by
    intro i
    simp only [vkey, deg2, Fin.sum_univ_six, bool_toNat_mul]
  have ha01 : d0.toNat * 10 + deg A 0 ≤ d1.toNat * 10 + deg A 1 := hd_le 0 1 (by decide)
  have ha12 : d1.toNat * 10 + deg A 1 ≤ d2.toNat * 10 + deg A 2 := hd_le 1 2 (by decide)
  have ha23 : d2.toNat * 10 + deg A 2 ≤ d3.toNat * 10 + deg A 3 := hd_le 2 3 (by decide)
  have ha34 : d3.toNat * 10 + deg A 3 ≤ d4.toNat * 10 + deg A 4 := hd_le 3 4 (by decide)
  have ha45 : d4.toNat * 10 + deg A 4 ≤ d5.toNat * 10 + deg A 5 := hd_le 4 5 (by decide)
  have hk01 : vkey A 0 ≤ vkey A 1 := hm (by decide)
  have hk12 : vkey A 1 ≤ vkey A 2 := hm (by decide)
  have hk23 : vkey A 2 ≤ vkey A 3 := hm (by decide)
  have hk34 : vkey A 3 ≤ vkey A 4 := hm (by decide)
  have hk45 : vkey A 4 ≤ vkey A 5 := hm (by decide)
  unfold isVkeySorted
  simp only [evalNat_eq, ← hdeg0, ← hdeg1, ← hdeg2, ← hdeg3, ← hdeg4, ← hdeg5]
  have ha_ok : (d0.toNat * 10 + deg A 0 ≤ d1.toNat * 10 + deg A 1 &&
      d1.toNat * 10 + deg A 1 ≤ d2.toNat * 10 + deg A 2 &&
      d2.toNat * 10 + deg A 2 ≤ d3.toNat * 10 + deg A 3 &&
      d3.toNat * 10 + deg A 3 ≤ d4.toNat * 10 + deg A 4 &&
      d4.toNat * 10 + deg A 4 ≤ d5.toNat * 10 + deg A 5) = true := by
    simp [ha01, ha12, ha23, ha34, ha45]
  rw [ha_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hvk0 : d0.toNat * 10000 + deg A 0 * 100 +
      ((if d0 then 2 * deg A 0 + d0.toNat else 0) + (if x0 then 2 * deg A 1 + d1.toNat else 0) +
       (if x1 then 2 * deg A 2 + d2.toNat else 0) + (if x2 then 2 * deg A 3 + d3.toNat else 0) +
       (if x3 then 2 * deg A 4 + d4.toNat else 0) + (if x4 then 2 * deg A 5 + d5.toNat else 0)) = vkey A 0 := by
    rw [hvk 0]; rfl
  have hvk1 : d1.toNat * 10000 + deg A 1 * 100 +
      ((if x0 then 2 * deg A 0 + d0.toNat else 0) + (if d1 then 2 * deg A 1 + d1.toNat else 0) +
       (if x5 then 2 * deg A 2 + d2.toNat else 0) + (if x6 then 2 * deg A 3 + d3.toNat else 0) +
       (if x7 then 2 * deg A 4 + d4.toNat else 0) + (if x8 then 2 * deg A 5 + d5.toNat else 0)) = vkey A 1 := by
    rw [hvk 1]; rfl
  have hvk2 : d2.toNat * 10000 + deg A 2 * 100 +
      ((if x1 then 2 * deg A 0 + d0.toNat else 0) + (if x5 then 2 * deg A 1 + d1.toNat else 0) +
       (if d2 then 2 * deg A 2 + d2.toNat else 0) + (if x9 then 2 * deg A 3 + d3.toNat else 0) +
       (if x10 then 2 * deg A 4 + d4.toNat else 0) + (if x11 then 2 * deg A 5 + d5.toNat else 0)) = vkey A 2 := by
    rw [hvk 2]; rfl
  have hvk3 : d3.toNat * 10000 + deg A 3 * 100 +
      ((if x2 then 2 * deg A 0 + d0.toNat else 0) + (if x6 then 2 * deg A 1 + d1.toNat else 0) +
       (if x9 then 2 * deg A 2 + d2.toNat else 0) + (if d3 then 2 * deg A 3 + d3.toNat else 0) +
       (if x12 then 2 * deg A 4 + d4.toNat else 0) + (if x13 then 2 * deg A 5 + d5.toNat else 0)) = vkey A 3 := by
    rw [hvk 3]; rfl
  have hvk4 : d4.toNat * 10000 + deg A 4 * 100 +
      ((if x3 then 2 * deg A 0 + d0.toNat else 0) + (if x7 then 2 * deg A 1 + d1.toNat else 0) +
       (if x10 then 2 * deg A 2 + d2.toNat else 0) + (if x12 then 2 * deg A 3 + d3.toNat else 0) +
       (if d4 then 2 * deg A 4 + d4.toNat else 0) + (if x14 then 2 * deg A 5 + d5.toNat else 0)) = vkey A 4 := by
    rw [hvk 4]; rfl
  have hvk5 : d5.toNat * 10000 + deg A 5 * 100 +
      ((if x4 then 2 * deg A 0 + d0.toNat else 0) + (if x8 then 2 * deg A 1 + d1.toNat else 0) +
       (if x11 then 2 * deg A 2 + d2.toNat else 0) + (if x13 then 2 * deg A 3 + d3.toNat else 0) +
       (if x14 then 2 * deg A 4 + d4.toNat else 0) + (if d5 then 2 * deg A 5 + d5.toNat else 0)) = vkey A 5 := by
    rw [hvk 5]; rfl
  simp only [hvk0, hvk1, hvk2, hvk3, hvk4, hvk5, hk01, hk12, hk23, hk34, hk45, decide_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private def adjSqNat (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) : ℕ :=
  sqInt (det5 d1 x5 x6 x7 x8 x5 d2 x9 x10 x11 x6 x9 d3 x12 x13 x7 x10 x12 d4 x14 x8 x11 x13 x14 d5) +
  sqInt (det5 d0 x1 x2 x3 x4 x1 d2 x9 x10 x11 x2 x9 d3 x12 x13 x3 x10 x12 d4 x14 x4 x11 x13 x14 d5) +
  sqInt (det5 d0 x0 x2 x3 x4 x0 d1 x6 x7 x8 x2 x6 d3 x12 x13 x3 x7 x12 d4 x14 x4 x8 x13 x14 d5) +
  sqInt (det5 d0 x0 x1 x3 x4 x0 d1 x5 x7 x8 x1 x5 d2 x10 x11 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5) +
  sqInt (det5 d0 x0 x1 x2 x4 x0 d1 x5 x6 x8 x1 x5 d2 x9 x11 x2 x6 x9 d3 x13 x4 x8 x11 x13 d5) +
  sqInt (det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4) +
  2 * (sqInt (det5 x0 x5 x6 x7 x8 x1 d2 x9 x10 x11 x2 x9 d3 x12 x13 x3 x10 x12 d4 x14 x4 x11 x13 x14 d5) +
       sqInt (det5 x0 d1 x6 x7 x8 x1 x5 x9 x10 x11 x2 x6 d3 x12 x13 x3 x7 x12 d4 x14 x4 x8 x13 x14 d5) +
       sqInt (det5 x0 d1 x5 x7 x8 x1 x5 d2 x10 x11 x2 x6 x9 x12 x13 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5) +
       sqInt (det5 x0 d1 x5 x6 x8 x1 x5 d2 x9 x11 x2 x6 x9 d3 x13 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5) +
       sqInt (det5 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14) +
       sqInt (det5 d0 x0 x2 x3 x4 x1 x5 x9 x10 x11 x2 x6 d3 x12 x13 x3 x7 x12 d4 x14 x4 x8 x13 x14 d5) +
       sqInt (det5 d0 x0 x1 x3 x4 x1 x5 d2 x10 x11 x2 x6 x9 x12 x13 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5) +
       sqInt (det5 d0 x0 x1 x2 x4 x1 x5 d2 x9 x11 x2 x6 x9 d3 x13 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5) +
       sqInt (det5 d0 x0 x1 x2 x3 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14) +
       sqInt (det5 d0 x0 x1 x3 x4 x0 d1 x5 x7 x8 x2 x6 x9 x12 x13 x3 x7 x10 d4 x14 x4 x8 x11 x14 d5) +
       sqInt (det5 d0 x0 x1 x2 x4 x0 d1 x5 x6 x8 x2 x6 x9 d3 x13 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5) +
       sqInt (det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x2 x6 x9 d3 x12 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14) +
       sqInt (det5 d0 x0 x1 x2 x4 x0 d1 x5 x6 x8 x1 x5 d2 x9 x11 x3 x7 x10 x12 x14 x4 x8 x11 x13 d5) +
       sqInt (det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x3 x7 x10 x12 d4 x4 x8 x11 x13 x14) +
       sqInt (det5 d0 x0 x1 x2 x3 x0 d1 x5 x6 x7 x1 x5 d2 x9 x10 x2 x6 x9 d3 x12 x4 x8 x11 x13 x14))

private theorem adjSqNat_cast (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) :
    (adjSqNat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℤ) =
      adjSqRaw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 := by
  unfold adjSqNat adjSqRaw
  push_cast
  simp only [sqInt_cast]

private theorem checkMat_eq_clean (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) :
    checkMat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =
      (if !(isVkeySorted d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) then true
       else if det6Raw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 == 0 then true
       else if adjSqNat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 <
               138 * sqInt (det6Raw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) then true
       else (adjSqNat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 ==
             138 * sqInt (det6Raw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)) &&
            isAStarBits d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) := by
  unfold checkMat
  simp only [evalInt_eq, evalNat_eq]
  rfl

private theorem mkMat_eq_Astar_of_bits (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool)
    (h : isAStarBits d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true) :
    mkMat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = Astar := by
  unfold isAStarBits at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩,
    hx0⟩, hx1⟩, hx2⟩, hx3⟩, hx4⟩, hx5⟩, hx6⟩, hx7⟩, hx8⟩, hx9⟩, hx10⟩, hx11⟩, hx12⟩, hx13⟩, hx14⟩
  subst hd0 hd1 hd2 hd3 hd4 hd5 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hx13 hx14
  rfl

private theorem checkMat_sound (d0 d1 d2 d3 d4 d5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool)
    (hchk : checkMat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true)
    (hsort : isVkeySorted d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true)
    (hdet : det6Raw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 ≠ 0) :
    adjSqRaw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 ≤
      138 * det6Raw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 ^ 2 ∧
    (adjSqRaw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =
      138 * det6Raw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 ^ 2 →
      mkMat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = Astar) := by
  rw [checkMat_eq_clean, hsort] at hchk
  have hD0 : (det6Raw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 == 0) = false := by
    simp [hdet]
  rw [hD0] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  rw [← adjSqNat_cast, ← sqInt_cast]
  by_cases hlt : adjSqNat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 <
      138 * sqInt (det6Raw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)
  · refine ⟨by exact_mod_cast le_of_lt hlt, fun heq => ?_⟩
    have hnat : adjSqNat d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =
        138 * sqInt (det6Raw d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) := by
      exact_mod_cast heq
    exact absurd hnat (ne_of_lt hlt)
  · rw [if_neg hlt] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    exact ⟨by exact_mod_cast le_of_eq hchk.1,
      fun _ => mkMat_eq_Astar_of_bits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hchk.2⟩

private theorem sorted_bound_and_unique {A : BinaryMatrix 6}
    (hsym : ∀ i j, A i j = A j i) (hm : Monotone (vkey A))
    (hdet : (A.map Bool.toInt).det ≠ 0) :
    ∑ i, ∑ j, ((A.map Bool.toInt).adjugate i j) ^ 2 ≤ 138 * (A.map Bool.toInt).det ^ 2 ∧
    (∑ i, ∑ j, ((A.map Bool.toInt).adjugate i j) ^ 2 = 138 * (A.map Bool.toInt).det ^ 2 →
      A = Astar) := by
  have hdm := diag_monotone_of_vkey_monotone hm
  have hAeq := mkMat_of_symm hsym
  have hdet' : det6Raw (A 0 0) (A 1 1) (A 2 2) (A 3 3) (A 4 4) (A 5 5)
      (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 0 5)
      (A 1 2) (A 1 3) (A 1 4) (A 1 5)
      (A 2 3) (A 2 4) (A 2 5)
      (A 3 4) (A 3 5) (A 4 5) ≠ 0 := by
    rw [← det_mkMat, hAeq]; exact hdet
  have hsort : isVkeySorted (A 0 0) (A 1 1) (A 2 2) (A 3 3) (A 4 4) (A 5 5)
      (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 0 5)
      (A 1 2) (A 1 3) (A 1 4) (A 1 5)
      (A 2 3) (A 2 4) (A 2 5)
      (A 3 4) (A 3 5) (A 4 5) = true := by
    apply isVkeySorted_of_monotone
    rw [hAeq]; exact hm
  have hchk : checkMat (A 0 0) (A 1 1) (A 2 2) (A 3 3) (A 4 4) (A 5 5)
      (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 0 5)
      (A 1 2) (A 1 3) (A 1 4) (A 1 5)
      (A 2 3) (A 2 4) (A 2 5)
      (A 3 4) (A 3 5) (A 4 5) = true := by
    have h01 : (A 0 0).toNat ≤ (A 1 1).toNat := hdm (by decide)
    have h12 : (A 1 1).toNat ≤ (A 2 2).toNat := hdm (by decide)
    have h23 : (A 2 2).toNat ≤ (A 3 3).toNat := hdm (by decide)
    have h34 : (A 3 3).toNat ≤ (A 4 4).toNat := hdm (by decide)
    have h45 : (A 4 4).toNat ≤ (A 5 5).toNat := hdm (by decide)
    cases h0 : A 0 0 <;> cases h1 : A 1 1 <;> cases h2 : A 2 2 <;>
      cases h3 : A 3 3 <;> cases h4 : A 4 4 <;> cases h5 : A 5 5
    all_goals
      simp only [h0, h1, h2, h3, h4, h5, Bool.toNat_true, Bool.toNat_false] at h01 h12 h23 h34 h45
      try omega
    · exact checkMat_w0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact checkMat_w1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact checkMat_w2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact checkMat_w3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact checkMat_w4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact checkMat_w5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact checkMat_w6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hres := checkMat_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hchk hsort hdet'
  rw [← det_mkMat, ← adjSq_mkMat, hAeq] at hres
  exact hres

/- Section 4: Global bound, witness `A*`, trivial stabilizer, and cardinality `6!`. -/

private theorem Astar_symm : ∀ i j, Astar i j = Astar j i :=
  mkMat_symm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem Astar_det : (Astar.map Bool.toInt).det = 1 := by
  unfold Astar; rw [det_mkMat]; decide

private theorem Astar_adjSq :
    ∑ i, ∑ j, ((Astar.map Bool.toInt).adjugate i j) ^ 2 = 138 := by
  unfold Astar; rw [adjSq_mkMat]; decide

private theorem Astar_admissible : Admissible Astar := by
  rw [admissible_iff]
  exact ⟨Astar_symm, by rw [Astar_det]; decide⟩

private theorem Astar_vkey_strictMono : StrictMono (vkey Astar) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

private theorem all_bound (B : BinaryMatrix 6) (hB : Admissible B) :
    ∑ i, ∑ j, ((B.map Bool.toInt).adjugate i j) ^ 2 ≤ 138 * (B.map Bool.toInt).det ^ 2 := by
  obtain ⟨hsym, hdet⟩ := (admissible_iff B).1 hB
  obtain ⟨σ, hmon⟩ := exists_monotone_vkey B
  have hdet' : ((conj σ B).map Bool.toInt).det ≠ 0 := by rw [det_conj]; exact hdet
  have hle := (sorted_bound_and_unique (conj_symm σ hsym) hmon hdet').1
  rwa [det_conj, adjSq_conj σ B hdet] at hle

private theorem maximizer_iff_orbit (A : BinaryMatrix 6) :
    Maximizer A ↔ ∃ σ : Equiv.Perm (Fin 6), A = conj σ Astar := by
  have hw : ∃ W : BinaryMatrix 6, Admissible W ∧
      ∑ i, ∑ j, ((W.map Bool.toInt).adjugate i j) ^ 2 = 138 * (W.map Bool.toInt).det ^ 2 :=
    ⟨Astar, Astar_admissible, by rw [Astar_adjSq, Astar_det]; norm_num⟩
  rw [maximizer_iff 138 all_bound hw A]
  constructor
  · rintro ⟨hA, heq⟩
    obtain ⟨hsym, hdet⟩ := (admissible_iff A).1 hA
    obtain ⟨σ, hmon⟩ := exists_monotone_vkey A
    have hdet' : ((conj σ A).map Bool.toInt).det ≠ 0 := by rw [det_conj]; exact hdet
    have heq' : ∑ i, ∑ j, ((conj σ A).map Bool.toInt).adjugate i j ^ 2 =
        138 * ((conj σ A).map Bool.toInt).det ^ 2 := by
      rw [det_conj, adjSq_conj σ A hdet]; exact heq
    have hconj : conj σ A = Astar :=
      (sorted_bound_and_unique (conj_symm σ hsym) hmon hdet').2 heq'
    refine ⟨σ.symm, ?_⟩
    ext i j
    have := congr_fun (congr_fun hconj (σ.symm i)) (σ.symm j)
    simpa [conj] using this
  · rintro ⟨σ, rfl⟩
    refine ⟨(admissible_conj σ Astar).2 Astar_admissible, ?_⟩
    have hdet : (Astar.map Bool.toInt).det ≠ 0 := by rw [Astar_det]; decide
    rw [det_conj, adjSq_conj σ Astar hdet, Astar_adjSq, Astar_det]
    norm_num

private theorem conj_Astar_injective : Function.Injective (fun σ : Equiv.Perm (Fin 6) => conj σ Astar) := by
  intro σ τ h
  dsimp only at h
  ext i
  have hvk : vkey (conj σ Astar) i = vkey (conj τ Astar) i := by rw [h]
  rw [vkey_conj, vkey_conj] at hvk
  exact congrArg Fin.val (Astar_vkey_strictMono.injective hvk)

private theorem card_maximizers_6 :
    Nat.card {A : BinaryMatrix 6 // Maximizer A} = Nat.factorial 6 := by
  let f : Equiv.Perm (Fin 6) → {A : BinaryMatrix 6 // Maximizer A} :=
    fun σ => ⟨conj σ Astar, (maximizer_iff_orbit _).2 ⟨σ, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro σ τ h
      exact conj_Astar_injective (congrArg Subtype.val h)
    · rintro ⟨A, hA⟩
      obtain ⟨σ, rfl⟩ := (maximizer_iff_orbit A).1 hA
      exact ⟨σ, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

end OMA.P_oeis_a351984_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a351984_R1_H1_R1.H1 :=
  OMA.P_oeis_a351984_R1_H1_R1_H1.card_maximizers_6
