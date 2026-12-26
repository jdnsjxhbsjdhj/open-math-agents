import OMAReductions.R_mo_365710_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_365710

noncomputable section

namespace OMA.P_mo_365710_R1_H3_R1_H1

section Commutator

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

def comm (a b : R) : R := a * b - b * a

lemma comm_self (a : R) : comm a a = 0 := sub_self _

lemma comm_skew (a b : R) : comm a b = -comm b a := by
  simp only [comm, neg_sub]

lemma comm_eq_zero_iff (a b : R) : comm a b = 0 ↔ a * b = b * a :=
  sub_eq_zero

lemma comm_symm_zero {a b : R} (h : comm a b = 0) : comm b a = 0 := by
  rw [comm_skew, h, neg_zero]

lemma mul_eq_add_comm (a b : R) : a * b = b * a + comm a b := by
  simp only [comm]; abel

lemma comm_zero_left (a : R) : comm 0 a = 0 := by
  simp only [comm, zero_mul, mul_zero, sub_self]

lemma comm_zero_right (a : R) : comm a 0 = 0 := by
  simp only [comm, zero_mul, mul_zero, sub_self]

lemma comm_one_left (a : R) : comm 1 a = 0 := by
  simp only [comm, one_mul, mul_one, sub_self]

lemma comm_one_right (a : R) : comm a 1 = 0 := by
  simp only [comm, one_mul, mul_one, sub_self]

lemma comm_add_left (a b c : R) : comm (a + b) c = comm a c + comm b c := by
  simp only [comm]; noncomm_ring

lemma comm_add_right (a b c : R) : comm a (b + c) = comm a b + comm a c := by
  simp only [comm]; noncomm_ring

lemma comm_sub_left (a b c : R) : comm (a - b) c = comm a c - comm b c := by
  simp only [comm]; noncomm_ring

lemma comm_sub_right (a b c : R) : comm a (b - c) = comm a b - comm a c := by
  simp only [comm]; noncomm_ring

lemma comm_neg_left (a b : R) : comm (-a) b = -comm a b := by
  simp only [comm]; noncomm_ring

lemma comm_neg_right (a b : R) : comm a (-b) = -comm a b := by
  simp only [comm]; noncomm_ring

lemma comm_smul_left (k : K) (a b : R) : comm (k • a) b = k • comm a b := by
  simp only [comm, smul_mul_assoc, mul_smul_comm, smul_sub]

lemma comm_smul_right (k : K) (a b : R) : comm a (k • b) = k • comm a b := by
  simp only [comm, smul_mul_assoc, mul_smul_comm, smul_sub]

lemma comm_mul_left (a b c : R) : comm (a * b) c = a * comm b c + comm a c * b := by
  simp only [comm]; noncomm_ring

lemma comm_mul_right (a b c : R) : comm a (b * c) = b * comm a c + comm a b * c := by
  simp only [comm]; noncomm_ring

lemma comm_jacobi (a b c : R) : comm a (comm b c) = comm (comm a b) c + comm b (comm a c) := by
  simp only [comm]; noncomm_ring

lemma comm_inv_right {a b bi : R} (hl : bi * b = 1) (hr : b * bi = 1) :
    comm a bi = -(bi * comm a b * bi) := by
  have h1 : a * bi = bi * (b * a) * bi := by
    calc a * bi = (bi * b) * a * bi := by rw [hl, one_mul]
      _ = bi * (b * a) * bi := by simp only [mul_assoc]
  have h2 : bi * a = bi * (a * b) * bi := by
    calc bi * a = bi * a * (b * bi) := by rw [hr, mul_one]
      _ = bi * (a * b) * bi := by simp only [mul_assoc]
  simp only [comm]
  rw [h1, h2]
  noncomm_ring

lemma comm_inv_left {a ai b : R} (hl : ai * a = 1) (hr : a * ai = 1) :
    comm ai b = -(ai * comm a b * ai) := by
  rw [comm_skew ai b, comm_inv_right hl hr, comm_skew b a]
  noncomm_ring

lemma eq_of_smul_eq [CharZero K] {n : K} (hn : n ≠ 0) {a b : R}
    (h : n • a = n • b) : a = b := by
  have := congrArg (n⁻¹ • ·) h
  simpa [smul_smul, inv_mul_cancel₀ hn] using this

lemma eq_of_two_smul (K : Type*) [Field K] [CharZero K] {R : Type*} [Ring R] [Algebra K R]
    {a b : R} (h : (2 : K) • a = (2 : K) • b) : a = b :=
  eq_of_smul_eq (by norm_num : (2 : K) ≠ 0) h

lemma eq_of_four_smul (K : Type*) [Field K] [CharZero K] {R : Type*} [Ring R] [Algebra K R]
    {a b : R} (h : (4 : K) • a = (4 : K) • b) : a = b :=
  eq_of_smul_eq (by norm_num : (4 : K) ≠ 0) h

lemma eq_of_sixteen_smul (K : Type*) [Field K] [CharZero K] {R : Type*} [Ring R] [Algebra K R]
    {a b : R} (h : (16 : K) • a = (16 : K) • b) : a = b :=
  eq_of_smul_eq (by norm_num : (16 : K) ≠ 0) h

lemma mul_ctx {a b rhs : R} (h : a * b = rhs) (x : R) : a * (b * x) = rhs * x := by
  rw [← mul_assoc, h]

lemma eq_of_mul_right_unit {a b u ui : R} (hr : u * ui = 1) (h : a * u = b * u) : a = b := by
  calc a = a * (u * ui) := by rw [hr, mul_one]
    _ = (a * u) * ui := by rw [mul_assoc]
    _ = (b * u) * ui := by rw [h]
    _ = b * (u * ui) := by rw [mul_assoc]
    _ = b := by rw [hr, mul_one]

lemma eq_of_mul_left_unit {a b u ui : R} (hl : ui * u = 1) (h : u * a = u * b) : a = b := by
  calc a = (ui * u) * a := by rw [hl, one_mul]
    _ = ui * (u * a) := by rw [mul_assoc]
    _ = ui * (u * b) := by rw [h]
    _ = (ui * u) * b := by rw [mul_assoc]
    _ = b := by rw [hl, one_mul]

lemma mul_comm_of_comm_zero {a b : R} (h : comm a b = 0) : a * b = b * a :=
  (comm_eq_zero_iff a b).1 h

end Commutator

section Sp4Basis

variable (K : Type) [Field K]

abbrev Idx := Fin 2 ⊕ Fin 2
abbrev Sp4 := LieAlgebra.Symplectic.sp (Fin 2) K

private def i0 : Idx := Sum.inl 0
private def i1 : Idx := Sum.inl 1
private def i2 : Idx := Sum.inr 0
private def i3 : Idx := Sum.inr 1

private def eMat (r c : Idx) : Matrix Idx Idx K := Matrix.single r c 1

private lemma eMat_mul (a b c d : Idx) :
    eMat K a b * eMat K c d = if b = c then eMat K a d else 0 := by
  ext r s
  rcases b with b | b <;> rcases c with c | c <;> fin_cases b <;> fin_cases c <;>
    by_cases h1 : a = r <;> by_cases h2 : d = s <;>
    simp [eMat, Matrix.mul_apply, Matrix.single, h1, h2]

private lemma mem_sp4_iff (M : Matrix Idx Idx K) :
    M ∈ LieAlgebra.Symplectic.sp (Fin 2) K ↔
      Matrix.transpose M * Matrix.J (Fin 2) K = -(Matrix.J (Fin 2) K * M) := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  simp only [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]

private def mkSp4 (M : Matrix Idx Idx K)
    (h : Matrix.transpose M * Matrix.J (Fin 2) K = -(Matrix.J (Fin 2) K * M)) : Sp4 K :=
  ⟨M, (mem_sp4_iff K M).2 h⟩

private lemma J_eq_eMat :
    Matrix.J (Fin 2) K = -eMat K i0 i2 - eMat K i1 i3 + eMat K i2 i0 + eMat K i3 i1 := by
  ext r c
  rcases r with r | r <;> rcases c with c | c <;> fin_cases r <;> fin_cases c <;>
    simp [Matrix.J, eMat, i0, i1, i2, i3, Matrix.single]

private lemma eMat_transpose (r c : Idx) : Matrix.transpose (eMat K r c) = eMat K c r := by
  simp [eMat]

private def mZ : Sp4 K := mkSp4 K (eMat K i0 i2) <| by
  rw [J_eq_eMat, eMat_transpose]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, eMat_mul, i0, i1, i2, i3]
  simp [sub_eq_add_neg]

private def mx0 : Sp4 K := mkSp4 K (eMat K i0 i1 - eMat K i3 i2) <| by
  rw [J_eq_eMat, Matrix.transpose_sub, eMat_transpose, eMat_transpose]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, eMat_mul, i0, i1, i2, i3]
  simp [sub_eq_add_neg]

private def mx1 : Sp4 K := mkSp4 K (eMat K i0 i3 + eMat K i1 i2) <| by
  rw [J_eq_eMat, Matrix.transpose_add, eMat_transpose, eMat_transpose]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, eMat_mul, i0, i1, i2, i3]
  simp [sub_eq_add_neg]

private def mH1 : Sp4 K := mkSp4 K (eMat K i0 i0 - eMat K i2 i2) <| by
  rw [J_eq_eMat, Matrix.transpose_sub, eMat_transpose, eMat_transpose]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, eMat_mul, i0, i1, i2, i3]
  simp [sub_eq_add_neg]

private def mE2 : Sp4 K := mkSp4 K (eMat K i1 i3) <| by
  rw [J_eq_eMat, eMat_transpose]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, eMat_mul, i0, i1, i2, i3]
  simp [sub_eq_add_neg]

private def mF2 : Sp4 K := mkSp4 K (eMat K i3 i1) <| by
  rw [J_eq_eMat, eMat_transpose]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, eMat_mul, i0, i1, i2, i3]
  simp [sub_eq_add_neg]

private def mH2 : Sp4 K := mkSp4 K (eMat K i1 i1 - eMat K i3 i3) <| by
  rw [J_eq_eMat, Matrix.transpose_sub, eMat_transpose, eMat_transpose]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, eMat_mul, i0, i1, i2, i3]
  simp [sub_eq_add_neg]

private def my0 : Sp4 K := mkSp4 K (eMat K i1 i0 - eMat K i2 i3) <| by
  rw [J_eq_eMat, Matrix.transpose_sub, eMat_transpose, eMat_transpose]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, eMat_mul, i0, i1, i2, i3]
  simp [sub_eq_add_neg]

private def my1 : Sp4 K := mkSp4 K (eMat K i2 i1 + eMat K i3 i0) <| by
  rw [J_eq_eMat, Matrix.transpose_add, eMat_transpose, eMat_transpose]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, eMat_mul, i0, i1, i2, i3]
  simp [sub_eq_add_neg]

private def mW : Sp4 K := mkSp4 K (eMat K i2 i0) <| by
  rw [J_eq_eMat, eMat_transpose]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, eMat_mul, i0, i1, i2, i3]
  simp [sub_eq_add_neg]

private lemma sp4_decomp (M : Sp4 K) :
    M = M.1 i0 i2 • mZ K + M.1 i0 i1 • mx0 K + M.1 i0 i3 • mx1 K +
        M.1 i0 i0 • mH1 K + M.1 i1 i3 • mE2 K + M.1 i3 i1 • mF2 K +
        M.1 i1 i1 • mH2 K + M.1 i1 i0 • my0 K + M.1 i2 i1 • my1 K +
        M.1 i2 i0 • mW K := by
  have hM : Matrix.transpose M.1 * Matrix.J (Fin 2) K = -(Matrix.J (Fin 2) K * M.1) :=
    (mem_sp4_iff K M.1).1 M.2
  have hentry : ∀ r c : Idx,
      (Matrix.transpose M.1 * Matrix.J (Fin 2) K) r c = -(Matrix.J (Fin 2) K * M.1) r c :=
    fun r c => congr_fun (congr_fun hM r) c
  have h01 : M.1 i3 i2 = -M.1 i0 i1 := by
    have := hentry i2 i1; simp [i0, i1, i2, i3, Matrix.J, Matrix.mul_apply] at this; simpa [i0, i1, i2, i3] using this
  have h03 : M.1 i1 i2 = M.1 i0 i3 := by
    have := hentry i0 i3; simp [i0, i1, i2, i3, Matrix.J, Matrix.mul_apply] at this
    have := hentry i1 i2; simp [i0, i1, i2, i3, Matrix.J, Matrix.mul_apply] at this
    -- Wait: check which entry gives M i1 i2 = M i0 i3:
    -- (M^T * J) i2 i3 = -(J * M) i2 i3: M^T i2 i0 * J i0 i2? No, J has -1 at (0,2),(1,3) and +1 at (2,0),(3,1).
    -- (M^T * J) r (inr k) = -M (inl k) r; -(J * M) (inl j) c = M (inr j) c; -(J * M) (inr j) c = -M (inl j) c.
    -- So (r, c) = (inr 0, inr 1): -M (inl 1) (inr 0) = -M (inl 0) (inr 1) => M i1 i2 = M i0 i3!
    have h' := hentry i2 i3; simp [i0, i1, i2, i3, Matrix.J, Matrix.mul_apply] at h'
    simpa [i0, i1, i2, i3] using h'
  have h00 : M.1 i2 i2 = -M.1 i0 i0 := by
    have := hentry i2 i0; simp [i0, i1, i2, i3, Matrix.J, Matrix.mul_apply] at this; simpa [i0, i1, i2, i3] using this
  have h11 : M.1 i3 i3 = -M.1 i1 i1 := by
    have := hentry i3 i1; simp [i0, i1, i2, i3, Matrix.J, Matrix.mul_apply] at this; simpa [i0, i1, i2, i3] using this
  have h10 : M.1 i2 i3 = -M.1 i1 i0 := by
    have := hentry i3 i0; simp [i0, i1, i2, i3, Matrix.J, Matrix.mul_apply] at this; simpa [i0, i1, i2, i3] using this
  have h21 : M.1 i3 i0 = M.1 i2 i1 := by
    have := hentry i0 i1; simp [i0, i1, i2, i3, Matrix.J, Matrix.mul_apply] at this; simpa [i0, i1, i2, i3] using this
  simp only [i0, i1, i2, i3] at h01 h03 h00 h11 h10 h21
  ext r c
  rcases r with r | r <;> rcases c with c | c <;> fin_cases r <;> fin_cases c <;>
    simp [mZ, mx0, mx1, mH1, mE2, mF2, mH2, my0, my1, mW, mkSp4, eMat, i0, i1, i2, i3,
      Matrix.single, h01, h03, h00, h11, h10, h21]

private lemma uZ_ne_zero :
    UniversalEnvelopingAlgebra.ι K (mZ K) ≠ 0 := by
  intro h0
  letI : LieRing (Matrix Idx Idx K) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (Matrix Idx Idx K) := LieAlgebra.ofAssociativeAlgebra
  let incl : Sp4 K →ₗ⁅K⁆ Matrix Idx Idx K :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  let rep : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] Matrix Idx Idx K :=
    UniversalEnvelopingAlgebra.lift K incl
  have h1 : rep (UniversalEnvelopingAlgebra.ι K (mZ K)) = 0 := by rw [h0, map_zero]
  have h2 : rep (UniversalEnvelopingAlgebra.ι K (mZ K)) = (mZ K).1 :=
    UniversalEnvelopingAlgebra.lift_ι_apply K incl (mZ K)
  rw [h2] at h1
  have h3 := congr_fun (congr_fun h1 i0) i2
  simp [mZ, mkSp4, eMat, i0, i2, Matrix.single] at h3

private lemma lie_val_eq (A B : Sp4 K) : (⁅A, B⁆ : Sp4 K).1 = A.1 * B.1 - B.1 * A.1 := rfl

private lemma br_Z_x0 : ⁅mZ K, mx0 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mZ, mx0, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]
private lemma br_Z_x1 : ⁅mZ K, mx1 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mZ, mx1, mkSp4, mul_add, add_mul, eMat_mul, i0, i1, i2, i3]
private lemma br_Z_H1 : ⁅mZ K, mH1 K⁆ = (-2 : K) • mZ K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mZ, mH1, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try module
private lemma br_Z_E2 : ⁅mZ K, mE2 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mZ, mE2, mkSp4, eMat_mul, i0, i1, i2, i3]
private lemma br_Z_F2 : ⁅mZ K, mF2 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mZ, mF2, mkSp4, eMat_mul, i0, i1, i2, i3]
private lemma br_Z_H2 : ⁅mZ K, mH2 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mZ, mH2, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]
private lemma br_Z_y0 : ⁅mZ K, my0 K⁆ = -mx1 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mZ, my0, mx1, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_Z_y1 : ⁅mZ K, my1 K⁆ = mx0 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mZ, my1, mx0, mkSp4, mul_add, add_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_Z_W : ⁅mZ K, mW K⁆ = mH1 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mZ, mW, mH1, mkSp4, eMat_mul, i0, i1, i2, i3]

private lemma br_x0_x1 : ⁅mx0 K, mx1 K⁆ = (2 : K) • mZ K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx0, mx1, mZ, mkSp4, mul_add, add_mul, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try module
private lemma br_x0_H1 : ⁅mx0 K, mH1 K⁆ = -mx0 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx0, mH1, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_x0_E2 : ⁅mx0 K, mE2 K⁆ = mx1 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx0, mE2, mx1, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_x0_F2 : ⁅mx0 K, mF2 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx0, mF2, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]
private lemma br_x0_H2 : ⁅mx0 K, mH2 K⁆ = mx0 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx0, mH2, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_x0_y0 : ⁅mx0 K, my0 K⁆ = mH1 K - mH2 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx0, my0, mH1, mH2, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_x0_y1 : ⁅mx0 K, my1 K⁆ = (-2 : K) • mF2 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx0, my1, mF2, mkSp4, mul_add, add_mul, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try module
private lemma br_x0_W : ⁅mx0 K, mW K⁆ = -my1 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx0, mW, my1, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel

private lemma br_x1_H1 : ⁅mx1 K, mH1 K⁆ = -mx1 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx1, mH1, mkSp4, mul_add, add_mul, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_x1_E2 : ⁅mx1 K, mE2 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx1, mE2, mkSp4, mul_add, add_mul, eMat_mul, i0, i1, i2, i3]
private lemma br_x1_F2 : ⁅mx1 K, mF2 K⁆ = mx0 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx1, mF2, mx0, mkSp4, mul_add, add_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_x1_H2 : ⁅mx1 K, mH2 K⁆ = -mx1 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx1, mH2, mkSp4, mul_add, add_mul, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_x1_y0 : ⁅mx1 K, my0 K⁆ = (-2 : K) • mE2 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx1, my0, mE2, mkSp4, mul_add, add_mul, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try module
private lemma br_x1_y1 : ⁅mx1 K, my1 K⁆ = mH1 K + mH2 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx1, my1, mH1, mH2, mkSp4, mul_add, add_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_x1_W : ⁅mx1 K, mW K⁆ = my0 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mx1, mW, my0, mkSp4, mul_add, add_mul, eMat_mul, i0, i1, i2, i3]; try abel

private lemma br_H1_E2 : ⁅mH1 K, mE2 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mH1, mE2, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]
private lemma br_H1_F2 : ⁅mH1 K, mF2 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mH1, mF2, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]
private lemma br_H1_H2 : ⁅mH1 K, mH2 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mH1, mH2, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]
private lemma br_H1_y0 : ⁅mH1 K, my0 K⁆ = -my0 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mH1, my0, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_H1_y1 : ⁅mH1 K, my1 K⁆ = -my1 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mH1, my1, mkSp4, mul_add, add_mul, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_H1_W : ⁅mH1 K, mW K⁆ = (-2 : K) • mW K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mH1, mW, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try module

private lemma br_E2_F2 : ⁅mE2 K, mF2 K⁆ = mH2 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mE2, mF2, mH2, mkSp4, eMat_mul, i0, i1, i2, i3]
private lemma br_E2_H2 : ⁅mE2 K, mH2 K⁆ = (-2 : K) • mE2 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mE2, mH2, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try module
private lemma br_E2_y0 : ⁅mE2 K, my0 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mE2, my0, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]
private lemma br_E2_y1 : ⁅mE2 K, my1 K⁆ = my0 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mE2, my1, my0, mkSp4, mul_add, add_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_E2_W : ⁅mE2 K, mW K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mE2, mW, mkSp4, eMat_mul, i0, i1, i2, i3]

private lemma br_F2_H2 : ⁅mF2 K, mH2 K⁆ = (2 : K) • mF2 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mF2, mH2, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try module
private lemma br_F2_y0 : ⁅mF2 K, my0 K⁆ = my1 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mF2, my0, my1, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_F2_y1 : ⁅mF2 K, my1 K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mF2, my1, mkSp4, mul_add, add_mul, eMat_mul, i0, i1, i2, i3]
private lemma br_F2_W : ⁅mF2 K, mW K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mF2, mW, mkSp4, eMat_mul, i0, i1, i2, i3]

private lemma br_H2_y0 : ⁅mH2 K, my0 K⁆ = my0 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mH2, my0, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_H2_y1 : ⁅mH2 K, my1 K⁆ = -my1 K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mH2, my1, mkSp4, mul_add, add_mul, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try abel
private lemma br_H2_W : ⁅mH2 K, mW K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, mH2, mW, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]

private lemma br_y0_y1 : ⁅my0 K, my1 K⁆ = (-2 : K) • mW K := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, my0, my1, mW, mkSp4, mul_add, add_mul, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]; try module
private lemma br_y0_W : ⁅my0 K, mW K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, my0, mW, mkSp4, mul_sub, sub_mul, eMat_mul, i0, i1, i2, i3]
private lemma br_y1_W : ⁅my1 K, mW K⁆ = 0 := by
  ext : 1; simp [lie_val_eq, LieSubalgebra.coe_bracket, Ring.lie_def, my1, mW, mkSp4, mul_add, add_mul, eMat_mul, i0, i1, i2, i3]

end Sp4Basis

section Algebras

variable (K : Type) [Field K]

abbrev rM_rel : FreeAlgebra K (Fin 6) → FreeAlgebra K (Fin 6) → Prop :=
  let ιM := FreeAlgebra.ι K (X := Fin 6)
  fun a b =>
    (∃ i : Fin 6, a = ιM 5 * ιM i ∧ b = ιM i * ιM 5) ∨
    (a = ιM 2 * ιM 0 ∧ b = ιM 0 * ιM 2 + 2 * ιM 0) ∨
    (a = ιM 2 * ιM 1 ∧ b = ιM 1 * ιM 2 - 2 * ιM 1) ∨
    (a = ιM 0 * ιM 1 ∧ b = ιM 1 * ιM 0 + ιM 2) ∨
    (a = ιM 2 * ιM 3 ∧ b = ιM 3 * ιM 2 + ιM 3) ∨
    (a = ιM 2 * ιM 4 ∧ b = ιM 4 * ιM 2 - ιM 4) ∨
    (a = ιM 0 * ιM 3 ∧ b = ιM 3 * ιM 0) ∨
    (a = ιM 0 * ιM 4 ∧ b = ιM 4 * ιM 0 + ιM 3) ∨
    (a = ιM 1 * ιM 3 ∧ b = ιM 3 * ιM 1 + ιM 4) ∨
    (a = ιM 1 * ιM 4 ∧ b = ιM 4 * ιM 1) ∨
    (a = ιM 3 * ιM 4 ∧ b = ιM 4 * ιM 3 + 2 * (ιM 0 * ιM 1 + ιM 1 * ιM 0) + ιM 2 * ιM 2 - ιM 5)

abbrev rA_rel : FreeAlgebra K ((Fin 2 ⊕ Fin 2) ⊕ Fin 6) →
    FreeAlgebra K ((Fin 2 ⊕ Fin 2) ⊕ Fin 6) → Prop :=
  let ι := FreeAlgebra.ι K (X := (Fin 2 ⊕ Fin 2) ⊕ Fin 6)
  let jL := FreeAlgebra.lift K (fun x : Fin 2 ⊕ Fin 2 => ι (.inl x))
  let jR := FreeAlgebra.lift K (fun y : Fin 6 => ι (.inr y))
  fun a b =>
    (∃ x y, WeylRel K 2 x y ∧ a = jL x ∧ b = jL y) ∨
    (∃ x y, a = ι (.inl x) * ι (.inr y) ∧ b = ι (.inr y) * ι (.inl x)) ∨
    (∃ x y, rM_rel K x y ∧ a = jR x ∧ b = jR y)

abbrev AlgA := (ringConGen (rA_rel K)).Quotient

abbrev GenB := Bool ⊕ Fin 6

abbrev rB_rel : FreeAlgebra K GenB → FreeAlgebra K GenB → Prop :=
  let ιB := FreeAlgebra.ι K (X := GenB)
  let jRM := FreeAlgebra.lift K (fun y : Fin 6 => ιB (.inr y))
  fun a b =>
    (a = ιB (.inl true) * ιB (.inl false) ∧ b = ιB (.inl false) * ιB (.inl true) + 1) ∨
    (∃ x y, a = ιB (.inl x) * ιB (.inr y) ∧ b = ιB (.inr y) * ιB (.inl x)) ∨
    (∃ x y, rM_rel K x y ∧ a = jRM x ∧ b = jRM y)

abbrev AlgB := (ringConGen (rB_rel K)).Quotient

abbrev GenALoc := ((Fin 2 ⊕ Fin 2) ⊕ Fin 6) ⊕ Unit

abbrev rALoc_rel : FreeAlgebra K GenALoc → FreeAlgebra K GenALoc → Prop :=
  let ιL := FreeAlgebra.ι K (X := GenALoc)
  let jA := FreeAlgebra.lift K (fun x : (Fin 2 ⊕ Fin 2) ⊕ Fin 6 => ιL (.inl x))
  fun a b =>
    (∃ x y, rA_rel K x y ∧ a = jA x ∧ b = jA y) ∨
    (a = ιL (.inl (.inl (.inl 1))) * ιL (.inr ()) ∧ b = 1) ∨
    (a = ιL (.inr ()) * ιL (.inl (.inl (.inl 1))) ∧ b = 1)

abbrev AlgALoc := (ringConGen (rALoc_rel K)).Quotient

private def mkA : FreeAlgebra K ((Fin 2 ⊕ Fin 2) ⊕ Fin 6) →ₐ[K] AlgA K :=
  RingCon.mkₐ K (ringConGen (rA_rel K))

private def mkB : FreeAlgebra K GenB →ₐ[K] AlgB K :=
  RingCon.mkₐ K (ringConGen (rB_rel K))

private def mkALoc : FreeAlgebra K GenALoc →ₐ[K] AlgALoc K :=
  RingCon.mkₐ K (ringConGen (rALoc_rel K))

private def jA_to_ALoc : AlgA K →ₐ[K] AlgALoc K :=
  RingCon.liftₐ (ringConGen (rA_rel K))
    ((mkALoc K).comp (FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (.inl x)))) <| by
      rw [RingCon.ringConGen_le]
      intro a b hab
      change mkALoc K (FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (.inl x)) a) =
        mkALoc K (FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (.inl x)) b)
      exact Quotient.sound (RingCon.le_ringConGen _ _ (Or.inl ⟨a, b, hab, rfl, rfl⟩))

private def jB_to_A : AlgB K →ₐ[K] AlgA K :=
  let liftB : FreeAlgebra K GenB →ₐ[K] FreeAlgebra K ((Fin 2 ⊕ Fin 2) ⊕ Fin 6) :=
    FreeAlgebra.lift K (fun g : GenB => match g with
      | .inl false => FreeAlgebra.ι K (.inl (.inl 0))
      | .inl true  => FreeAlgebra.ι K (.inl (.inr 0))
      | .inr y     => FreeAlgebra.ι K (.inr y))
  RingCon.liftₐ (ringConGen (rB_rel K)) ((mkA K).comp liftB) <| by
    rw [RingCon.ringConGen_le]
    intro a b hab
    change mkA K (liftB a) = mkA K (liftB b)
    rcases hab with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
    · have hrel := WeylRel.mixed (K := K) (r := 2) 0 0
      have hsound : mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
          (FreeAlgebra.ι K (.inr (0 : Fin 2)) * FreeAlgebra.ι K (.inl (0 : Fin 2)))) =
        mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
          (FreeAlgebra.ι K (.inl (0 : Fin 2)) * FreeAlgebra.ι K (.inr (0 : Fin 2)) +
            if (0 : Fin 2) = 0 then 1 else 0)) :=
        Quotient.sound (RingCon.le_ringConGen _ _ (Or.inl ⟨_, _, hrel, rfl, rfl⟩))
      simpa only [liftB, map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, ↓reduceIte] using hsound
    · cases x
      · simp only [liftB, map_mul, FreeAlgebra.lift_ι_apply]
        exact Quotient.sound (RingCon.le_ringConGen _ _ (Or.inr (Or.inl ⟨.inl 0, y, rfl, rfl⟩)))
      · simp only [liftB, map_mul, FreeAlgebra.lift_ι_apply]
        exact Quotient.sound (RingCon.le_ringConGen _ _ (Or.inr (Or.inl ⟨.inr 0, y, rfl, rfl⟩)))
    · have hcomp : liftB.comp (FreeAlgebra.lift K (fun y : Fin 6 => FreeAlgebra.ι K (X := GenB) (.inr y))) =
          FreeAlgebra.lift K (fun y : Fin 6 => FreeAlgebra.ι K (X := (Fin 2 ⊕ Fin 2) ⊕ Fin 6) (.inr y)) := by
        apply FreeAlgebra.hom_ext
        funext y
        simp [liftB]
      have h1 : liftB (FreeAlgebra.lift K (fun y : Fin 6 => FreeAlgebra.ι K (X := GenB) (.inr y)) x) =
          FreeAlgebra.lift K (fun y : Fin 6 => FreeAlgebra.ι K (X := (Fin 2 ⊕ Fin 2) ⊕ Fin 6) (.inr y)) x :=
        congrArg (fun φ => φ x) hcomp
      have h2 : liftB (FreeAlgebra.lift K (fun y : Fin 6 => FreeAlgebra.ι K (X := GenB) (.inr y)) y) =
          FreeAlgebra.lift K (fun y : Fin 6 => FreeAlgebra.ι K (X := (Fin 2 ⊕ Fin 2) ⊕ Fin 6) (.inr y)) y :=
        congrArg (fun φ => φ y) hcomp
      rw [h1, h2]
      exact Quotient.sound (RingCon.le_ringConGen _ _ (Or.inr (Or.inr ⟨x, y, hxy, rfl, rfl⟩)))

-- Representation of AlgALoc on ℤ →₀ AlgB K

private lemma algB_smul_add (k : K) (a b : AlgB K) : k • (a + b) = k • a + k • b := smul_add k a b
private lemma algB_add_smul (k l : K) (a : AlgB K) : (k + l) • a = k • a + l • a := add_smul k l a
private lemma algB_smul_zero (k : K) : k • (0 : AlgB K) = 0 :=
  have h : k • (0 : AlgB K) = algebraMap K (AlgB K) k * (0 : AlgB K) := Algebra.smul_def k (0 : AlgB K)
  h.trans (mul_zero _)
private lemma algB_zero_smul (a : AlgB K) : (0 : K) • a = 0 := zero_smul K a
private lemma algB_one_smul (a : AlgB K) : (1 : K) • a = a := one_smul K a
private lemma algB_smul_comm (k l : K) (a : AlgB K) : k • (l • a) = l • (k • a) := smul_comm k l a
private lemma algA_zero_smul (a : AlgA K) : (0 : K) • a = 0 := zero_smul K a
private lemma algA_one_smul (a : AlgA K) : (1 : K) • a = a := one_smul K a
private lemma algA_add_smul (k l : K) (a : AlgA K) : (k + l) • a = k • a + l • a := add_smul k l a
private lemma algALoc_add_smul (k l : K) (a : AlgALoc K) : (k + l) • a = k • a + l • a := add_smul k l a
private lemma algALoc_smul_smul (k l : K) (a : AlgALoc K) : k • (l • a) = (k * l) • a := smul_smul k l a
private lemma algALoc_one_smul (a : AlgALoc K) : (1 : K) • a = a := one_smul K a
private lemma algALoc_zero_smul (a : AlgALoc K) : (0 : K) • a = 0 := zero_smul K a
private lemma algALoc_neg_smul (k : K) (a : AlgALoc K) : (-k) • a = -(k • a) := neg_smul k a
private lemma algALoc_smul_comm (k l : K) (a : AlgALoc K) : k • (l • a) = l • (k • a) := smul_comm k l a
private lemma algALoc_smul_sum {ι : Type*} (k : K) (t : Finset ι) (f : ι → AlgALoc K) :
    k • ∑ i ∈ t, f i = ∑ i ∈ t, k • f i := Finset.smul_sum

abbrev LaurB := ℤ →₀ AlgB K

private def opL (b : AlgB K) : Module.End K (LaurB K) where
  toFun f := f.mapRange (fun c => b * c) (mul_zero b)
  map_add' f g := by ext n; simp [mul_add]
  map_smul' k f := by ext n; simp

private def opLHom : AlgB K →ₐ[K] Module.End K (LaurB K) where
  toFun := opL K
  map_one' := by
    apply LinearMap.ext; intro f; ext n; simp [opL]
  map_mul' a b := by
    apply LinearMap.ext; intro f; ext n; simp [opL, mul_assoc]
  map_zero' := by
    apply LinearMap.ext; intro f; ext n; simp [opL]
  map_add' a b := by
    apply LinearMap.ext; intro f; ext n; simp [opL, add_mul]
  commutes' k := by
    apply LinearMap.ext; intro f; ext n
    simp [opL, Algebra.algebraMap_eq_smul_one]

private def opQ : Module.End K (LaurB K) :=
  Finsupp.lsum K (fun n : ℤ =>
    { toFun := fun b => Finsupp.single (n + 1) b
      map_add' := fun b1 b2 => Finsupp.single_add (n + 1) b1 b2
      map_smul' := fun k b => (Finsupp.smul_single k (n + 1) b).symm })

private def opQinv : Module.End K (LaurB K) :=
  Finsupp.lsum K (fun n : ℤ =>
    { toFun := fun b => Finsupp.single (n - 1) b
      map_add' := fun b1 b2 => Finsupp.single_add (n - 1) b1 b2
      map_smul' := fun k b => (Finsupp.smul_single k (n - 1) b).symm })

private def opP : Module.End K (LaurB K) :=
  Finsupp.lsum K (fun n : ℤ =>
    { toFun := fun b => Finsupp.single (n - 1) ((n : K) • b)
      map_add' := fun b1 b2 => by
        rw [algB_smul_add, Finsupp.single_add]
      map_smul' := fun k b => by
        ext m
        simp only [RingHom.id_apply, Finsupp.smul_apply, Finsupp.single_apply]
        split_ifs
        · exact (algB_smul_comm K k (n : K) b).symm
        · exact (algB_smul_zero K k).symm })

private lemma opL_single (b : AlgB K) (n : ℤ) (c : AlgB K) :
    opL K b (Finsupp.single n c) = Finsupp.single n (b * c) := by
  ext m
  by_cases h : n = m
  · subst h; simp [opL]
  · simp [opL, h]

private lemma opQ_single (n : ℤ) (b : AlgB K) :
    opQ K (Finsupp.single n b) = Finsupp.single (n + 1) b := by
  simp [opQ]

private lemma opQinv_single (n : ℤ) (b : AlgB K) :
    opQinv K (Finsupp.single n b) = Finsupp.single (n - 1) b := by
  simp [opQinv]

private lemma opP_single (n : ℤ) (b : AlgB K) :
    opP K (Finsupp.single n b) = Finsupp.single (n - 1) ((n : K) • b) := by
  simp [opP]

private lemma opQ_mul_opQinv : opQ K * opQinv K = 1 := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro b
  simp [Module.End.mul_apply, opQ_single, opQinv_single]

private lemma opQinv_mul_opQ : opQinv K * opQ K = 1 := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro b
  simp [Module.End.mul_apply, opQ_single, opQinv_single]

private lemma opP_mul_opQ : opP K * opQ K = opQ K * opP K + 1 := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro b
  change opP K (opQ K (Finsupp.single n b)) =
    opQ K (opP K (Finsupp.single n b)) + Finsupp.single n b
  rw [opQ_single, opP_single, opP_single, opQ_single, add_sub_cancel_right, sub_add_cancel,
    Int.cast_add, Int.cast_one, algB_add_smul, algB_one_smul, Finsupp.single_add]

private lemma opL_comm_opQ (b : AlgB K) : opLHom K b * opQ K = opQ K * opLHom K b := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro c
  change opL K b (opQ K (Finsupp.single n c)) = opQ K (opL K b (Finsupp.single n c))
  rw [opQ_single, opL_single, opL_single, opQ_single]

private lemma opL_comm_opP (b : AlgB K) : opLHom K b * opP K = opP K * opLHom K b := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro c
  change opL K b (opP K (Finsupp.single n c)) = opP K (opL K b (Finsupp.single n c))
  rw [opP_single, opL_single, opL_single, opP_single, mul_smul_comm]

private def rhoALoc : AlgALoc K →ₐ[K] Module.End K (LaurB K) :=
  let gFun : GenALoc → Module.End K (LaurB K) := fun g =>
    match g with
    | .inl (.inl (.inl 0)) => opLHom K (mkB K (FreeAlgebra.ι K (.inl false)))
    | .inl (.inl (.inl 1)) => opQ K
    | .inl (.inl (.inr 0)) => opLHom K (mkB K (FreeAlgebra.ι K (.inl true)))
    | .inl (.inl (.inr 1)) => opP K
    | .inl (.inr y)        => opLHom K (mkB K (FreeAlgebra.ι K (.inr y)))
    | .inr ()              => opQinv K
  RingCon.liftₐ (ringConGen (rALoc_rel K)) (FreeAlgebra.lift K gFun) <| by
    rw [RingCon.ringConGen_le]
    intro a b hab
    change FreeAlgebra.lift K gFun a = FreeAlgebra.lift K gFun b
    rcases hab with ⟨x, y, hxy, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hxy with ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩
      · cases huv with
        | positions i j =>
          fin_cases i <;> fin_cases j <;> simp [gFun, opL_comm_opQ]
        | derivatives i j =>
          fin_cases i <;> fin_cases j <;> simp [gFun, opL_comm_opP]
        | mixed i j =>
          fin_cases i <;> fin_cases j
          · simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, ↓reduceIte, gFun]
            rw [← map_mul (opLHom K), ← map_mul (opLHom K), ← map_one (opLHom K),
              ← map_add (opLHom K)]
            congr 1
            change mkB K (FreeAlgebra.ι K (.inl true) * FreeAlgebra.ι K (.inl false)) =
              mkB K (FreeAlgebra.ι K (.inl false) * FreeAlgebra.ι K (.inl true) + 1)
            exact Quotient.sound (RingCon.le_ringConGen _ _ (Or.inl ⟨rfl, rfl⟩))
          · simp [gFun, opL_comm_opQ]
          · simp [gFun, opL_comm_opP]
          · simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, ↓reduceIte, gFun]
            exact opP_mul_opQ K
      · rcases u with i | i <;> fin_cases i
        · simp only [map_mul, FreeAlgebra.lift_ι_apply, gFun]
          rw [← map_mul (opLHom K), ← map_mul (opLHom K)]
          congr 1
          change mkB K (FreeAlgebra.ι K (.inl false) * FreeAlgebra.ι K (.inr v)) =
            mkB K (FreeAlgebra.ι K (.inr v) * FreeAlgebra.ι K (.inl false))
          exact Quotient.sound (RingCon.le_ringConGen _ _ (Or.inr (Or.inl ⟨false, v, rfl, rfl⟩)))
        · simp [gFun, opL_comm_opQ]
        · simp only [map_mul, FreeAlgebra.lift_ι_apply, gFun]
          rw [← map_mul (opLHom K), ← map_mul (opLHom K)]
          congr 1
          change mkB K (FreeAlgebra.ι K (.inl true) * FreeAlgebra.ι K (.inr v)) =
            mkB K (FreeAlgebra.ι K (.inr v) * FreeAlgebra.ι K (.inl true))
          exact Quotient.sound (RingCon.le_ringConGen _ _ (Or.inr (Or.inl ⟨true, v, rfl, rfl⟩)))
        · simp [gFun, opL_comm_opP]
      · have hcomp : (FreeAlgebra.lift K gFun).comp
            ((FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (X := GenALoc) (.inl t))).comp
              (FreeAlgebra.lift K (fun y : Fin 6 => FreeAlgebra.ι K (X := (Fin 2 ⊕ Fin 2) ⊕ Fin 6) (.inr y)))) =
            (opLHom K).comp ((mkB K).comp (FreeAlgebra.lift K (fun y : Fin 6 => FreeAlgebra.ι K (X := GenB) (.inr y)))) := by
          apply FreeAlgebra.hom_ext
          funext y
          simp [gFun]
        have h1 := congrArg (fun φ => φ u) hcomp
        have h2 := congrArg (fun φ => φ v) hcomp
        simp only [AlgHom.comp_apply] at h1 h2
        rw [h1, h2]
        congr 1
        exact Quotient.sound (RingCon.le_ringConGen _ _ (Or.inr (Or.inr ⟨u, v, huv, rfl, rfl⟩)))
    · simp [gFun, opQ_mul_opQinv]
    · simp [gFun, opQinv_mul_opQ]

private lemma rhoALoc_comp_jA_jB (b : AlgB K) :
    rhoALoc K (jA_to_ALoc K (jB_to_A K b)) = opLHom K b := by
  have h : (rhoALoc K).comp ((jA_to_ALoc K).comp (jB_to_A K)) = opLHom K := by
    apply RingCon.Quotient.hom_extₐ
    apply FreeAlgebra.hom_ext
    funext g
    cases g with
    | inl tf => cases tf <;> simp [jB_to_A, jA_to_ALoc, rhoALoc, mkA, mkB, mkALoc]
    | inr y => simp [jB_to_A, jA_to_ALoc, rhoALoc, mkA, mkB, mkALoc]
  exact congrArg (fun φ => φ b) h

private def q1A : AlgA K := mkA K (FreeAlgebra.ι K (.inl (.inl 1)))
private def p1A : AlgA K := mkA K (FreeAlgebra.ι K (.inl (.inr 1)))

private lemma p1A_mul_q1A : p1A K * q1A K = q1A K * p1A K + 1 := by
  have hrel := WeylRel.mixed (K := K) (r := 2) 1 1
  have hsound : mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
      (FreeAlgebra.ι K (.inr (1 : Fin 2)) * FreeAlgebra.ι K (.inl (1 : Fin 2)))) =
    mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
      (FreeAlgebra.ι K (.inl (1 : Fin 2)) * FreeAlgebra.ι K (.inr (1 : Fin 2)) +
        if (1 : Fin 2) = 1 then 1 else 0)) :=
    Quotient.sound (RingCon.le_ringConGen _ _ (Or.inl ⟨_, _, hrel, rfl, rfl⟩))
  simpa only [q1A, p1A, map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, ↓reduceIte] using hsound

private lemma q1A_comm_jB (b : AlgB K) : q1A K * jB_to_A K b = jB_to_A K b * q1A K := by
  induction b using Quotient.inductionOn' with
  | h x =>
    induction x using FreeAlgebra.induction with
    | grade0 k =>
      change q1A K * jB_to_A K (algebraMap K (AlgB K) k) = jB_to_A K (algebraMap K (AlgB K) k) * q1A K
      rw [AlgHom.commutes, Algebra.commutes]
    | grade1 g =>
      cases g with
      | inl tf =>
        cases tf
        · have hrel := WeylRel.positions (K := K) (r := 2) 1 0
          have hs : mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
              (FreeAlgebra.ι K (.inl (1 : Fin 2)) * FreeAlgebra.ι K (.inl (0 : Fin 2)))) =
            mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
              (FreeAlgebra.ι K (.inl (0 : Fin 2)) * FreeAlgebra.ι K (.inl (1 : Fin 2)))) :=
            Quotient.sound (RingCon.le_ringConGen _ _ (Or.inl ⟨_, _, hrel, rfl, rfl⟩))
          change q1A K * jB_to_A K (mkB K (FreeAlgebra.ι K (.inl false))) =
            jB_to_A K (mkB K (FreeAlgebra.ι K (.inl false))) * q1A K
          simp only [jB_to_A, mkB, RingCon.liftₐ_mk, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
          simpa [q1A, mkA] using hs
        · have hrel := WeylRel.mixed (K := K) (r := 2) 0 1
          have hs : mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
              (FreeAlgebra.ι K (.inr (0 : Fin 2)) * FreeAlgebra.ι K (.inl (1 : Fin 2)))) =
            mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
              (FreeAlgebra.ι K (.inl (1 : Fin 2)) * FreeAlgebra.ι K (.inr (0 : Fin 2)) +
                if (0 : Fin 2) = 1 then 1 else 0)) :=
            Quotient.sound (RingCon.le_ringConGen _ _ (Or.inl ⟨_, _, hrel, rfl, rfl⟩))
          change q1A K * jB_to_A K (mkB K (FreeAlgebra.ι K (.inl true))) =
            jB_to_A K (mkB K (FreeAlgebra.ι K (.inl true))) * q1A K
          simp only [jB_to_A, mkB, RingCon.liftₐ_mk, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
          simpa [q1A, mkA] using hs.symm
      | inr y =>
        have hs : mkA K (FreeAlgebra.ι K (.inl (.inl 1)) * FreeAlgebra.ι K (.inr y)) =
            mkA K (FreeAlgebra.ι K (.inr y) * FreeAlgebra.ι K (.inl (.inl 1))) :=
          Quotient.sound (RingCon.le_ringConGen _ _ (Or.inr (Or.inl ⟨.inl 1, y, rfl, rfl⟩)))
        change q1A K * jB_to_A K (mkB K (FreeAlgebra.ι K (.inr y))) =
          jB_to_A K (mkB K (FreeAlgebra.ι K (.inr y))) * q1A K
        simp only [jB_to_A, mkB, RingCon.liftₐ_mk, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
        simpa [q1A, mkA] using hs
    | add x y hx hy =>
      change q1A K * jB_to_A K (mkB K (x + y)) = jB_to_A K (mkB K (x + y)) * q1A K
      rw [map_add, map_add, mul_add, add_mul]
      exact congrArg₂ (· + ·) hx hy
    | mul x y hx hy =>
      change q1A K * jB_to_A K (mkB K (x * y)) = jB_to_A K (mkB K (x * y)) * q1A K
      change q1A K * jB_to_A K (mkB K x) = jB_to_A K (mkB K x) * q1A K at hx
      change q1A K * jB_to_A K (mkB K y) = jB_to_A K (mkB K y) * q1A K at hy
      rw [map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

private lemma p1A_comm_jB (b : AlgB K) : p1A K * jB_to_A K b = jB_to_A K b * p1A K := by
  induction b using Quotient.inductionOn' with
  | h x =>
    induction x using FreeAlgebra.induction with
    | grade0 k =>
      change p1A K * jB_to_A K (algebraMap K (AlgB K) k) = jB_to_A K (algebraMap K (AlgB K) k) * p1A K
      rw [AlgHom.commutes, Algebra.commutes]
    | grade1 g =>
      cases g with
      | inl tf =>
        cases tf
        · have hrel := WeylRel.mixed (K := K) (r := 2) 1 0
          have hs : mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
              (FreeAlgebra.ι K (.inr (1 : Fin 2)) * FreeAlgebra.ι K (.inl (0 : Fin 2)))) =
            mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
              (FreeAlgebra.ι K (.inl (0 : Fin 2)) * FreeAlgebra.ι K (.inr (1 : Fin 2)) +
                if (1 : Fin 2) = 0 then 1 else 0)) :=
            Quotient.sound (RingCon.le_ringConGen _ _ (Or.inl ⟨_, _, hrel, rfl, rfl⟩))
          change p1A K * jB_to_A K (mkB K (FreeAlgebra.ι K (.inl false))) =
            jB_to_A K (mkB K (FreeAlgebra.ι K (.inl false))) * p1A K
          simp only [jB_to_A, mkB, RingCon.liftₐ_mk, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
          simpa [p1A, mkA] using hs
        · have hrel := WeylRel.derivatives (K := K) (r := 2) 1 0
          have hs : mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
              (FreeAlgebra.ι K (.inr (1 : Fin 2)) * FreeAlgebra.ι K (.inr (0 : Fin 2)))) =
            mkA K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (.inl t))
              (FreeAlgebra.ι K (.inr (0 : Fin 2)) * FreeAlgebra.ι K (.inr (1 : Fin 2)))) :=
            Quotient.sound (RingCon.le_ringConGen _ _ (Or.inl ⟨_, _, hrel, rfl, rfl⟩))
          change p1A K * jB_to_A K (mkB K (FreeAlgebra.ι K (.inl true))) =
            jB_to_A K (mkB K (FreeAlgebra.ι K (.inl true))) * p1A K
          simp only [jB_to_A, mkB, RingCon.liftₐ_mk, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
          simpa [p1A, mkA] using hs
      | inr y =>
        have hs : mkA K (FreeAlgebra.ι K (.inl (.inr 1)) * FreeAlgebra.ι K (.inr y)) =
            mkA K (FreeAlgebra.ι K (.inr y) * FreeAlgebra.ι K (.inl (.inr 1))) :=
          Quotient.sound (RingCon.le_ringConGen _ _ (Or.inr (Or.inl ⟨.inr 1, y, rfl, rfl⟩)))
        change p1A K * jB_to_A K (mkB K (FreeAlgebra.ι K (.inr y))) =
          jB_to_A K (mkB K (FreeAlgebra.ι K (.inr y))) * p1A K
        simp only [jB_to_A, mkB, RingCon.liftₐ_mk, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
        simpa [p1A, mkA] using hs
    | add x y hx hy =>
      change p1A K * jB_to_A K (mkB K (x + y)) = jB_to_A K (mkB K (x + y)) * p1A K
      rw [map_add, map_add, mul_add, add_mul]
      exact congrArg₂ (· + ·) hx hy
    | mul x y hx hy =>
      change p1A K * jB_to_A K (mkB K (x * y)) = jB_to_A K (mkB K (x * y)) * p1A K
      change p1A K * jB_to_A K (mkB K x) = jB_to_A K (mkB K x) * p1A K at hx
      change p1A K * jB_to_A K (mkB K y) = jB_to_A K (mkB K y) * p1A K at hy
      rw [map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

private lemma p1A_pow_mul_q1A (n : ℕ) :
    p1A K ^ n * q1A K = q1A K * p1A K ^ n + (n : K) • p1A K ^ (n - 1) := by
  induction n with
  | zero => simp [algA_zero_smul]
  | succ n ih =>
    cases n with
    | zero => simpa [algA_one_smul] using p1A_mul_q1A K
    | succ m =>
      have h1 : p1A K ^ (m + 2) * q1A K = p1A K * (p1A K ^ (m + 1) * q1A K) := by
        rw [pow_succ', mul_assoc]
      rw [h1, ih, mul_add, ← mul_assoc, p1A_mul_q1A K]
      simp only [Nat.add_sub_cancel, mul_smul_comm, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul, mul_assoc, ← pow_succ', add_assoc, ← pow_succ']
      congr 1
      simp only [algA_add_smul, algA_one_smul]
      abel

private lemma algA_normal_form (a : AlgA K) :
    ∃ (f : (ℕ × ℕ) →₀ AlgB K), a = f.sum (fun ij b => jB_to_A K b * q1A K ^ ij.1 * p1A K ^ ij.2) := by
  let S : Set (AlgA K) := {a | ∃ f : (ℕ × ℕ) →₀ AlgB K,
    a = f.sum (fun ij b => jB_to_A K b * q1A K ^ ij.1 * p1A K ^ ij.2)}
  have hzero : (0 : AlgA K) ∈ S := ⟨0, by simp⟩
  have hadd : ∀ x y, x ∈ S → y ∈ S → x + y ∈ S := by
    rintro x y ⟨fx, rfl⟩ ⟨fy, rfl⟩
    refine ⟨fx + fy, ?_⟩
    rw [Finsupp.sum_add_index']
    · intro ij; simp
    · intro ij b1 b2; simp [map_add, add_mul]
  have hsingle : ∀ (i j : ℕ) (b : AlgB K), jB_to_A K b * q1A K ^ i * p1A K ^ j ∈ S := by
    intro i j b
    refine ⟨Finsupp.single (i, j) b, ?_⟩
    simp
  have hmul_q1 : ∀ x, x ∈ S → x * q1A K ∈ S := by
    rintro x ⟨fx, rfl⟩
    rw [Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_induction _ (fun z => z ∈ S) hadd hzero ?_
    intro ij _
    rw [mul_assoc, p1A_pow_mul_q1A K ij.2, mul_add]
    apply hadd
    · have : jB_to_A K (fx ij) * q1A K ^ ij.1 * (q1A K * p1A K ^ ij.2) =
          jB_to_A K (fx ij) * q1A K ^ (ij.1 + 1) * p1A K ^ ij.2 := by
        rw [pow_succ]; noncomm_ring
      rw [this]
      exact hsingle (ij.1 + 1) ij.2 (fx ij)
    · have : jB_to_A K (fx ij) * q1A K ^ ij.1 * ((ij.2 : K) • p1A K ^ (ij.2 - 1)) =
          jB_to_A K ((ij.2 : K) • fx ij) * q1A K ^ ij.1 * p1A K ^ (ij.2 - 1) := by
        simp [map_smul, smul_mul_assoc, mul_smul_comm]
      rw [this]
      exact hsingle ij.1 (ij.2 - 1) ((ij.2 : K) • fx ij)
  have hmul_p1 : ∀ x, x ∈ S → x * p1A K ∈ S := by
    rintro x ⟨fx, rfl⟩
    rw [Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_induction _ (fun z => z ∈ S) hadd hzero ?_
    intro ij _
    have : jB_to_A K (fx ij) * q1A K ^ ij.1 * p1A K ^ ij.2 * p1A K =
        jB_to_A K (fx ij) * q1A K ^ ij.1 * p1A K ^ (ij.2 + 1) := by
      rw [pow_succ]; noncomm_ring
    rw [this]
    exact hsingle ij.1 (ij.2 + 1) (fx ij)
  have hmul_jB : ∀ x (c : AlgB K), x ∈ S → x * jB_to_A K c ∈ S := by
    rintro x c ⟨fx, rfl⟩
    rw [Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_induction _ (fun z => z ∈ S) hadd hzero ?_
    intro ij _
    have hq : q1A K ^ ij.1 * jB_to_A K c = jB_to_A K c * q1A K ^ ij.1 :=
      Commute.pow_left (q1A_comm_jB K c) ij.1
    have hp : p1A K ^ ij.2 * jB_to_A K c = jB_to_A K c * p1A K ^ ij.2 :=
      Commute.pow_left (p1A_comm_jB K c) ij.2
    have : jB_to_A K (fx ij) * q1A K ^ ij.1 * p1A K ^ ij.2 * jB_to_A K c =
        jB_to_A K (fx ij * c) * q1A K ^ ij.1 * p1A K ^ ij.2 := by
      rw [mul_assoc (jB_to_A K (fx ij) * q1A K ^ ij.1), hp, ← mul_assoc,
        mul_assoc (jB_to_A K (fx ij)), hq, ← mul_assoc, ← map_mul]
    rw [this]
    exact hsingle ij.1 ij.2 (fx ij * c)
  have hmul : ∀ x y, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    rcases hy with ⟨fy, rfl⟩
    rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_induction _ (fun z => z ∈ S) hadd hzero ?_
    intro ij _
    rw [← mul_assoc, ← mul_assoc]
    have h1 : x * jB_to_A K (fy ij) ∈ S := hmul_jB x (fy ij) hx
    have h2 : ∀ n, ∀ z, z ∈ S → z * q1A K ^ n ∈ S := by
      intro n
      induction n with
      | zero => intro z hz; simpa using hz
      | succ n ihn => intro z hz; rw [pow_succ, ← mul_assoc]; exact hmul_q1 _ (ihn z hz)
    have h3 : ∀ n, ∀ z, z ∈ S → z * p1A K ^ n ∈ S := by
      intro n
      induction n with
      | zero => intro z hz; simpa using hz
      | succ n ihn => intro z hz; rw [pow_succ, ← mul_assoc]; exact hmul_p1 _ (ihn z hz)
    exact h3 ij.2 _ (h2 ij.1 _ h1)
  induction a using Quotient.inductionOn' with
  | h x =>
    induction x using FreeAlgebra.induction with
    | grade0 k =>
      have : mkA K (algebraMap K _ k) = jB_to_A K (algebraMap K (AlgB K) k) * q1A K ^ 0 * p1A K ^ 0 := by
        simp [mkA, AlgHom.commutes]
      change mkA K (algebraMap K _ k) ∈ S
      rw [this]
      exact hsingle 0 0 (algebraMap K (AlgB K) k)
    | grade1 g =>
      change mkA K (FreeAlgebra.ι K g) ∈ S
      rcases g with (i | i) | y
      · fin_cases i
        · dsimp only [Fin.zero_eta]
          have : mkA K (FreeAlgebra.ι K (.inl (.inl 0))) =
              jB_to_A K (mkB K (FreeAlgebra.ι K (.inl false))) * q1A K ^ 0 * p1A K ^ 0 := by
            simp [jB_to_A, mkA, mkB]
          rw [this]; exact hsingle 0 0 _
        · dsimp only [Fin.mk_one]
          have : mkA K (FreeAlgebra.ι K (.inl (.inl 1))) = jB_to_A K 1 * q1A K ^ 1 * p1A K ^ 0 := by
            simp [q1A]
          rw [this]; exact hsingle 1 0 1
      · fin_cases i
        · dsimp only [Fin.zero_eta]
          have : mkA K (FreeAlgebra.ι K (.inl (.inr 0))) =
              jB_to_A K (mkB K (FreeAlgebra.ι K (.inl true))) * q1A K ^ 0 * p1A K ^ 0 := by
            simp [jB_to_A, mkA, mkB]
          rw [this]; exact hsingle 0 0 _
        · dsimp only [Fin.mk_one]
          have : mkA K (FreeAlgebra.ι K (.inl (.inr 1))) = jB_to_A K 1 * q1A K ^ 0 * p1A K ^ 1 := by
            simp [p1A]
          rw [this]; exact hsingle 0 1 1
      · have : mkA K (FreeAlgebra.ι K (.inr y)) =
            jB_to_A K (mkB K (FreeAlgebra.ι K (.inr y))) * q1A K ^ 0 * p1A K ^ 0 := by
          simp [jB_to_A, mkA, mkB]
        rw [this]; exact hsingle 0 0 _
    | add x y hx hy =>
      change mkA K (x + y) ∈ S
      rw [map_add]
      exact hadd _ _ hx hy
    | mul x y hx hy =>
      change mkA K (x * y) ∈ S
      rw [map_mul]
      exact hmul _ _ hx hy

private lemma opQ_pow_single (i : ℕ) (n : ℤ) (b : AlgB K) :
    (opQ K ^ i) (Finsupp.single n b) = Finsupp.single (n + i) b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, opQ_single]
    push_cast
    ring_nf

private lemma opP_pow_single_of_lt {j m : ℕ} (h : m < j) (b : AlgB K) :
    (opP K ^ j) (Finsupp.single (m : ℤ) b) = 0 := by
  induction j generalizing m b with
  | zero => omega
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, opP_single]
    cases m with
    | zero => simp [algB_zero_smul]
    | succ m =>
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hsub]
      exact ih (by omega) _

private lemma opP_pow_single_self (m : ℕ) (b : AlgB K) :
    (opP K ^ m) (Finsupp.single (m : ℤ) b) = Finsupp.single 0 (((Nat.factorial m : ℕ) : K) • b) := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, opP_single]
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hsub, ih]
    congr 1
    rw [smul_smul, Nat.factorial_succ]
    push_cast
    ring_nf

private lemma jA_to_ALoc_injective [CharZero K] : Function.Injective (jA_to_ALoc K) := by
  have hrho : Function.Injective ((rhoALoc K).comp (jA_to_ALoc K)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rcases algA_normal_form K a with ⟨f, rfl⟩
    suffices hf : f = 0 by simp [hf]
    have hdeg : ∀ j i, f (i, j) = 0 := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        have heval : ((rhoALoc K).comp (jA_to_ALoc K))
            (f.sum (fun ij b => jB_to_A K b * q1A K ^ ij.1 * p1A K ^ ij.2))
            (Finsupp.single (j : ℤ) 1) = 0 := by
          rw [ha]; simp
        rw [Finsupp.sum, map_sum, LinearMap.sum_apply] at heval
        have hterm : ∀ ij ∈ f.support,
            ((rhoALoc K).comp (jA_to_ALoc K)) (jB_to_A K (f ij) * q1A K ^ ij.1 * p1A K ^ ij.2)
              (Finsupp.single (j : ℤ) 1) =
            if ij.2 = j then Finsupp.single (ij.1 : ℤ) (((Nat.factorial j : ℕ) : K) • f ij) else 0 := by
          intro ij hij
          have hq : rhoALoc K (jA_to_ALoc K (q1A K)) = opQ K := by
            simp [q1A, jA_to_ALoc, rhoALoc, mkA, mkALoc]
          have hp : rhoALoc K (jA_to_ALoc K (p1A K)) = opP K := by
            simp [p1A, jA_to_ALoc, rhoALoc, mkA, mkALoc]
          simp only [AlgHom.comp_apply, map_mul, map_pow, rhoALoc_comp_jA_jB, hq, hp,
            Module.End.mul_apply]
          by_cases hlt : ij.2 < j
          · have hf0 : f ij = 0 := ih ij.2 hlt ij.1
            have hne : ij.2 ≠ j := Nat.ne_of_lt hlt
            rw [if_neg hne, hf0, map_zero, LinearMap.zero_apply]
          · by_cases heq : ij.2 = j
            · rw [heq, if_pos rfl, opP_pow_single_self, opQ_pow_single]
              simp only [zero_add, opLHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
                OneHom.coe_mk, opL_single, mul_smul_comm, mul_one]
            · have hgt : j < ij.2 := by omega
              rw [if_neg heq, opP_pow_single_of_lt K hgt]
              simp
        rw [Finset.sum_congr rfl hterm] at heval
        intro i
        have hcoeff := congrArg (fun g : LaurB K => g (i : ℤ)) heval
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply] at hcoeff
        have hsum : ∑ ij ∈ f.support,
            (if ij.2 = j then Finsupp.single (ij.1 : ℤ) (((Nat.factorial j : ℕ) : K) • f ij) else 0) (i : ℤ) =
            ((Nat.factorial j : ℕ) : K) • f (i, j) := by
          by_cases hmem : (i, j) ∈ f.support
          · rw [Finset.sum_eq_single (i, j)]
            · simp
            · intro ij _ hne
              by_cases h2 : ij.2 = j
              · have h1 : ij.1 ≠ i := by
                  intro h1; apply hne; exact Prod.ext h1 h2
                rw [if_pos h2, Finsupp.single_eq_of_ne]
                omega
              · simp [h2]
            · intro h; exact absurd hmem h
          · have hf0 : f (i, j) = 0 := Finsupp.notMem_support_iff.1 hmem
            rw [hf0, algB_smul_zero]
            apply Finset.sum_eq_zero
            intro ij hij
            by_cases h2 : ij.2 = j
            · have h1 : ij.1 ≠ i := by
                intro h1
                have heq : ij = (i, j) := Prod.ext h1 h2
                exact hmem (heq ▸ hij)
              rw [if_pos h2, Finsupp.single_eq_of_ne]
              omega
            · simp [h2]
        rw [hsum] at hcoeff
        have hfac : ((Nat.factorial j : ℕ) : K) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
        exact (smul_eq_zero.1 hcoeff).resolve_left hfac
    ext ⟨i, j⟩
    exact hdeg j i
  exact Function.Injective.of_comp hrho

end Algebras

section Sp4PartialSection

structure Sp4Partial (K R : Type*) [Field K] [Ring R] [Algebra K R] where
  z : R
  zi : R
  x0 : R
  x1 : R
  h1 : R
  e2 : R
  f2 : R
  h2 : R
  y0 : R
  y1 : R
  hzi_l : zi * z = 1
  hzi_r : z * zi = 1
  c_z_x0 : comm z x0 = 0
  c_z_x1 : comm z x1 = 0
  c_z_h1 : comm z h1 = (-2 : K) • z
  c_z_e2 : comm z e2 = 0
  c_z_f2 : comm z f2 = 0
  c_z_h2 : comm z h2 = 0
  c_z_y0 : comm z y0 = -x1
  c_z_y1 : comm z y1 = x0
  c_x0_x1 : comm x0 x1 = (2 : K) • z
  c_x0_h1 : comm x0 h1 = -x0
  c_x0_e2 : comm x0 e2 = x1
  c_x0_f2 : comm x0 f2 = 0
  c_x0_h2 : comm x0 h2 = x0
  c_x0_y0 : comm x0 y0 = h1 - h2
  c_x0_y1 : comm x0 y1 = (-2 : K) • f2
  c_x1_h1 : comm x1 h1 = -x1
  c_x1_e2 : comm x1 e2 = 0
  c_x1_f2 : comm x1 f2 = x0
  c_x1_h2 : comm x1 h2 = -x1
  c_x1_y0 : comm x1 y0 = (-2 : K) • e2
  c_x1_y1 : comm x1 y1 = h1 + h2
  c_h1_e2 : comm h1 e2 = 0
  c_h1_f2 : comm h1 f2 = 0
  c_h1_h2 : comm h1 h2 = 0
  c_h1_y0 : comm h1 y0 = -y0
  c_h1_y1 : comm h1 y1 = -y1
  c_e2_f2 : comm e2 f2 = h2
  c_e2_h2 : comm e2 h2 = (-2 : K) • e2
  c_e2_y0 : comm e2 y0 = 0
  c_e2_y1 : comm e2 y1 = y0
  c_f2_h2 : comm f2 h2 = (2 : K) • f2
  c_f2_y0 : comm f2 y0 = y1
  c_f2_y1 : comm f2 y1 = 0
  c_h2_y0 : comm h2 y0 = y0
  c_h2_y1 : comm h2 y1 = -y1

namespace Sp4Partial

variable {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R] (S : Sp4Partial K R)

-- Generators of A = A_2 ⊗ M inside R
abbrev q0 : R := S.x0
abbrev q1 : R := S.z
def p0 : R := (-(2⁻¹ : K)) • (S.x1 * S.zi)
def H : R := (2⁻¹ : K) • (1 : R) - (2⁻¹ : K) • (S.x0 * S.x1 * S.zi) + S.h2
def p1 : R := (2⁻¹ : K) • ((S.h1 - S.q0 * S.p0 - S.H) * S.zi)
def E : R := (-(4⁻¹ : K)) • (S.x1 * S.x1) + S.e2 * S.z
def F : R := (4⁻¹ : K) • (S.x0 * S.x0 * S.zi * S.zi) + S.f2 * S.zi
def U : R := S.y0 * S.z - S.x0 * S.e2 - (2⁻¹ : K) • (S.x1 * (S.h1 - S.h2))
def V : R := S.y1 + (2⁻¹ : K) • (S.x0 * (S.h1 + S.h2) * S.zi) + S.x1 * S.f2 * S.zi
def w : R := (-(2⁻¹ : K)) • comm S.y0 S.y1
def C : R :=
  (5 / 4 : K) • (1 : R) + S.x0 * S.y0 + S.x1 * S.y1 + (2⁻¹ : K) • (S.h1 * S.h1) +
  (2 : K) • (S.e2 * S.f2) - S.h2 + (2⁻¹ : K) • (S.h2 * S.h2) + (2 : K) • (S.w * S.z)

-- Polynomial cleared forms (no zi)
def Fz2 : R := (4⁻¹ : K) • (S.x0 * S.x0) + S.f2 * S.z
def Hz : R := (2⁻¹ : K) • S.z - (2⁻¹ : K) • (S.x0 * S.x1) + S.h2 * S.z
def Vz : R := S.y1 * S.z + (2⁻¹ : K) • (S.x0 * (S.h1 + S.h2)) + S.x1 * S.f2

-- Helper to turn comm a b = c into b * a = a * b - c and right-context version
private lemma swap_of_comm {a b c : R} (h : comm a b = c) : b * a = a * b - c := by
  simp only [comm] at h; rw [← h]; abel

private lemma swap_of_comm_zero {a b : R} (h : comm a b = 0) : b * a = a * b := by
  simp only [comm, sub_eq_zero] at h; exact h.symm

-- Commutators of zi with the generators
lemma c_zi_x0 : comm S.zi S.x0 = 0 := by
  rw [comm_inv_left S.hzi_l S.hzi_r, S.c_z_x0]; simp
lemma c_zi_x1 : comm S.zi S.x1 = 0 := by
  rw [comm_inv_left S.hzi_l S.hzi_r, S.c_z_x1]; simp
lemma c_zi_h1 : comm S.zi S.h1 = (2 : K) • S.zi := by
  rw [comm_inv_left S.hzi_l S.hzi_r, S.c_z_h1]
  simp only [mul_smul_comm, smul_mul_assoc, neg_smul, mul_neg, neg_mul, neg_neg, ← mul_assoc, S.hzi_l, one_mul]
lemma c_zi_e2 : comm S.zi S.e2 = 0 := by
  rw [comm_inv_left S.hzi_l S.hzi_r, S.c_z_e2]; simp
lemma c_zi_f2 : comm S.zi S.f2 = 0 := by
  rw [comm_inv_left S.hzi_l S.hzi_r, S.c_z_f2]; simp
lemma c_zi_h2 : comm S.zi S.h2 = 0 := by
  rw [comm_inv_left S.hzi_l S.hzi_r, S.c_z_h2]; simp
lemma c_zi_y0 : comm S.zi S.y0 = S.x1 * S.zi * S.zi := by
  rw [comm_inv_left S.hzi_l S.hzi_r, S.c_z_y0]
  have h := swap_of_comm_zero S.c_zi_x1
  simp only [mul_neg, neg_mul, neg_neg, ← h]
lemma c_zi_y1 : comm S.zi S.y1 = -(S.x0 * S.zi * S.zi) := by
  rw [comm_inv_left S.hzi_l S.hzi_r, S.c_z_y1]
  have h := swap_of_comm_zero S.c_zi_x0
  simp only [← h]

-- Cleared form identities
lemma F_mul_z_z : S.F * S.z * S.z = S.Fz2 := by
  simp only [F, Fz2, add_mul, smul_mul_assoc, mul_assoc, S.hzi_l, mul_ctx S.hzi_l, mul_one, one_mul]

lemma H_mul_z : S.H * S.z = S.Hz := by
  simp only [H, Hz, add_mul, sub_mul, smul_mul_assoc, one_mul, mul_assoc, S.hzi_l, mul_one]

lemma V_mul_z : S.V * S.z = S.Vz := by
  simp only [V, Vz, add_mul, smul_mul_assoc, mul_assoc, S.hzi_l, mul_one]

-- Swap rules in canonical order: z < x0 < x1 < h1 < e2 < f2 < h2 < y0 < y1
lemma m_x0_z : S.x0 * S.z = S.z * S.x0 := swap_of_comm_zero S.c_z_x0
lemma m_x1_z : S.x1 * S.z = S.z * S.x1 := swap_of_comm_zero S.c_z_x1
lemma m_h1_z : S.h1 * S.z = S.z * S.h1 + (2 : K) • S.z := by
  have := swap_of_comm S.c_z_h1; rw [this, neg_smul, sub_neg_eq_add]
lemma m_e2_z : S.e2 * S.z = S.z * S.e2 := swap_of_comm_zero S.c_z_e2
lemma m_f2_z : S.f2 * S.z = S.z * S.f2 := swap_of_comm_zero S.c_z_f2
lemma m_h2_z : S.h2 * S.z = S.z * S.h2 := swap_of_comm_zero S.c_z_h2
lemma m_y0_z : S.y0 * S.z = S.z * S.y0 + S.x1 := by
  have := swap_of_comm S.c_z_y0; rw [this, sub_neg_eq_add]
lemma m_y1_z : S.y1 * S.z = S.z * S.y1 - S.x0 := swap_of_comm S.c_z_y1

lemma m_x1_x0 : S.x1 * S.x0 = S.x0 * S.x1 - (2 : K) • S.z := swap_of_comm S.c_x0_x1
lemma m_h1_x0 : S.h1 * S.x0 = S.x0 * S.h1 + S.x0 := by
  have := swap_of_comm S.c_x0_h1; rw [this, sub_neg_eq_add]
lemma m_e2_x0 : S.e2 * S.x0 = S.x0 * S.e2 - S.x1 := swap_of_comm S.c_x0_e2
lemma m_f2_x0 : S.f2 * S.x0 = S.x0 * S.f2 := swap_of_comm_zero S.c_x0_f2
lemma m_h2_x0 : S.h2 * S.x0 = S.x0 * S.h2 - S.x0 := swap_of_comm S.c_x0_h2
lemma m_y0_x0 : S.y0 * S.x0 = S.x0 * S.y0 - S.h1 + S.h2 := by
  have := swap_of_comm S.c_x0_y0; rw [this]; abel
lemma m_y1_x0 : S.y1 * S.x0 = S.x0 * S.y1 + (2 : K) • S.f2 := by
  have := swap_of_comm S.c_x0_y1; rw [this, neg_smul, sub_neg_eq_add]

lemma m_h1_x1 : S.h1 * S.x1 = S.x1 * S.h1 + S.x1 := by
  have := swap_of_comm S.c_x1_h1; rw [this, sub_neg_eq_add]
lemma m_e2_x1 : S.e2 * S.x1 = S.x1 * S.e2 := swap_of_comm_zero S.c_x1_e2
lemma m_f2_x1 : S.f2 * S.x1 = S.x1 * S.f2 - S.x0 := swap_of_comm S.c_x1_f2
lemma m_h2_x1 : S.h2 * S.x1 = S.x1 * S.h2 + S.x1 := by
  have := swap_of_comm S.c_x1_h2; rw [this, sub_neg_eq_add]
lemma m_y0_x1 : S.y0 * S.x1 = S.x1 * S.y0 + (2 : K) • S.e2 := by
  have := swap_of_comm S.c_x1_y0; rw [this, neg_smul, sub_neg_eq_add]
lemma m_y1_x1 : S.y1 * S.x1 = S.x1 * S.y1 - S.h1 - S.h2 := by
  have := swap_of_comm S.c_x1_y1; rw [this]; abel

lemma m_e2_h1 : S.e2 * S.h1 = S.h1 * S.e2 := swap_of_comm_zero S.c_h1_e2
lemma m_f2_h1 : S.f2 * S.h1 = S.h1 * S.f2 := swap_of_comm_zero S.c_h1_f2
lemma m_h2_h1 : S.h2 * S.h1 = S.h1 * S.h2 := swap_of_comm_zero S.c_h1_h2
lemma m_y0_h1 : S.y0 * S.h1 = S.h1 * S.y0 + S.y0 := by
  have := swap_of_comm S.c_h1_y0; rw [this, sub_neg_eq_add]
lemma m_y1_h1 : S.y1 * S.h1 = S.h1 * S.y1 + S.y1 := by
  have := swap_of_comm S.c_h1_y1; rw [this, sub_neg_eq_add]

lemma m_f2_e2 : S.f2 * S.e2 = S.e2 * S.f2 - S.h2 := swap_of_comm S.c_e2_f2
lemma m_h2_e2 : S.h2 * S.e2 = S.e2 * S.h2 + (2 : K) • S.e2 := by
  have := swap_of_comm S.c_e2_h2; rw [this, neg_smul, sub_neg_eq_add]
lemma m_y0_e2 : S.y0 * S.e2 = S.e2 * S.y0 := swap_of_comm_zero S.c_e2_y0
lemma m_y1_e2 : S.y1 * S.e2 = S.e2 * S.y1 - S.y0 := swap_of_comm S.c_e2_y1

lemma m_h2_f2 : S.h2 * S.f2 = S.f2 * S.h2 - (2 : K) • S.f2 := swap_of_comm S.c_f2_h2
lemma m_y0_f2 : S.y0 * S.f2 = S.f2 * S.y0 - S.y1 := swap_of_comm S.c_f2_y0
lemma m_y1_f2 : S.y1 * S.f2 = S.f2 * S.y1 := swap_of_comm_zero S.c_f2_y1

lemma m_y0_h2 : S.y0 * S.h2 = S.h2 * S.y0 - S.y0 := swap_of_comm S.c_h2_y0
lemma m_y1_h2 : S.y1 * S.h2 = S.h2 * S.y1 + S.y1 := by
  have := swap_of_comm S.c_h2_y1; rw [this, sub_neg_eq_add]

lemma c_y0_y1 : comm S.y0 S.y1 = (-2 : K) • S.w := by
  simp only [w, smul_smul]; norm_num

lemma m_y1_y0 : S.y1 * S.y0 = S.y0 * S.y1 + (2 : K) • S.w := by
  have := swap_of_comm S.c_y0_y1; rw [this, neg_smul, sub_neg_eq_add]

-- Commutators of w with the first 7 generators (all by Jacobi!)
lemma c_z_w : comm S.z S.w = S.h1 := by
  simp only [w, comm_smul_right, comm_neg_right, comm_jacobi, S.c_z_y0, S.c_z_y1, comm_neg_left,
    S.c_x1_y1, comm_skew S.y0 S.x0, S.c_x0_y0]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma c_x0_w : comm S.x0 S.w = -S.y1 := by
  simp only [w, comm_smul_right, comm_neg_right, comm_jacobi, S.c_x0_y0, S.c_x0_y1, comm_sub_left,
    S.c_h1_y1, S.c_h2_y1, comm_smul_right, comm_neg_right, comm_skew S.y0 S.f2, S.c_f2_y0]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma c_x1_w : comm S.x1 S.w = S.y0 := by
  simp only [w, comm_smul_right, comm_neg_right, comm_jacobi, S.c_x1_y0, S.c_x1_y1, comm_smul_left, comm_neg_left,
    S.c_e2_y1, comm_add_right, comm_skew S.y0 S.h1, S.c_h1_y0, comm_skew S.y0 S.h2, S.c_h2_y0]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma c_h1_w : comm S.h1 S.w = (-2 : K) • S.w := by
  conv_lhs => rw [w]
  rw [comm_smul_right, comm_jacobi, S.c_h1_y0, S.c_h1_y1, comm_neg_left, comm_neg_right, S.c_y0_y1]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma c_e2_w : comm S.e2 S.w = 0 := by
  simp only [w, comm_smul_right, comm_neg_right, comm_jacobi, S.c_e2_y0, S.c_e2_y1, comm_zero_left, comm_self]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma c_f2_w : comm S.f2 S.w = 0 := by
  simp only [w, comm_smul_right, comm_neg_right, comm_jacobi, S.c_f2_y0, S.c_f2_y1, comm_zero_right, comm_self]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma c_h2_w : comm S.h2 S.w = 0 := by
  simp only [w, comm_smul_right, comm_neg_right, comm_jacobi, S.c_h2_y0, S.c_h2_y1, comm_neg_right]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma m_w_z : S.w * S.z = S.z * S.w - S.h1 := swap_of_comm S.c_z_w

-- Commutators with z (hence zi)
lemma comm_z_q0 : comm S.z S.q0 = 0 := S.c_z_x0
lemma comm_z_p0 : comm S.z S.p0 = 0 := by
  simp only [p0, comm_smul_right, comm_neg_right, comm_mul_right, S.c_z_x1, comm_inv_right S.hzi_l S.hzi_r,
    comm_self, mul_zero, zero_mul, neg_zero, add_zero, smul_zero]
lemma comm_z_E : comm S.z S.E = 0 := by
  simp only [E, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, S.c_z_x1, S.c_z_e2, comm_self]
  simp
lemma comm_z_Fz2 : comm S.z S.Fz2 = 0 := by
  simp only [Fz2, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, S.c_z_x0, S.c_z_f2, comm_self]
  simp
lemma comm_z_F : comm S.z S.F = 0 := by
  apply eq_of_mul_right_unit S.hzi_r
  apply eq_of_mul_right_unit S.hzi_r
  have h1 : comm S.z S.F * S.z * S.z = comm S.z (S.F * S.z * S.z) := by
    simp only [comm_mul_right, comm_self, mul_zero, zero_add]
  rw [h1, S.F_mul_z_z, S.comm_z_Fz2, zero_mul, zero_mul]
lemma comm_z_Hz : comm S.z S.Hz = 0 := by
  simp only [Hz, comm_add_right, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right,
    S.c_z_x0, S.c_z_x1, S.c_z_h2, comm_self]
  simp
lemma comm_z_H : comm S.z S.H = 0 := by
  apply eq_of_mul_right_unit S.hzi_r
  have h1 : comm S.z S.H * S.z = comm S.z (S.H * S.z) := by
    simp only [comm_mul_right, comm_self, mul_zero, zero_add]
  rw [h1, S.H_mul_z, S.comm_z_Hz, zero_mul]
lemma comm_z_U : comm S.z S.U = 0 := by
  simp only [U, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right, comm_self,
    S.c_z_y0, S.c_z_x0, S.c_z_e2, S.c_z_x1, S.c_z_h1, S.c_z_h2]
  simp only [mul_zero, zero_mul, zero_add, add_zero, sub_zero, neg_mul, mul_smul_comm,
    smul_neg, smul_smul, ← S.m_x1_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma comm_z_Vz : comm S.z S.Vz = 0 := by
  simp only [Vz, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, comm_self,
    S.c_z_y1, S.c_z_x0, S.c_z_h1, S.c_z_h2, S.c_z_x1, S.c_z_f2]
  simp only [mul_zero, zero_mul, zero_add, add_zero, mul_smul_comm, smul_smul, ← S.m_x0_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma comm_z_V : comm S.z S.V = 0 := by
  apply eq_of_mul_right_unit S.hzi_r
  have h1 : comm S.z S.V * S.z = comm S.z (S.V * S.z) := by
    simp only [comm_mul_right, comm_self, mul_zero, zero_add]
  rw [h1, S.V_mul_z, S.comm_z_Vz, zero_mul]

-- Commutators with q0, p0, H, E, F
lemma comm_p0_q0 : comm S.p0 S.q0 = 1 := by
  apply eq_of_mul_right_unit S.hzi_r
  simp only [p0, q0, comm_smul_left, comm_neg_left, comm_mul_left, comm_skew S.x1 S.x0, S.c_x0_x1,
    S.c_zi_x0, mul_zero, zero_add, smul_mul_assoc, neg_mul, mul_assoc, S.hzi_l, mul_one, one_mul]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_x0_Hz : comm S.x0 S.Hz = 0 := by
  simp only [Hz, comm_add_right, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right,
    S.c_x0_x1, comm_self, S.c_x0_h2, S.c_z_x0, comm_skew S.x0 S.z]
  simp only [neg_zero, mul_zero, zero_mul, zero_add, add_zero, smul_zero, sub_zero,
    mul_smul_comm, smul_smul, S.m_x0_z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_x1_Hz : comm S.x1 S.Hz = 0 := by
  simp only [Hz, comm_add_right, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right,
    comm_skew S.x1 S.x0, S.c_x0_x1, comm_self, S.c_x1_h2, comm_skew S.x1 S.z, S.c_z_x1]
  simp only [neg_zero, mul_zero, zero_mul, zero_add, add_zero, smul_zero, sub_zero,
    mul_smul_comm, smul_mul_assoc, smul_smul, neg_smul, S.m_x1_z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_q0_H : comm S.q0 S.H = 0 := by
  apply eq_of_mul_right_unit S.hzi_r
  have h1 : comm S.q0 S.H * S.z = comm S.q0 (S.H * S.z) := by
    simp only [comm_mul_right, q0, comm_skew S.x0 S.z, S.c_z_x0, neg_zero, mul_zero, zero_add]
  rw [h1, S.H_mul_z, q0, S.comm_x0_Hz, zero_mul]

lemma comm_p0_H : comm S.p0 S.H = 0 := by
  have hziH : comm S.zi S.H = 0 := by
    rw [comm_inv_left S.hzi_l S.hzi_r, S.comm_z_H]; simp
  have hx1H : comm S.x1 S.H = 0 := by
    apply eq_of_mul_right_unit S.hzi_r
    have h1 : comm S.x1 S.H * S.z = comm S.x1 (S.H * S.z) := by
      simp only [comm_mul_right, comm_skew S.x1 S.z, S.c_z_x1, neg_zero, mul_zero, zero_add]
    rw [h1, S.H_mul_z, S.comm_x1_Hz, zero_mul]
  simp only [p0, comm_smul_left, comm_neg_left, comm_mul_left, hx1H, hziH, mul_zero, zero_mul, add_zero, smul_zero]

lemma comm_h1_q0 : comm S.h1 S.q0 = S.q0 := by
  rw [q0, comm_skew, S.c_x0_h1, neg_neg]

lemma comm_h1_p0 : comm S.h1 S.p0 = -S.p0 := by
  simp only [p0, comm_smul_right, comm_neg_right, comm_mul_right, comm_skew S.h1 S.x1, S.c_x1_h1,
    comm_skew S.h1 S.zi, S.c_zi_h1, neg_neg, mul_smul_comm, smul_mul_assoc, neg_smul]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_p1_q0 : comm S.p1 S.q0 = 0 := by
  have h1 : comm (S.h1 - S.q0 * S.p0 - S.H) S.q0 = 0 := by
    simp only [comm_sub_left, comm_mul_left, S.comm_h1_q0, S.comm_p0_q0, comm_self,
      comm_skew S.H S.q0, S.comm_q0_H, mul_one, zero_mul, add_zero, neg_zero, sub_self, sub_zero]
  simp only [p1, comm_smul_left, comm_neg_left, comm_mul_left, h1, q0, S.c_zi_x0, mul_zero, zero_mul, add_zero, smul_zero]

lemma comm_p1_p0 : comm S.p1 S.p0 = 0 := by
  have hzip0 : comm S.zi S.p0 = 0 := by
    rw [comm_inv_left S.hzi_l S.hzi_r, S.comm_z_p0]; simp
  have h1 : comm (S.h1 - S.q0 * S.p0 - S.H) S.p0 = 0 := by
    simp only [comm_sub_left, comm_mul_left, S.comm_h1_p0, comm_self, comm_skew S.q0 S.p0,
      S.comm_p0_q0, comm_skew S.H S.p0, S.comm_p0_H, mul_zero, zero_add, neg_mul, one_mul,
      neg_zero, sub_neg_eq_add, neg_add_cancel, sub_zero]
  simp only [p1, comm_smul_left, comm_neg_left, comm_mul_left, h1, hzip0, mul_zero, zero_mul, add_zero, smul_zero]

lemma comm_p1_q1 : comm S.p1 S.q1 = 1 := by
  have h1 : comm (S.h1 - S.q0 * S.p0 - S.H) S.z = (2 : K) • S.z := by
    simp only [comm_sub_left, comm_mul_left, comm_skew S.h1 S.z, S.c_z_h1,
      comm_skew S.q0 S.z, S.comm_z_q0, comm_skew S.p0 S.z, S.comm_z_p0,
      comm_skew S.H S.z, S.comm_z_H, neg_smul, neg_neg, neg_zero, mul_zero, zero_mul,
      add_zero, sub_zero]
  have hziz : comm S.zi S.z = 0 := by simp only [comm, S.hzi_l, S.hzi_r, sub_self]
  simp only [p1, q1, comm_smul_left, comm_neg_left, comm_mul_left, h1, hziz, mul_zero, zero_add,
    smul_mul_assoc, S.hzi_r, smul_smul]
  norm_num

-- Helper: if X commutes with q0, p0, z and [h1, X] = [H, X], then [p1, X] = 0!
lemma comm_p1_of_comm {X : R} (hq0 : comm S.q0 X = 0) (hp0 : comm S.p0 X = 0)
    (hz : comm S.z X = 0) (hh : comm S.h1 X = comm S.H X) : comm S.p1 X = 0 := by
  have hzi : comm S.zi X = 0 := by rw [comm_inv_left S.hzi_l S.hzi_r, hz]; simp
  have h1 : comm (S.h1 - S.q0 * S.p0 - S.H) X = 0 := by
    simp only [comm_sub_left, comm_mul_left, hq0, hp0, mul_zero, zero_mul, add_zero, sub_zero, hh, sub_self]
  simp only [p1, comm_smul_left, comm_neg_left, comm_mul_left, h1, hzi, mul_zero, zero_mul, add_zero, smul_zero]

-- E, F, H commutators with q0, p0, h1, and sl_2 relations
lemma comm_x0_E : comm S.x0 S.E = 0 := by
  simp only [E, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, S.c_x0_x1, S.c_x0_e2,
    comm_skew S.x0 S.z, S.c_z_x0, neg_zero, mul_zero, zero_add, mul_smul_comm, smul_mul_assoc,
    S.m_x1_z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_x1_E : comm S.x1 S.E = 0 := by
  simp only [E, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, comm_self, S.c_x1_e2,
    comm_skew S.x1 S.z, S.c_z_x1]
  simp

lemma comm_q0_E : comm S.q0 S.E = 0 := S.comm_x0_E

lemma comm_p0_E : comm S.p0 S.E = 0 := by
  have hziE : comm S.zi S.E = 0 := by rw [comm_inv_left S.hzi_l S.hzi_r, S.comm_z_E]; simp
  simp only [p0, comm_smul_left, comm_neg_left, comm_mul_left, S.comm_x1_E, hziE, mul_zero, zero_mul, add_zero, smul_zero]

lemma comm_x0_Fz2 : comm S.x0 S.Fz2 = 0 := by
  simp only [Fz2, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, comm_self, S.c_x0_f2,
    comm_skew S.x0 S.z, S.c_z_x0]
  simp

lemma comm_x1_Fz2 : comm S.x1 S.Fz2 = 0 := by
  simp only [Fz2, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, comm_skew S.x1 S.x0,
    S.c_x0_x1, S.c_x1_f2, comm_skew S.x1 S.z, S.c_z_x1, neg_zero, mul_zero, zero_add,
    mul_smul_comm, smul_mul_assoc, neg_smul, S.m_x0_z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_q0_F : comm S.q0 S.F = 0 := by
  apply eq_of_mul_right_unit S.hzi_r
  apply eq_of_mul_right_unit S.hzi_r
  have h1 : comm S.q0 S.F * S.z * S.z = comm S.q0 (S.F * S.z * S.z) := by
    simp only [comm_mul_right, q0, comm_skew S.x0 S.z, S.c_z_x0, neg_zero, mul_zero, zero_add]
  rw [h1, S.F_mul_z_z, q0, S.comm_x0_Fz2, zero_mul, zero_mul]

lemma comm_p0_F : comm S.p0 S.F = 0 := by
  have hziF : comm S.zi S.F = 0 := by rw [comm_inv_left S.hzi_l S.hzi_r, S.comm_z_F]; simp
  have hx1F : comm S.x1 S.F = 0 := by
    apply eq_of_mul_right_unit S.hzi_r
    apply eq_of_mul_right_unit S.hzi_r
    have h1 : comm S.x1 S.F * S.z * S.z = comm S.x1 (S.F * S.z * S.z) := by
      simp only [comm_mul_right, comm_skew S.x1 S.z, S.c_z_x1, neg_zero, mul_zero, zero_add]
    rw [h1, S.F_mul_z_z, S.comm_x1_Fz2, zero_mul, zero_mul]
  simp only [p0, comm_smul_left, comm_neg_left, comm_mul_left, hx1F, hziF, mul_zero, zero_mul, add_zero, smul_zero]

lemma comm_h1_E : comm S.h1 S.E = (2 : K) • S.E := by
  simp only [E, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, comm_skew S.h1 S.x1, S.c_x1_h1,
    S.c_h1_e2, comm_skew S.h1 S.z, S.c_z_h1, neg_neg, neg_smul, zero_mul, add_zero,
    mul_smul_comm, smul_mul_assoc]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_h1_F : comm S.h1 S.F = (-2 : K) • S.F := by
  apply eq_of_mul_right_unit S.hzi_r
  apply eq_of_mul_right_unit S.hzi_r
  have h1 : comm S.h1 (S.F * S.z * S.z) = comm S.h1 S.F * S.z * S.z + (4 : K) • (S.F * S.z * S.z) := by
    have hzF : S.z * S.F = S.F * S.z := mul_comm_of_comm_zero S.comm_z_F
    have hzcF : S.z * comm S.h1 S.F = comm S.h1 S.F * S.z := by
      apply mul_comm_of_comm_zero
      rw [comm_jacobi, S.c_z_h1, S.comm_z_F, comm_smul_left, S.comm_z_F, smul_zero, comm_zero_right, add_zero]
    simp only [comm_mul_right, comm_skew S.h1 S.z, S.c_z_h1, neg_smul, neg_neg,
      mul_smul_comm, smul_mul_assoc, mul_assoc, add_mul, mul_add, hzF, mul_ctx hzF, hzcF, mul_ctx hzcF]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  have h2 : comm S.h1 S.Fz2 = (2 : K) • S.Fz2 := by
    simp only [Fz2, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, comm_skew S.h1 S.x0,
      S.c_x0_h1, S.c_h1_f2, comm_skew S.h1 S.z, S.c_z_h1, neg_neg, neg_smul, zero_mul, add_zero,
      mul_smul_comm, smul_mul_assoc]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  rw [S.F_mul_z_z] at h1
  rw [h2] at h1
  rw [smul_mul_assoc, smul_mul_assoc, S.F_mul_z_z]
  have h3 : comm S.h1 S.F * S.z * S.z = (-2 : K) • S.Fz2 := by
    calc comm S.h1 S.F * S.z * S.z
        = (comm S.h1 S.F * S.z * S.z + (4 : K) • S.Fz2) - (4 : K) • S.Fz2 := by abel
      _ = (2 : K) • S.Fz2 - (4 : K) • S.Fz2 := by rw [← h1]
      _ = (-2 : K) • S.Fz2 := by 
        apply eq_of_sixteen_smul K
        simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
        try norm_num
        all_goals module
  exact h3

lemma comm_h1_H : comm S.h1 S.H = 0 := by
  apply eq_of_mul_right_unit S.hzi_r
  have h1 : comm S.h1 (S.H * S.z) = comm S.h1 S.H * S.z + (2 : K) • (S.H * S.z) := by
    simp only [comm_mul_right, comm_skew S.h1 S.z, S.c_z_h1, neg_smul, neg_neg,
      mul_smul_comm, smul_mul_assoc]
    abel
  have h2 : comm S.h1 S.Hz = (2 : K) • S.Hz := by
    simp only [Hz, comm_add_right, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right,
      comm_skew S.h1 S.z, S.c_z_h1, comm_skew S.h1 S.x0, S.c_x0_h1, comm_skew S.h1 S.x1, S.c_x1_h1,
      S.c_h1_h2, neg_neg, neg_smul, zero_mul, add_zero, mul_smul_comm, smul_mul_assoc]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  rw [S.H_mul_z, h2] at h1
  rw [zero_mul]
  calc comm S.h1 S.H * S.z
      = (comm S.h1 S.H * S.z + (2 : K) • S.Hz) - (2 : K) • S.Hz := by abel
    _ = (2 : K) • S.Hz - (2 : K) • S.Hz := by rw [← h1]
    _ = 0 := sub_self _

lemma comm_H_E : comm S.H S.E = (2 : K) • S.E := by
  -- Use comm h2 E = 2 E since x0, x1, zi commute with E!
  have hziE : comm S.zi S.E = 0 := by rw [comm_inv_left S.hzi_l S.hzi_r, S.comm_z_E]; simp
  have h1 : comm (S.x0 * S.x1 * S.zi) S.E = 0 := by
    simp only [comm_mul_left, S.comm_x0_E, S.comm_x1_E, hziE, mul_zero, zero_mul, add_zero]
  have h2 : comm S.h2 S.E = (2 : K) • S.E := by
    simp only [E, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, comm_skew S.h2 S.x1, S.c_x1_h2,
      comm_skew S.h2 S.e2, S.c_e2_h2, comm_skew S.h2 S.z, S.c_z_h2, neg_neg, neg_smul, neg_zero,
      mul_zero, zero_add, smul_mul_assoc, mul_smul_comm]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  simp only [H, comm_add_left, comm_sub_left, comm_smul_left, comm_neg_left, comm_one_left, h1, h2,
    smul_zero, sub_zero, zero_add]

lemma comm_H_F : comm S.H S.F = (-2 : K) • S.F := by
  have hziF : comm S.zi S.F = 0 := by rw [comm_inv_left S.hzi_l S.hzi_r, S.comm_z_F]; simp
  have hx1F : comm S.x1 S.F = 0 := by
    apply eq_of_mul_right_unit S.hzi_r
    apply eq_of_mul_right_unit S.hzi_r
    have h1 : comm S.x1 S.F * S.z * S.z = comm S.x1 (S.F * S.z * S.z) := by
      simp only [comm_mul_right, comm_skew S.x1 S.z, S.c_z_x1, neg_zero, mul_zero, zero_add]
    rw [h1, S.F_mul_z_z, S.comm_x1_Fz2, zero_mul, zero_mul]
  have h1 : comm (S.x0 * S.x1 * S.zi) S.F = 0 := by
    simp only [comm_mul_left, S.comm_q0_F, hx1F, hziF, mul_zero, zero_mul, add_zero]
  have h2 : comm S.h2 S.F = (-2 : K) • S.F := by
    apply eq_of_mul_right_unit S.hzi_r
    apply eq_of_mul_right_unit S.hzi_r
    have hm : comm S.h2 S.F * S.z * S.z = comm S.h2 (S.F * S.z * S.z) := by
      simp only [comm_mul_right, comm_skew S.h2 S.z, S.c_z_h2, neg_zero, mul_zero, zero_add]
    rw [hm, smul_mul_assoc, smul_mul_assoc, S.F_mul_z_z]
    simp only [Fz2, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, comm_skew S.h2 S.x0,
      S.c_x0_h2, comm_skew S.h2 S.f2, S.c_f2_h2, comm_skew S.h2 S.z, S.c_z_h2, neg_zero,
      mul_zero, zero_add, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  simp only [H, comm_add_left, comm_sub_left, comm_smul_left, comm_neg_left, comm_one_left, h1, h2,
    smul_zero, sub_zero, zero_add]

lemma comm_E_F : comm S.E S.F = S.H := by
  apply eq_of_mul_right_unit S.hzi_r
  apply eq_of_mul_right_unit S.hzi_r
  have hm : comm S.E S.F * S.z * S.z = comm S.E (S.F * S.z * S.z) := by
    simp only [comm_mul_right, comm_skew S.E S.z, S.comm_z_E, neg_zero, mul_zero, zero_add]
  rw [hm, S.F_mul_z_z, S.H_mul_z]
  -- Compute comm E Fz2 directly!
  have h_e2_x0 : comm S.e2 (S.x0 * S.x0) = -(S.x0 * S.x1 + S.x1 * S.x0) := by
    simp only [comm_mul_right, comm_skew S.e2 S.x0, S.c_x0_e2]; noncomm_ring
  have h_x1_x0sq : comm (S.x1 * S.x1) (S.x0 * S.x0) = (-8 : K) • (S.x0 * S.x1 * S.z) + (8 : K) • (S.z * S.z) := by
    have c1 : comm S.x1 (S.x0 * S.x0) = (-4 : K) • (S.x0 * S.z) := by
      simp only [comm_mul_right, comm_skew S.x1 S.x0, S.c_x0_x1, neg_smul, mul_smul_comm,
        smul_mul_assoc, S.m_x0_z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
      apply eq_of_sixteen_smul K
      simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
      try norm_num
      all_goals module
    simp only [comm_mul_left, c1, mul_smul_comm, smul_mul_assoc,  S.m_x1_x0,
      sub_mul, mul_sub, S.m_x0_z, S.m_x1_z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  have h_x1_f2 : comm (S.x1 * S.x1) S.f2 = (2 : K) • (S.x0 * S.x1) - (2 : K) • S.z := by
    simp only [comm_mul_left, S.c_x1_f2, S.m_x1_x0, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  simp only [E, Fz2, comm_add_left, comm_add_right, comm_smul_left, comm_smul_right]
  rw [h_x1_x0sq]
  simp only [comm_mul_left, comm_mul_right, S.c_x1_f2, comm_skew S.e2 S.x0, S.c_x0_e2, S.c_e2_f2,
    comm_skew S.x1 S.z, S.c_z_x1, comm_skew S.e2 S.z, S.c_z_e2, S.c_z_x0, S.c_z_f2, comm_self]
  simp only [neg_zero, mul_zero, zero_mul, add_zero, zero_add, smul_zero, Hz,
    add_mul, sub_mul, mul_add, mul_sub, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm,
    smul_smul,  S.m_x1_x0, S.m_x0_z, S.m_x1_z, S.m_h2_z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_p1_E : comm S.p1 S.E = 0 :=
  S.comm_p1_of_comm S.comm_q0_E S.comm_p0_E S.comm_z_E (by rw [S.comm_h1_E, S.comm_H_E])

lemma comm_p1_F : comm S.p1 S.F = 0 :=
  S.comm_p1_of_comm S.comm_q0_F S.comm_p0_F S.comm_z_F (by rw [S.comm_h1_F, S.comm_H_F])

lemma comm_p1_H : comm S.p1 S.H = 0 :=
  S.comm_p1_of_comm S.comm_q0_H S.comm_p0_H S.comm_z_H (by rw [S.comm_h1_H, comm_self])

-- U commutators
lemma comm_x0_U : comm S.x0 S.U = 0 := by
  simp only [U, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right, S.c_x0_y0,
    comm_skew S.x0 S.z, S.c_z_x0, comm_self, S.c_x0_e2, S.c_x0_x1, S.c_x0_h1, S.c_x0_h2]
  simp only [neg_zero, mul_zero, zero_mul, zero_add, add_zero, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_h2_z, S.m_x1_x0, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_x1_U : comm S.x1 S.U = 0 := by
  simp only [U, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right, S.c_x1_y0,
    comm_skew S.x1 S.z, S.c_z_x1, comm_skew S.x1 S.x0, S.c_x0_x1, S.c_x1_e2,
    comm_self, S.c_x1_h1, S.c_x1_h2]
  simp only [neg_zero, mul_zero, zero_mul, zero_add, add_zero, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, S.m_e2_z, S.m_x1_z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_q0_U : comm S.q0 S.U = 0 := S.comm_x0_U

lemma comm_p0_U : comm S.p0 S.U = 0 := by
  have hziU : comm S.zi S.U = 0 := by rw [comm_inv_left S.hzi_l S.hzi_r, S.comm_z_U]; simp
  simp only [p0, comm_smul_left, comm_neg_left, comm_mul_left, S.comm_x1_U, hziU, mul_zero, zero_mul, add_zero, smul_zero]

lemma comm_h1_U : comm S.h1 S.U = S.U := by
  simp only [U, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right, S.c_h1_y0,
    comm_skew S.h1 S.z, S.c_z_h1, comm_skew S.h1 S.x0, S.c_x0_h1, S.c_h1_e2,
    comm_skew S.h1 S.x1, S.c_x1_h1, comm_self, S.c_h1_h2]
  simp only [neg_neg, neg_smul, mul_zero, zero_mul, zero_add, add_zero, sub_zero,
    mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_H_U : comm S.H S.U = S.U := by
  have hziU : comm S.zi S.U = 0 := by rw [comm_inv_left S.hzi_l S.hzi_r, S.comm_z_U]; simp
  have h1 : comm (S.x0 * S.x1 * S.zi) S.U = 0 := by
    simp only [comm_mul_left, S.comm_x0_U, S.comm_x1_U, hziU, mul_zero, zero_mul, add_zero]
  have h2 : comm S.h2 S.U = S.U := by
    simp only [U, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right, S.c_h2_y0,
      comm_skew S.h2 S.z, S.c_z_h2, comm_skew S.h2 S.x0, S.c_x0_h2, comm_skew S.h2 S.e2, S.c_e2_h2,
      comm_skew S.h2 S.x1, S.c_x1_h2, comm_skew S.h2 S.h1, S.c_h1_h2, comm_self]
    simp only [neg_zero, neg_neg, neg_smul, mul_zero, zero_mul, zero_add, add_zero, sub_zero,
      mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  simp only [H, comm_add_left, comm_sub_left, comm_smul_left, comm_neg_left, comm_one_left, h1, h2,
    smul_zero, sub_zero, zero_add]

lemma comm_p1_U : comm S.p1 S.U = 0 :=
  S.comm_p1_of_comm S.comm_q0_U S.comm_p0_U S.comm_z_U (by rw [S.comm_h1_U, S.comm_H_U])

lemma comm_E_U : comm S.E S.U = 0 := by
  have hx1sqU : comm (S.x1 * S.x1) S.U = 0 := by
    simp only [comm_mul_left, S.comm_x1_U, mul_zero, zero_mul, add_zero]
  have he2U : comm S.e2 S.U = 0 := by
    simp only [U, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right, S.c_e2_y0,
      comm_skew S.e2 S.z, S.c_z_e2, comm_skew S.e2 S.x0, S.c_x0_e2, comm_self,
      comm_skew S.e2 S.x1, S.c_x1_e2, comm_skew S.e2 S.h1, S.c_h1_e2, S.c_e2_h2]
    simp only [neg_zero, mul_zero, zero_mul, zero_add, add_zero, sub_zero, neg_mul,
      mul_smul_comm, smul_mul_assoc, neg_smul, S.m_e2_x1, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  simp only [E, comm_add_left, comm_smul_left, comm_neg_left, comm_mul_left, hx1sqU, he2U, S.comm_z_U,
    mul_zero, zero_mul, add_zero, smul_zero]

lemma comm_F_U : comm S.F S.U = S.V := by
  apply eq_of_mul_right_unit S.hzi_r
  apply eq_of_mul_right_unit S.hzi_r
  have hm : comm S.F S.U * S.z * S.z = comm (S.F * S.z * S.z) S.U := by
    simp only [comm_mul_left, S.comm_z_U, mul_zero, add_zero, zero_add]
  rw [hm, S.F_mul_z_z, S.V_mul_z]
  have hx0sqU : comm (S.x0 * S.x0) S.U = 0 := by
    simp only [comm_mul_left, S.comm_x0_U, mul_zero, zero_mul, add_zero]
  have hf2U : comm S.f2 S.U = S.Vz := by
    simp only [U, Vz, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right, S.c_f2_y0,
      comm_skew S.f2 S.z, S.c_z_f2, comm_skew S.f2 S.x0, S.c_x0_f2, comm_skew S.f2 S.e2, S.c_e2_f2,
      comm_skew S.f2 S.x1, S.c_x1_f2, comm_skew S.f2 S.h1, S.c_h1_f2, S.c_f2_h2]
    simp only [neg_zero, mul_zero, zero_mul, zero_add, add_zero, sub_zero, neg_mul, mul_neg,
      mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, S.m_f2_x1, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  simp only [Fz2, comm_add_left, comm_smul_left, comm_neg_left, comm_mul_left, hx0sqU, hf2U, S.comm_z_U,
    mul_zero, zero_mul, add_zero, zero_add, smul_zero]

-- V commutators via Jacobi from V = comm F U!
lemma comm_q0_V : comm S.q0 S.V = 0 := by
  rw [← S.comm_F_U, comm_jacobi, S.comm_q0_F, S.comm_q0_U, comm_zero_left, comm_zero_right, add_zero]

lemma comm_p0_V : comm S.p0 S.V = 0 := by
  rw [← S.comm_F_U, comm_jacobi, S.comm_p0_F, S.comm_p0_U, comm_zero_left, comm_zero_right, add_zero]

lemma comm_p1_V : comm S.p1 S.V = 0 := by
  rw [← S.comm_F_U, comm_jacobi, S.comm_p1_F, S.comm_p1_U, comm_zero_left, comm_zero_right, add_zero]

lemma comm_H_V : comm S.H S.V = -S.V := by
  rw [← S.comm_F_U, comm_jacobi, S.comm_H_F, S.comm_H_U, comm_smul_left]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_E_V : comm S.E S.V = S.U := by
  rw [← S.comm_F_U, comm_jacobi, S.comm_E_F, S.comm_E_U, S.comm_H_U, comm_zero_right, add_zero]

lemma comm_F_V : comm S.F S.V = 0 := by
  apply eq_of_mul_right_unit S.hzi_r
  apply eq_of_mul_right_unit S.hzi_r
  apply eq_of_mul_right_unit S.hzi_r
  have hm : comm S.F S.V * S.z * S.z * S.z = comm (S.F * S.z * S.z) (S.V * S.z) := by
    have h1 : comm S.F (S.V * S.z) = comm S.F S.V * S.z := by
      simp only [comm_mul_right, comm_skew S.F S.z, S.comm_z_F, neg_zero, mul_zero, zero_add]
    have h2 : comm (S.F * S.z * S.z) (S.V * S.z) = comm S.F (S.V * S.z) * S.z * S.z := by
      have hzVz : comm S.z (S.V * S.z) = 0 := by rw [S.V_mul_z]; exact S.comm_z_Vz
      simp only [comm_mul_left, hzVz, mul_zero, add_zero, zero_add]
    rw [h2, h1]
  rw [hm, S.F_mul_z_z, S.V_mul_z, zero_mul, zero_mul, zero_mul]
  have hx0Vz : comm S.x0 S.Vz = 0 := by
    have h := S.comm_q0_V
    have h1 : comm S.x0 (S.V * S.z) = comm S.x0 S.V * S.z := by
      simp only [comm_mul_right, comm_skew S.x0 S.z, S.c_z_x0, neg_zero, mul_zero, zero_add]
    rw [← S.V_mul_z, h1]; exact mul_eq_zero_of_left h _
  have hx0sqVz : comm (S.x0 * S.x0) S.Vz = 0 := by
    simp only [comm_mul_left, hx0Vz, mul_zero, zero_mul, add_zero]
  have hf2Vz : comm S.f2 S.Vz = 0 := by
    simp only [Vz, comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, S.c_f2_y1,
      comm_skew S.f2 S.z, S.c_z_f2, comm_skew S.f2 S.x0, S.c_x0_f2, comm_skew S.f2 S.h1, S.c_h1_f2,
      S.c_f2_h2, comm_skew S.f2 S.x1, S.c_x1_f2, comm_self]
    simp only [neg_zero, mul_zero, zero_mul, zero_add, add_zero, neg_mul,
      mul_smul_comm, smul_mul_assoc, S.m_f2_x0, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  simp only [Fz2, comm_add_left, comm_smul_left, comm_neg_left, comm_mul_left, hx0sqVz, hf2Vz, S.comm_z_Vz,
    mul_zero, zero_mul, add_zero, smul_zero]

-- The crown jewel identity: comm S.U S.V = 2*(S.E*S.F + S.F*S.E) + S.H*S.H - S.C
-- Split into clean polynomial helper lemmas (zero zi!)
private lemma uv_piece_1 :
    comm (S.y0 * S.z) (S.y1 * S.z) =
      (2 : K) • S.z - (2 : K) • (S.z * S.z * S.w) + S.z * S.x0 * S.y0 +
      S.z * S.x1 * S.y1 + (2 : K) • (S.z * S.h1) := by
  simp only [comm_mul_left, comm_mul_right, S.c_y0_y1, comm_skew S.y0 S.z, S.c_z_y0,
    S.c_z_y1, comm_self, neg_neg, mul_zero, zero_add, add_zero]
  simp only [mul_smul_comm, smul_mul_assoc, 
    S.m_y1_z, S.m_y0_z, S.m_x1_z, S.m_x0_z, S.m_w_z, S.m_h1_z, S.m_y1_x1,
    mul_sub, sub_mul, mul_add, add_mul, smul_sub, smul_add, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma uv_piece_2 :
    comm (S.y0 * S.z) ((2⁻¹ : K) • (S.x0 * (S.h1 + S.h2))) =
      -(S.z * S.x0 * S.y0) - S.z * S.h1 - (2⁻¹ : K) • (S.z * S.h1 * S.h1) -
      S.z * S.h2 + (2⁻¹ : K) • (S.z * S.h2 * S.h2) - S.x0 * S.x1 := by
  simp only [comm_smul_right, comm_neg_right, comm_mul_left, comm_mul_right, comm_add_right,
    comm_skew S.y0 S.x0, S.c_x0_y0, comm_skew S.y0 S.h1, S.c_h1_y0,
    comm_skew S.y0 S.h2, S.c_h2_y0, S.c_z_x0, S.c_z_h1, S.c_z_h2]
  simp only [neg_neg, neg_sub, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_add, smul_sub, smul_neg,
    mul_smul_comm, smul_mul_assoc, 
    S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_h2_z, S.m_y0_z, S.m_y0_x0, S.m_h1_x0, S.m_h2_x0, S.m_h2_h1, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma uv_piece_3 :
    comm (S.y0 * S.z) (S.x1 * S.f2) =
      (-2 : K) • S.z - S.z * S.x1 * S.y1 + (2 : K) • (S.z * S.e2 * S.f2) + S.x0 * S.x1 := by
  simp only [comm_mul_left, comm_mul_right, comm_skew S.y0 S.x1, S.c_x1_y0,
    comm_skew S.y0 S.f2, S.c_f2_y0, S.c_z_x1, S.c_z_f2]
  simp only [neg_smul, neg_neg, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
    mul_smul_comm, smul_mul_assoc, 
    S.m_x1_z, S.m_e2_z, S.m_f2_z, S.m_y1_z, S.m_f2_x1, S.m_x1_x0, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma uv_piece_4 :
    comm (-(S.x0 * S.e2)) (S.y1 * S.z) =
      -(S.z * S.x0 * S.y0) + (2 : K) • (S.z * S.e2 * S.f2) - (2 : K) • (S.z * S.h2) - S.x0 * S.x1 := by
  simp only [comm_neg_left, comm_mul_left, comm_mul_right, S.c_x0_y1, S.c_e2_y1,
    comm_skew S.x0 S.z, S.c_z_x0, comm_skew S.e2 S.z, S.c_z_e2]
  simp only [neg_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
    mul_smul_comm, smul_mul_assoc, 
    S.m_x0_z, S.m_e2_z, S.m_f2_z, S.m_y0_z, S.m_f2_e2, S.m_h2_z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma uv_piece_5 :
    comm (-(S.x0 * S.e2)) ((2⁻¹ : K) • (S.x0 * (S.h1 + S.h2))) =
      S.x0 * S.x0 * S.e2 + (2⁻¹ : K) • (S.x0 * S.x1 * S.h1) + (2⁻¹ : K) • (S.x0 * S.x1 * S.h2) := by
  simp only [comm_neg_left, comm_smul_right, comm_neg_right, comm_mul_left, comm_mul_right, comm_add_right,
    comm_self, S.c_x0_h1, S.c_x0_h2, comm_skew S.e2 S.x0, S.c_x0_e2,
    comm_skew S.e2 S.h1, S.c_h1_e2, S.c_e2_h2]
  simp only [neg_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_add, smul_sub, smul_neg,
    mul_smul_comm, smul_mul_assoc, 
    S.m_e2_x0, S.m_h1_x0, S.m_h2_x0, S.m_e2_x1, S.m_h1_x1, S.m_h2_x1, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma uv_piece_6 :
    comm (-(S.x0 * S.e2)) (S.x1 * S.f2) =
      (-2 : K) • (S.z * S.e2 * S.f2) + (2 : K) • (S.z * S.h2) - S.x0 * S.x1 * S.h2 := by
  simp only [comm_neg_left, comm_mul_left, comm_mul_right, S.c_x0_x1, S.c_x0_f2,
    comm_skew S.e2 S.x1, S.c_x1_e2, S.c_e2_f2]
  simp only [neg_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
    mul_smul_comm, smul_mul_assoc, 
    S.m_e2_z, S.m_f2_z, S.m_f2_e2, S.m_h2_z, S.m_x1_x0, S.m_h2_x1, S.m_e2_x1, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma uv_piece_7 :
    comm ((-(2⁻¹ : K)) • (S.x1 * (S.h1 - S.h2))) (S.y1 * S.z) =
      (-2 : K) • S.z - S.z * S.x1 * S.y1 - S.z * S.h1 - (2⁻¹ : K) • (S.z * S.h1 * S.h1) +
      S.z * S.h2 + (2⁻¹ : K) • (S.z * S.h2 * S.h2) + S.x0 * S.x1 := by
  simp only [comm_smul_left, comm_neg_left, comm_mul_left, comm_mul_right, comm_sub_left,
    S.c_x1_y1, comm_skew S.x1 S.z, S.c_z_x1, S.c_h1_y1, S.c_h2_y1,
    comm_skew S.h1 S.z, S.c_z_h1, comm_skew S.h2 S.z, S.c_z_h2]
  simp only [neg_zero, neg_neg, neg_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
    mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_add, smul_sub, smul_neg,
    mul_smul_comm, smul_mul_assoc, 
    S.m_x1_z, S.m_h1_z, S.m_h2_z, S.m_y1_z, S.m_y1_x1, S.m_h1_x1, S.m_h2_x1, S.m_h2_h1, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma uv_piece_8 :
    comm ((-(2⁻¹ : K)) • (S.x1 * (S.h1 - S.h2))) ((2⁻¹ : K) • (S.x0 * (S.h1 + S.h2))) =
      S.z * S.h1 + (2⁻¹ : K) • (S.z * S.h1 * S.h1) + S.z * S.h2 -
      (2⁻¹ : K) • (S.z * S.h2 * S.h2) - S.x0 * S.x1 * S.h2 := by
  simp only [comm_smul_left, comm_neg_left, comm_smul_right, comm_neg_right, comm_mul_left, comm_mul_right,
    comm_sub_left, comm_add_right, comm_skew S.x1 S.x0, S.c_x0_x1, S.c_x1_h1, S.c_x1_h2,
    comm_skew S.h1 S.x0, S.c_x0_h1, comm_skew S.h2 S.x0, S.c_x0_h2,
    comm_self, S.c_h1_h2, comm_skew S.h2 S.h1]
  simp only [neg_zero, neg_neg, neg_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
    mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_add, smul_sub, smul_neg,
    mul_smul_comm, smul_mul_assoc, 
    S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_h2_z, S.m_x1_x0, S.m_h1_x0, S.m_h2_x0,
    S.m_h1_x1, S.m_h2_x1, S.m_h2_h1, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma uv_piece_9 :
    comm ((-(2⁻¹ : K)) • (S.x1 * (S.h1 - S.h2))) (S.x1 * S.f2) =
      S.z * S.h1 - S.z * S.h2 - (2⁻¹ : K) • (S.x0 * S.x1 * S.h1) +
      (2⁻¹ : K) • (S.x0 * S.x1 * S.h2) - S.x1 * S.x1 * S.f2 := by
  simp only [comm_smul_left, comm_neg_left, comm_mul_left, comm_mul_right, comm_sub_left,
    comm_self, S.c_x1_f2, comm_skew S.h1 S.x1, S.c_x1_h1, comm_skew S.h2 S.x1, S.c_x1_h2,
    S.c_h1_f2, comm_skew S.h2 S.f2, S.c_f2_h2]
  simp only [neg_neg, neg_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
    mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_add, smul_sub, smul_neg,
    mul_smul_comm, smul_mul_assoc, 
    S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_h2_z, S.m_x1_x0, S.m_h1_x0, S.m_h2_x0,
    S.m_h1_x1, S.m_h2_x1, S.m_f2_x1, S.m_f2_h1, S.m_h2_f2, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_U_Vz :
    comm S.U S.Vz =
      (-2 : K) • S.z - (2 : K) • (S.z * S.z * S.w) - S.z * S.x0 * S.y0 - S.z * S.x1 * S.y1 +
      (2 : K) • (S.z * S.h1) - (2⁻¹ : K) • (S.z * S.h1 * S.h1) + (2 : K) • (S.z * S.e2 * S.f2) +
      (2⁻¹ : K) • (S.z * S.h2 * S.h2) + S.x0 * S.x0 * S.e2 - S.x0 * S.x1 * S.h2 - S.x1 * S.x1 * S.f2 := by
  have hU : S.U = S.y0 * S.z + (-(S.x0 * S.e2)) + (-(2⁻¹ : K)) • (S.x1 * (S.h1 - S.h2)) := by
    simp only [U, neg_smul]; abel
  rw [hU, Vz]
  simp only [comm_add_left, comm_add_right,
    S.uv_piece_1, S.uv_piece_2, S.uv_piece_3, S.uv_piece_4, S.uv_piece_5,
    S.uv_piece_6, S.uv_piece_7, S.uv_piece_8, S.uv_piece_9]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma cas_sl2_z2 :
    (2 : K) • (S.E * S.Fz2 + S.Fz2 * S.E) + S.Hz * S.Hz =
      S.z * ((-(3 / 4 : K)) • S.z + (4 : K) • (S.z * S.e2 * S.f2) - S.z * S.h2 +
        S.z * S.h2 * S.h2 + S.x0 * S.x0 * S.e2 - S.x0 * S.x1 * S.h2 - S.x1 * S.x1 * S.f2) := by
  simp only [E, Fz2, Hz, add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, smul_neg,
    mul_smul_comm, smul_mul_assoc, smul_smul, 
    S.m_x0_z, S.m_x1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z,
    S.m_x1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0,
    S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_f2_e2, S.m_h2_e2, S.m_h2_f2, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma z_mul_C :
    S.z * S.C =
      (5 / 4 : K) • S.z + (2 : K) • (S.z * S.z * S.w) + S.z * S.x0 * S.y0 + S.z * S.x1 * S.y1 -
      (2 : K) • (S.z * S.h1) + (2⁻¹ : K) • (S.z * S.h1 * S.h1) + (2 : K) • (S.z * S.e2 * S.f2) -
      S.z * S.h2 + (2⁻¹ : K) • (S.z * S.h2 * S.h2) := by
  simp only [C, mul_add, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, 
    S.m_w_z, S.m_h1_z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_U_V :
    comm S.U S.V = (2 : K) • (S.E * S.F + S.F * S.E) + S.H * S.H - S.C := by
  apply eq_of_mul_right_unit S.hzi_r
  apply eq_of_mul_right_unit S.hzi_r
  have hL : comm S.U S.V * S.z * S.z = S.z * comm S.U S.Vz := by
    have h1 : comm S.U S.V * S.z = comm S.U S.Vz := by
      rw [← S.V_mul_z, comm_mul_right, comm_skew S.U S.z, S.comm_z_U, neg_zero, mul_zero, zero_add]
    have h2 : comm S.z (comm S.U S.Vz) = 0 := by
      rw [comm_jacobi, S.comm_z_U, S.comm_z_Vz, comm_zero_left, comm_zero_right, add_zero]
    rw [h1, ← mul_comm_of_comm_zero h2]
  have hE : S.E * S.F * S.z * S.z = S.E * S.Fz2 := by
    calc S.E * S.F * S.z * S.z = S.E * (S.F * S.z * S.z) := by simp only [mul_assoc]
      _ = S.E * S.Fz2 := by rw [S.F_mul_z_z]
  have hFE : S.F * S.E * S.z * S.z = S.Fz2 * S.E := by
    have hzE : S.E * S.z = S.z * S.E := (mul_comm_of_comm_zero S.comm_z_E).symm
    calc S.F * S.E * S.z * S.z = S.F * (S.E * S.z) * S.z := by simp only [mul_assoc]
      _ = S.F * (S.z * S.E) * S.z := by rw [hzE]
      _ = S.F * S.z * (S.E * S.z) := by simp only [mul_assoc]
      _ = S.F * S.z * (S.z * S.E) := by rw [hzE]
      _ = (S.F * S.z * S.z) * S.E := by simp only [mul_assoc]
      _ = S.Fz2 * S.E := by rw [S.F_mul_z_z]
  have hHH : S.H * S.H * S.z * S.z = S.Hz * S.Hz := by
    have hzH : S.H * S.z = S.z * S.H := (mul_comm_of_comm_zero S.comm_z_H).symm
    calc S.H * S.H * S.z * S.z = S.H * (S.H * S.z) * S.z := by simp only [mul_assoc]
      _ = S.H * (S.z * S.H) * S.z := by rw [hzH]
      _ = (S.H * S.z) * (S.H * S.z) := by simp only [mul_assoc]
      _ = S.Hz * S.Hz := by rw [S.H_mul_z]
  have hCz : S.z * S.C = S.C * S.z := by
    -- Show comm z C = 0 directly
    have hzC : comm S.z S.C = 0 := by
      simp only [C, comm_add_right, comm_sub_right, comm_smul_right, comm_neg_right, comm_one_right,
        comm_mul_right, S.c_z_x0, S.c_z_y0, S.c_z_x1, S.c_z_y1, S.c_z_h1, S.c_z_e2, S.c_z_f2,
        S.c_z_h2, S.c_z_w, comm_self]
      simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, smul_zero,
        mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, 
        S.m_x1_x0, S.m_h1_z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, S.m_x0_z, S.m_x1_z, S.m_h1_z, S.m_e2_z, S.m_f2_z, S.m_h2_z, S.m_y0_z, S.m_y1_z, S.m_x1_x0, S.m_h1_x0, S.m_e2_x0, S.m_f2_x0, S.m_h2_x0, S.m_y0_x0, S.m_y1_x0, S.m_h1_x1, S.m_e2_x1, S.m_f2_x1, S.m_h2_x1, S.m_y0_x1, S.m_y1_x1, S.m_e2_h1, S.m_f2_h1, S.m_h2_h1, S.m_y0_h1, S.m_y1_h1, S.m_f2_e2, S.m_h2_e2, S.m_y0_e2, S.m_y1_e2, S.m_h2_f2, S.m_y0_f2, S.m_y1_f2, S.m_y0_h2, S.m_y1_h2, S.m_y1_y0, S.m_w_z, mul_ctx S.m_x0_z, mul_ctx S.m_x1_z, mul_ctx S.m_h1_z, mul_ctx S.m_e2_z, mul_ctx S.m_f2_z, mul_ctx S.m_h2_z, mul_ctx S.m_y0_z, mul_ctx S.m_y1_z, mul_ctx S.m_x1_x0, mul_ctx S.m_h1_x0, mul_ctx S.m_e2_x0, mul_ctx S.m_f2_x0, mul_ctx S.m_h2_x0, mul_ctx S.m_y0_x0, mul_ctx S.m_y1_x0, mul_ctx S.m_h1_x1, mul_ctx S.m_e2_x1, mul_ctx S.m_f2_x1, mul_ctx S.m_h2_x1, mul_ctx S.m_y0_x1, mul_ctx S.m_y1_x1, mul_ctx S.m_e2_h1, mul_ctx S.m_f2_h1, mul_ctx S.m_h2_h1, mul_ctx S.m_y0_h1, mul_ctx S.m_y1_h1, mul_ctx S.m_f2_e2, mul_ctx S.m_h2_e2, mul_ctx S.m_y0_e2, mul_ctx S.m_y1_e2, mul_ctx S.m_h2_f2, mul_ctx S.m_y0_f2, mul_ctx S.m_y1_f2, mul_ctx S.m_y0_h2, mul_ctx S.m_y1_h2, mul_ctx S.m_y1_y0, mul_ctx S.m_w_z]
      apply eq_of_sixteen_smul K
      simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
      try norm_num
      all_goals module
    exact mul_comm_of_comm_zero hzC
  have hCzz : S.C * S.z * S.z = S.z * (S.z * S.C) := by
    rw [← hCz, mul_assoc, hCz]
  rw [hL, sub_mul, sub_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
    add_mul, add_mul, hE, hFE, hHH, hCzz, S.cas_sl2_z2, S.comm_U_Vz, S.z_mul_C]
  simp only [mul_add, mul_sub, mul_smul_comm, smul_mul_assoc]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

-- Commutators of C with q0, q1, p0, p1, E, F, H follow from C = 2(EF+FE)+H^2-[U,V]!
lemma C_eq_cas_sub_comm_U_V :
    S.C = (2 : K) • (S.E * S.F + S.F * S.E) + S.H * S.H - comm S.U S.V := by
  rw [S.comm_U_V]; abel

lemma comm_C_q0 : comm S.C S.q0 = 0 := by
  rw [S.C_eq_cas_sub_comm_U_V]
  have hUV : comm (comm S.U S.V) S.q0 = 0 := by
    rw [comm_skew, comm_jacobi, S.comm_q0_U, S.comm_q0_V, comm_zero_left, comm_zero_right, add_zero, neg_zero]
  simp only [comm_sub_left, comm_add_left, comm_smul_left, comm_neg_left, comm_mul_left,
    comm_skew S.E S.q0, S.comm_q0_E, comm_skew S.F S.q0, S.comm_q0_F,
    comm_skew S.H S.q0, S.comm_q0_H, hUV]
  simp

lemma comm_C_q1 : comm S.C S.q1 = 0 := by
  rw [S.C_eq_cas_sub_comm_U_V]
  have hUV : comm (comm S.U S.V) S.q1 = 0 := by
    rw [comm_skew, comm_jacobi, q1, S.comm_z_U, S.comm_z_V, comm_zero_left, comm_zero_right, add_zero, neg_zero]
  simp only [comm_sub_left, comm_add_left, comm_smul_left, comm_neg_left, comm_mul_left, q1,
    comm_skew S.E S.z, S.comm_z_E, comm_skew S.F S.z, S.comm_z_F,
    comm_skew S.H S.z, S.comm_z_H, hUV]
  simp

lemma comm_C_p0 : comm S.C S.p0 = 0 := by
  rw [S.C_eq_cas_sub_comm_U_V]
  have hUV : comm (comm S.U S.V) S.p0 = 0 := by
    rw [comm_skew, comm_jacobi, S.comm_p0_U, S.comm_p0_V, comm_zero_left, comm_zero_right, add_zero, neg_zero]
  simp only [comm_sub_left, comm_add_left, comm_smul_left, comm_neg_left, comm_mul_left,
    comm_skew S.E S.p0, S.comm_p0_E, comm_skew S.F S.p0, S.comm_p0_F,
    comm_skew S.H S.p0, S.comm_p0_H, hUV]
  simp

lemma comm_C_p1 : comm S.C S.p1 = 0 := by
  rw [S.C_eq_cas_sub_comm_U_V]
  have hUV : comm (comm S.U S.V) S.p1 = 0 := by
    rw [comm_skew, comm_jacobi, S.comm_p1_U, S.comm_p1_V, comm_zero_left, comm_zero_right, add_zero, neg_zero]
  simp only [comm_sub_left, comm_add_left, comm_smul_left, comm_neg_left, comm_mul_left,
    comm_skew S.E S.p1, S.comm_p1_E, comm_skew S.F S.p1, S.comm_p1_F,
    comm_skew S.H S.p1, S.comm_p1_H, hUV]
  simp

lemma comm_C_E : comm S.C S.E = 0 := by
  rw [S.C_eq_cas_sub_comm_U_V]
  have hUV : comm (comm S.U S.V) S.E = 0 := by
    rw [comm_skew, comm_jacobi, S.comm_E_U, S.comm_E_V, comm_zero_left, comm_self, add_zero, neg_zero]
  simp only [comm_sub_left, comm_add_left, comm_smul_left, comm_neg_left, comm_mul_left, comm_self,
    comm_skew S.F S.E, S.comm_E_F, S.comm_H_E, hUV]
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_neg, neg_mul,
    mul_smul_comm, smul_mul_assoc]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_C_F : comm S.C S.F = 0 := by
  rw [S.C_eq_cas_sub_comm_U_V]
  have hUV : comm (comm S.U S.V) S.F = 0 := by
    rw [comm_skew, comm_jacobi, S.comm_F_U, S.comm_F_V, comm_self, comm_zero_right, add_zero, neg_zero]
  simp only [comm_sub_left, comm_add_left, comm_smul_left, comm_neg_left, comm_mul_left, comm_self,
    S.comm_E_F, S.comm_H_F, hUV]
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_neg, neg_mul,
    mul_smul_comm, smul_mul_assoc]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_C_H : comm S.C S.H = 0 := by
  rw [S.C_eq_cas_sub_comm_U_V]
  have hUV : comm (comm S.U S.V) S.H = 0 := by
    rw [comm_skew, comm_jacobi, S.comm_H_U, S.comm_H_V, comm_neg_right, add_neg_cancel, neg_zero]
  simp only [comm_sub_left, comm_add_left, comm_smul_left, comm_neg_left, comm_mul_left, comm_self,
    comm_skew S.E S.H, S.comm_H_E, comm_skew S.F S.H, S.comm_H_F, hUV]
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_smul, neg_neg,
    mul_smul_comm, smul_mul_assoc]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

-- Key bridge lemmas for [C, y0] and [C, y1] (used in BOTH D and AlgALoc!)
lemma comm_C_y0 : comm S.C S.y0 = (2 : K) • (comm S.w S.y0 * S.z) := by
  simp only [C, comm_add_left, comm_sub_left, comm_smul_left, comm_neg_left, comm_one_left, comm_mul_left,
    comm_self, S.c_x0_y0, S.c_x1_y0, comm_skew S.y1 S.y0, S.c_y0_y1, S.c_h1_y0,
    S.c_e2_y0, S.c_f2_y0, S.c_h2_y0, S.c_z_y0]
  have h1 : S.x1 * S.w = S.w * S.x1 + S.y0 := by
    have := S.c_x1_w; simp only [comm] at this; rw [← this]; abel
  simp only [mul_zero, zero_mul, add_zero, zero_add, smul_zero, neg_smul, neg_neg,
    mul_neg, neg_mul, sub_mul, mul_sub, add_mul, mul_add, mul_smul_comm, smul_mul_assoc,
    S.m_y0_h1, S.m_y0_h2, h1, mul_assoc]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

lemma comm_C_y1 : comm S.C S.y1 = (2 : K) • (comm S.w S.y1 * S.z) := by
  simp only [C, comm_add_left, comm_sub_left, comm_smul_left, comm_neg_left, comm_one_left, comm_mul_left,
    comm_self, S.c_x0_y1, S.c_x1_y1, S.c_y0_y1, S.c_h1_y1, S.c_e2_y1, S.c_f2_y1, S.c_h2_y1, S.c_z_y1]
  have h1 : S.x0 * S.w = S.w * S.x0 - S.y1 := by
    have := S.c_x0_w; simp only [comm] at this; rw [sub_eq_add_neg, ← this]; abel
  simp only [mul_zero, zero_mul, add_zero, zero_add, smul_zero, neg_smul, neg_neg,
    mul_neg, neg_mul, sub_mul, mul_sub, add_mul, mul_add, mul_smul_comm, smul_mul_assoc,
    S.m_y1_h1, S.m_y1_h2, S.m_y0_f2, h1, mul_assoc]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

-- When comm w y0 = 0 (as in U(sp_4)), C commutes with U and V as well!
lemma comm_C_U_of_comm_w_y0 (hw0 : comm S.w S.y0 = 0) : comm S.C S.U = 0 := by
  have hCy0 : comm S.C S.y0 = 0 := by rw [S.comm_C_y0, hw0, zero_mul, smul_zero]
  have hCz : comm S.C S.z = 0 := S.comm_C_q1
  have hCzi : comm S.C S.zi = 0 := by rw [comm_inv_right S.hzi_l S.hzi_r, hCz]; simp
  have hCx0 : comm S.C S.x0 = 0 := S.comm_C_q0
  have hCx1 : comm S.C S.x1 = 0 := by
    have hx1 : S.x1 = (-2 : K) • (S.p0 * S.z) := by
      simp only [p0, smul_mul_assoc, mul_assoc, S.hzi_l, mul_one, smul_smul]; norm_num
    rw [hx1, comm_smul_right, comm_mul_right, S.comm_C_p0, hCz, mul_zero, zero_mul, add_zero, smul_zero]
  have hCh2 : comm S.C S.h2 = 0 := by
    have hh2 : S.h2 = S.H - (2⁻¹ : K) • (1 : R) + (2⁻¹ : K) • (S.x0 * S.x1 * S.zi) := by
      simp only [H]; abel
    rw [hh2]
    simp only [comm_add_right, comm_sub_right, comm_smul_right, comm_neg_right, comm_one_right, comm_mul_right,
      S.comm_C_H, hCx0, hCx1, hCzi, mul_zero, zero_mul, add_zero, sub_zero, smul_zero]
  have hCh1 : comm S.C S.h1 = 0 := by
    have hh1 : S.h1 = (2 : K) • (S.p1 * S.z) + S.q0 * S.p0 + S.H := by
      simp only [p1, smul_mul_assoc, mul_assoc, S.hzi_l, mul_one, smul_smul]
      norm_num; abel
    rw [hh1]
    simp only [comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, S.comm_C_p1, hCz,
      S.comm_C_q0, S.comm_C_p0, S.comm_C_H, mul_zero, zero_mul, add_zero, smul_zero]
  have hCe2 : comm S.C S.e2 = 0 := by
    have he2 : S.e2 = S.E * S.zi + (4⁻¹ : K) • (S.x1 * S.x1 * S.zi) := by
      simp only [E, add_mul, smul_mul_assoc, mul_assoc, S.hzi_r, mul_one]
      apply eq_of_sixteen_smul K
      simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
      try norm_num
      all_goals module
    rw [he2]
    simp only [comm_add_right, comm_smul_right, comm_neg_right, comm_mul_right, S.comm_C_E, hCzi, hCx1,
      mul_zero, zero_mul, add_zero, smul_zero]
  simp only [U, comm_sub_right, comm_smul_right, comm_neg_right, comm_mul_right, hCy0, hCz, hCx0, hCe2,
    hCx1, hCh1, hCh2, mul_zero, zero_mul, add_zero, sub_zero, smul_zero]

lemma comm_C_V_of_comm_w_y0 (hw0 : comm S.w S.y0 = 0) : comm S.C S.V = 0 := by
  rw [← S.comm_F_U, comm_jacobi, S.comm_C_F, S.comm_C_U_of_comm_w_y0 hw0,
    comm_zero_left, comm_zero_right, add_zero]

end Sp4Partial

end Sp4PartialSection

section ALocReverseMap

structure ALocModel (K R : Type*) [Field K] [Ring R] [Algebra K R] where
  q0 : R
  q1 : R
  p0 : R
  p1 : R
  E : R
  F : R
  H : R
  U : R
  V : R
  C : R
  q1i : R
  hq1_r : q1 * q1i = 1
  hq1_l : q1i * q1 = 1
  c_q0_q1 : comm q0 q1 = 0
  c_p0_p1 : comm p0 p1 = 0
  c_p0_q0 : comm p0 q0 = 1
  c_p0_q1 : comm p0 q1 = 0
  c_p1_q0 : comm p1 q0 = 0
  c_p1_q1 : comm p1 q1 = 1
  c_q0_E : comm q0 E = 0
  c_q0_F : comm q0 F = 0
  c_q0_H : comm q0 H = 0
  c_q0_U : comm q0 U = 0
  c_q0_V : comm q0 V = 0
  c_q1_E : comm q1 E = 0
  c_q1_F : comm q1 F = 0
  c_q1_H : comm q1 H = 0
  c_q1_U : comm q1 U = 0
  c_q1_V : comm q1 V = 0
  c_p0_E : comm p0 E = 0
  c_p0_F : comm p0 F = 0
  c_p0_H : comm p0 H = 0
  c_p0_U : comm p0 U = 0
  c_p0_V : comm p0 V = 0
  c_p1_E : comm p1 E = 0
  c_p1_F : comm p1 F = 0
  c_p1_H : comm p1 H = 0
  c_p1_U : comm p1 U = 0
  c_p1_V : comm p1 V = 0
  c_H_E : comm H E = (2 : K) • E
  c_H_F : comm H F = (-2 : K) • F
  c_E_F : comm E F = H
  c_H_U : comm H U = U
  c_H_V : comm H V = -V
  c_E_U : comm E U = 0
  c_E_V : comm E V = U
  c_F_U : comm F U = V
  c_F_V : comm F V = 0
  c_U_V : comm U V = (2 : K) • (E * F + F * E) + H * H - C
  c_C_all : ∀ x : R, comm C x = 0

namespace ALocModel

variable {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R] (M : ALocModel K R)

lemma c_q1i_q0 : comm M.q1i M.q0 = 0 := by
  rw [comm_inv_left M.hq1_l M.hq1_r, comm_skew, M.c_q0_q1]; simp
lemma c_q1i_p0 : comm M.q1i M.p0 = 0 := by
  rw [comm_inv_left M.hq1_l M.hq1_r, comm_skew, M.c_p0_q1]; simp
lemma c_q1i_p1 : comm M.q1i M.p1 = M.q1i * M.q1i := by
  rw [comm_inv_left M.hq1_l M.hq1_r, comm_skew M.q1, M.c_p1_q1]
  simp only [mul_neg, neg_mul, mul_one, one_mul, neg_neg]
lemma c_q1i_q1 : comm M.q1i M.q1 = 0 := by
  simp only [comm, M.hq1_l, M.hq1_r, sub_self]
lemma c_q1i_E : comm M.q1i M.E = 0 := by
  rw [comm_inv_left M.hq1_l M.hq1_r, M.c_q1_E]; simp
lemma c_q1i_F : comm M.q1i M.F = 0 := by
  rw [comm_inv_left M.hq1_l M.hq1_r, M.c_q1_F]; simp
lemma c_q1i_H : comm M.q1i M.H = 0 := by
  rw [comm_inv_left M.hq1_l M.hq1_r, M.c_q1_H]; simp
lemma c_q1i_U : comm M.q1i M.U = 0 := by
  rw [comm_inv_left M.hq1_l M.hq1_r, M.c_q1_U]; simp
lemma c_q1i_V : comm M.q1i M.V = 0 := by
  rw [comm_inv_left M.hq1_l M.hq1_r, M.c_q1_V]; simp

lemma m_p0_q0 : M.p0 * M.q0 = M.q0 * M.p0 + 1 := by
  have h := M.c_p0_q0; simp only [comm] at h; rw [← h]; abel
lemma m_p1_q0 : M.p1 * M.q0 = M.q0 * M.p1 := mul_comm_of_comm_zero M.c_p1_q0
lemma m_p1_p0 : M.p1 * M.p0 = M.p0 * M.p1 := (mul_comm_of_comm_zero M.c_p0_p1).symm
lemma m_q1_q0 : M.q1 * M.q0 = M.q0 * M.q1 := (mul_comm_of_comm_zero M.c_q0_q1).symm
lemma m_q1_p0 : M.q1 * M.p0 = M.p0 * M.q1 := (mul_comm_of_comm_zero M.c_p0_q1).symm
lemma m_q1_p1 : M.q1 * M.p1 = M.p1 * M.q1 - 1 := by
  have h := M.c_p1_q1; simp only [comm] at h; rw [← h]; abel
lemma m_q1i_q0 : M.q1i * M.q0 = M.q0 * M.q1i := mul_comm_of_comm_zero M.c_q1i_q0
lemma m_q1i_p0 : M.q1i * M.p0 = M.p0 * M.q1i := mul_comm_of_comm_zero M.c_q1i_p0
lemma m_q1i_p1 : M.q1i * M.p1 = M.p1 * M.q1i + M.q1i * M.q1i := by
  have h := M.c_q1i_p1; simp only [comm] at h; rw [← h]; abel
lemma m_q1_E : M.q1 * M.E = M.E * M.q1 := mul_comm_of_comm_zero M.c_q1_E
lemma m_q1_F : M.q1 * M.F = M.F * M.q1 := mul_comm_of_comm_zero M.c_q1_F
lemma m_q1_H : M.q1 * M.H = M.H * M.q1 := mul_comm_of_comm_zero M.c_q1_H
lemma m_q1_U : M.q1 * M.U = M.U * M.q1 := mul_comm_of_comm_zero M.c_q1_U
lemma m_q1_V : M.q1 * M.V = M.V * M.q1 := mul_comm_of_comm_zero M.c_q1_V
lemma m_q1i_E : M.q1i * M.E = M.E * M.q1i := mul_comm_of_comm_zero M.c_q1i_E
lemma m_q1i_F : M.q1i * M.F = M.F * M.q1i := mul_comm_of_comm_zero M.c_q1i_F
lemma m_q1i_H : M.q1i * M.H = M.H * M.q1i := mul_comm_of_comm_zero M.c_q1i_H
lemma m_q1i_U : M.q1i * M.U = M.U * M.q1i := mul_comm_of_comm_zero M.c_q1i_U
lemma m_q1i_V : M.q1i * M.V = M.V * M.q1i := mul_comm_of_comm_zero M.c_q1i_V
lemma m_E_q0 : M.E * M.q0 = M.q0 * M.E := (mul_comm_of_comm_zero M.c_q0_E).symm
lemma m_F_q0 : M.F * M.q0 = M.q0 * M.F := (mul_comm_of_comm_zero M.c_q0_F).symm
lemma m_H_q0 : M.H * M.q0 = M.q0 * M.H := (mul_comm_of_comm_zero M.c_q0_H).symm
lemma m_U_q0 : M.U * M.q0 = M.q0 * M.U := (mul_comm_of_comm_zero M.c_q0_U).symm
lemma m_V_q0 : M.V * M.q0 = M.q0 * M.V := (mul_comm_of_comm_zero M.c_q0_V).symm
lemma m_E_p0 : M.E * M.p0 = M.p0 * M.E := (mul_comm_of_comm_zero M.c_p0_E).symm
lemma m_F_p0 : M.F * M.p0 = M.p0 * M.F := (mul_comm_of_comm_zero M.c_p0_F).symm
lemma m_H_p0 : M.H * M.p0 = M.p0 * M.H := (mul_comm_of_comm_zero M.c_p0_H).symm
lemma m_U_p0 : M.U * M.p0 = M.p0 * M.U := (mul_comm_of_comm_zero M.c_p0_U).symm
lemma m_V_p0 : M.V * M.p0 = M.p0 * M.V := (mul_comm_of_comm_zero M.c_p0_V).symm
lemma m_E_p1 : M.E * M.p1 = M.p1 * M.E := (mul_comm_of_comm_zero M.c_p1_E).symm
lemma m_F_p1 : M.F * M.p1 = M.p1 * M.F := (mul_comm_of_comm_zero M.c_p1_F).symm
lemma m_H_p1 : M.H * M.p1 = M.p1 * M.H := (mul_comm_of_comm_zero M.c_p1_H).symm
lemma m_U_p1 : M.U * M.p1 = M.p1 * M.U := (mul_comm_of_comm_zero M.c_p1_U).symm
lemma m_V_p1 : M.V * M.p1 = M.p1 * M.V := (mul_comm_of_comm_zero M.c_p1_V).symm
lemma m_F_E : M.F * M.E = M.E * M.F - M.H := by
  have h := M.c_E_F; simp only [comm] at h; rw [← h]; abel
lemma m_H_E : M.H * M.E = M.E * M.H + (2 : K) • M.E := by
  have h := M.c_H_E; simp only [comm] at h; rw [← h]; abel
lemma m_H_F : M.H * M.F = M.F * M.H - (2 : K) • M.F := by
  have h := M.c_H_F; simp only [comm] at h
  calc M.H * M.F = M.F * M.H + (M.H * M.F - M.F * M.H) := by abel
    _ = M.F * M.H - (2 : K) • M.F := by rw [h]; module
lemma m_U_E : M.U * M.E = M.E * M.U := (mul_comm_of_comm_zero M.c_E_U).symm
lemma m_U_F : M.U * M.F = M.F * M.U - M.V := by
  have h := M.c_F_U; simp only [comm] at h
  calc M.U * M.F = M.F * M.U - (M.F * M.U - M.U * M.F) := by abel
    _ = M.F * M.U - M.V := by rw [h]
lemma m_U_H : M.U * M.H = M.H * M.U - M.U := by
  have h := M.c_H_U; simp only [comm] at h
  calc M.U * M.H = M.H * M.U - (M.H * M.U - M.U * M.H) := by abel
    _ = M.H * M.U - M.U := by rw [h]
lemma m_V_E : M.V * M.E = M.E * M.V - M.U := by
  have h := M.c_E_V; simp only [comm] at h
  calc M.V * M.E = M.E * M.V - (M.E * M.V - M.V * M.E) := by abel
    _ = M.E * M.V - M.U := by rw [h]
lemma m_V_F : M.V * M.F = M.F * M.V := (mul_comm_of_comm_zero M.c_F_V).symm
lemma m_V_H : M.V * M.H = M.H * M.V + M.V := by
  have h := M.c_H_V; simp only [comm] at h
  calc M.V * M.H = M.H * M.V - (M.H * M.V - M.V * M.H) := by abel
    _ = M.H * M.V + M.V := by rw [h]; abel

-- The 9 Sp4Partial generators in R
def Z : R := M.q1
def x0 : R := M.q0
def x1 : R := (-2 : K) • (M.p0 * M.q1)
def H1 : R := (2 : K) • (M.p1 * M.q1) + M.q0 * M.p0 + M.H
def E2 : R := M.E * M.q1i + M.p0 * M.p0 * M.q1
def F2 : R := M.F * M.q1 - (4⁻¹ : K) • (M.q0 * M.q0 * M.q1i)
def H2 : R := M.H - M.q0 * M.p0 - (2⁻¹ : K) • (1 : R)
def y0 : R :=
  M.U * M.q1i - M.q0 * M.p0 * M.p0 + M.q0 * M.E * M.q1i * M.q1i -
  (2⁻¹ : K) • M.p0 - (2 : K) • (M.p0 * M.p1 * M.q1)
def y1 : R :=
  M.V - (3 / 4 : K) • (M.q0 * M.q1i) - (2⁻¹ : K) • (M.q0 * M.q0 * M.p0 * M.q1i) -
  M.q0 * M.p1 - M.q0 * M.H * M.q1i + (2 : K) • (M.p0 * M.F * M.q1)

lemma bc_z_x0 : comm M.Z M.x0 = 0 := comm_symm_zero M.c_q0_q1
lemma bc_z_x1 : comm M.Z M.x1 = 0 := by
  simp only [Z, x1, comm_smul_right, comm_mul_right, comm_skew M.q1 M.p0, M.c_p0_q1, comm_self]; simp
lemma bc_z_h1 : comm M.Z M.H1 = (-2 : K) • M.Z := by
  simp only [Z, H1, comm_add_right, comm_smul_right, comm_mul_right, comm_self,
    comm_skew M.q1 M.p1, M.c_p1_q1, comm_skew M.q1 M.q0, M.c_q0_q1,
    comm_skew M.q1 M.p0, M.c_p0_q1, M.c_q1_H]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_z_e2 : comm M.Z M.E2 = 0 := by
  simp only [Z, E2, comm_add_right, comm_mul_right, M.c_q1_E, comm_skew M.q1 M.q1i,
    M.c_q1i_q1, comm_skew M.q1 M.p0, M.c_p0_q1, comm_self]; simp
lemma bc_z_f2 : comm M.Z M.F2 = 0 := by
  simp only [Z, F2, comm_sub_right, comm_smul_right, comm_mul_right, M.c_q1_F, comm_self,
    comm_skew M.q1 M.q0, M.c_q0_q1, comm_skew M.q1 M.q1i, M.c_q1i_q1]; simp
lemma bc_z_h2 : comm M.Z M.H2 = 0 := by
  simp only [Z, H2, comm_sub_right, comm_smul_right, comm_mul_right, M.c_q1_H, comm_one_right,
    comm_skew M.q1 M.q0, M.c_q0_q1, comm_skew M.q1 M.p0, M.c_p0_q1]; simp
lemma bc_z_y0 : comm M.Z M.y0 = -M.x1 := by
  simp only [Z, y0, x1, comm_sub_right, comm_add_right, comm_smul_right, comm_mul_right,
    M.c_q1_U, M.c_q1_E, comm_skew M.q1 M.q1i, M.c_q1i_q1, comm_skew M.q1 M.q0, M.c_q0_q1,
    comm_skew M.q1 M.p0, M.c_p0_q1, comm_skew M.q1 M.p1, M.c_p1_q1, comm_self]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_z_y1 : comm M.Z M.y1 = M.x0 := by
  simp only [Z, y1, x0, comm_sub_right, comm_add_right, comm_smul_right, comm_mul_right,
    M.c_q1_V, M.c_q1_H, M.c_q1_F, comm_skew M.q1 M.q1i, M.c_q1i_q1, comm_skew M.q1 M.q0,
    M.c_q0_q1, comm_skew M.q1 M.p0, M.c_p0_q1, comm_skew M.q1 M.p1, M.c_p1_q1, comm_self]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_x0_x1 : comm M.x0 M.x1 = (2 : K) • M.Z := by
  simp only [x0, x1, Z, comm_smul_right, comm_mul_right, comm_skew M.q0 M.p0, M.c_p0_q0, M.c_q0_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
lemma bc_x0_h1 : comm M.x0 M.H1 = -M.x0 := by
  simp only [x0, H1, comm_add_right, comm_smul_right, comm_mul_right, comm_self,
    comm_skew M.q0 M.p1, M.c_p1_q0, M.c_q0_q1, comm_skew M.q0 M.p0, M.c_p0_q0, M.c_q0_H]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_x0_e2 : comm M.x0 M.E2 = M.x1 := by
  simp only [x0, E2, x1, comm_add_right, comm_mul_right, M.c_q0_E,
    comm_skew M.q0 M.q1i, M.c_q1i_q0, comm_skew M.q0 M.p0, M.c_p0_q0, M.c_q0_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_x0_f2 : comm M.x0 M.F2 = 0 := by
  simp only [x0, F2, comm_sub_right, comm_smul_right, comm_mul_right, M.c_q0_F, M.c_q0_q1,
    comm_self, comm_skew M.q0 M.q1i, M.c_q1i_q0]; simp
lemma bc_x0_h2 : comm M.x0 M.H2 = M.x0 := by
  simp only [x0, H2, comm_sub_right, comm_smul_right, comm_mul_right, M.c_q0_H, comm_self,
    comm_skew M.q0 M.p0, M.c_p0_q0, comm_one_right]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
lemma bc_x0_y0 : comm M.x0 M.y0 = M.H1 - M.H2 := by
  simp only [x0, y0, H1, H2, comm_sub_right, comm_add_right, comm_smul_right, comm_mul_right,
    M.c_q0_U, M.c_q0_E, comm_skew M.q0 M.q1i, M.c_q1i_q0, comm_self,
    comm_skew M.q0 M.p0, M.c_p0_q0, comm_skew M.q0 M.p1, M.c_p1_q0, M.c_q0_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_x0_y1 : comm M.x0 M.y1 = (-2 : K) • M.F2 := by
  simp only [x0, y1, F2, comm_sub_right, comm_add_right, comm_smul_right, comm_mul_right,
    M.c_q0_V, M.c_q0_H, M.c_q0_F, comm_self, comm_skew M.q0 M.q1i, M.c_q1i_q0,
    comm_skew M.q0 M.p0, M.c_p0_q0, comm_skew M.q0 M.p1, M.c_p1_q0, M.c_q0_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_x1_h1 : comm M.x1 M.H1 = -M.x1 := by
  simp only [x1, H1, comm_smul_left, comm_add_right, comm_smul_right, comm_mul_left, comm_mul_right,
    M.c_p0_p1, M.c_p0_q1, M.c_p0_q0, comm_self, M.c_p0_H, comm_skew M.q1 M.p1, M.c_p1_q1,
    comm_skew M.q1 M.q0, M.c_q0_q1, comm_skew M.q1 M.p0, M.c_q1_H]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_x1_e2 : comm M.x1 M.E2 = 0 := by
  simp only [x1, E2, comm_smul_left, comm_add_right, comm_mul_left, comm_mul_right,
    M.c_p0_E, comm_skew M.p0 M.q1i, M.c_q1i_p0, comm_self, M.c_p0_q1,
    M.c_q1_E, comm_skew M.q1 M.q1i, M.c_q1i_q1, comm_skew M.q1 M.p0]; simp
lemma bc_x1_f2 : comm M.x1 M.F2 = M.x0 := by
  simp only [x1, F2, x0, comm_smul_left, comm_sub_right, comm_smul_right, comm_mul_left, comm_mul_right,
    M.c_p0_F, M.c_p0_q1, M.c_p0_q0, comm_skew M.p0 M.q1i, M.c_q1i_p0,
    M.c_q1_F, comm_self, comm_skew M.q1 M.q0, M.c_q0_q1, comm_skew M.q1 M.q1i, M.c_q1i_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_x1_h2 : comm M.x1 M.H2 = -M.x1 := by
  simp only [x1, H2, comm_smul_left, comm_sub_right, comm_smul_right, comm_mul_left, comm_mul_right,
    M.c_p0_H, M.c_p0_q0, comm_self, comm_one_right, M.c_q1_H, comm_skew M.q1 M.q0, M.c_q0_q1,
    comm_skew M.q1 M.p0, M.c_p0_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
lemma bc_x1_y0 : comm M.x1 M.y0 = (-2 : K) • M.E2 := by
  simp only [x1, y0, E2, comm_smul_left, comm_sub_right, comm_add_right, comm_smul_right,
    comm_mul_left, comm_mul_right, M.c_p0_U, comm_skew M.p0 M.q1i, M.c_q1i_p0,
    M.c_p0_q0, comm_self, M.c_p0_E, M.c_p0_p1, M.c_p0_q1, M.c_q1_U, M.c_q1_E,
    comm_skew M.q1 M.q1i, M.c_q1i_q1, comm_skew M.q1 M.q0, M.c_q0_q1,
    comm_skew M.q1 M.p0, comm_skew M.q1 M.p1, M.c_p1_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_x1_y1 : comm M.x1 M.y1 = M.H1 + M.H2 := by
  simp only [x1, y1, H1, H2, comm_smul_left, comm_sub_right, comm_add_right, comm_smul_right,
    comm_mul_left, comm_mul_right, M.c_p0_V, M.c_p0_q0, comm_skew M.p0 M.q1i, M.c_q1i_p0,
    comm_self, M.c_p0_p1, M.c_p0_H, M.c_p0_F, M.c_p0_q1, M.c_q1_V, M.c_q1_H, M.c_q1_F,
    comm_skew M.q1 M.q0, M.c_q0_q1, comm_skew M.q1 M.q1i, M.c_q1i_q1,
    comm_skew M.q1 M.p0, comm_skew M.q1 M.p1, M.c_p1_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_h1_e2 : comm M.H1 M.E2 = 0 := by
  simp only [H1, E2, comm_add_left, comm_add_right, comm_smul_left, comm_mul_left, comm_mul_right,
    M.c_p1_E, comm_skew M.p1 M.q1i, M.c_q1i_p1, comm_skew M.p1 M.p0, M.c_p0_p1, M.c_p1_q1,
    M.c_q1_E, comm_skew M.q1 M.q1i, M.c_q1i_q1, comm_skew M.q1 M.p0, M.c_p0_q1, comm_self,
    M.c_q0_E, comm_skew M.q0 M.q1i, M.c_q1i_q0, comm_skew M.q0 M.p0, M.c_p0_q0, M.c_q0_q1,
    M.c_p0_E, comm_skew M.p0 M.q1i, M.c_q1i_p0,
    M.c_H_E, comm_skew M.H M.q1i, M.c_q1i_H, comm_skew M.H M.p0, M.c_p0_H,
    comm_skew M.H M.q1, M.c_q1_H]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_h1_f2 : comm M.H1 M.F2 = 0 := by
  simp only [H1, F2, comm_add_left, comm_sub_right, comm_smul_left, comm_smul_right,
    comm_mul_left, comm_mul_right, M.c_p1_F, M.c_p1_q1, M.c_p1_q0, comm_skew M.p1 M.q1i, M.c_q1i_p1,
    M.c_q1_F, comm_self, comm_skew M.q1 M.q0, M.c_q0_q1, comm_skew M.q1 M.q1i, M.c_q1i_q1,
    M.c_q0_F, M.c_q0_q1, comm_skew M.q0 M.q1i, M.c_q1i_q0,
    M.c_p0_F, M.c_p0_q1, M.c_p0_q0, comm_skew M.p0 M.q1i, M.c_q1i_p0,
    M.c_H_F, comm_skew M.H M.q1, M.c_q1_H, comm_skew M.H M.q0, M.c_q0_H,
    comm_skew M.H M.q1i, M.c_q1i_H]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_h1_h2 : comm M.H1 M.H2 = 0 := by
  simp only [H1, H2, comm_add_left, comm_sub_right, comm_smul_left, comm_smul_right,
    comm_mul_left, comm_mul_right, comm_one_right, M.c_p1_H, M.c_p1_q0, comm_skew M.p1 M.p0, M.c_p0_p1,
    M.c_q1_H, comm_skew M.q1 M.q0, M.c_q0_q1, comm_skew M.q1 M.p0, M.c_p0_q1,
    M.c_q0_H, comm_self, comm_skew M.q0 M.p0, M.c_p0_q0,
    M.c_p0_H, comm_skew M.H M.q0, comm_skew M.H M.p0]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_h1_y0 : comm M.H1 M.y0 = -M.y0 := by
  simp only [H1, y0, comm_add_left, comm_sub_right, comm_add_right, comm_smul_left, comm_smul_right,
    comm_mul_left, comm_mul_right, comm_self,
    M.c_p1_U, M.c_p1_q0, comm_skew M.p1 M.p0, M.c_p0_p1, M.c_p1_E, M.c_p1_q1, comm_skew M.p1 M.q1i, M.c_q1i_p1,
    M.c_q1_U, M.c_q1_E, comm_skew M.q1 M.q1i, M.c_q1i_q1, comm_skew M.q1 M.q0, M.c_q0_q1,
    comm_skew M.q1 M.p0, M.c_p0_q1, comm_skew M.q1 M.p1,
    M.c_q0_U, M.c_q0_E, comm_skew M.q0 M.q1i, M.c_q1i_q0, comm_skew M.q0 M.p0, M.c_p0_q0,
    comm_skew M.q0 M.p1, M.c_p1_q0,
    M.c_p0_U, M.c_p0_E, comm_skew M.p0 M.q1i, M.c_q1i_p0,
    M.c_H_U, M.c_H_E, comm_skew M.H M.q1i, M.c_q1i_H, comm_skew M.H M.q0, M.c_q0_H,
    comm_skew M.H M.p0, M.c_p0_H, comm_skew M.H M.p1, M.c_p1_H,
    comm_skew M.H M.q1, M.c_q1_H]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_e2_f2 : comm M.E2 M.F2 = M.H2 := by
  simp only [E2, F2, H2, comm_add_left, comm_sub_right, comm_smul_right,
    comm_mul_left, comm_mul_right, M.c_E_F, comm_skew M.E M.q1, M.c_q1_E,
    comm_skew M.E M.q0, M.c_q0_E, comm_skew M.E M.q1i, M.c_q1i_E,
    M.c_q1i_F, M.c_q1i_q1, M.c_q1i_q0, comm_self,
    M.c_p0_F, M.c_p0_q1, M.c_p0_q0, comm_skew M.p0 M.q1i, M.c_q1i_p0,
    M.c_q1_F, comm_skew M.q1 M.q0, M.c_q0_q1, comm_skew M.q1 M.q1i]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_e2_h2 : comm M.E2 M.H2 = (-2 : K) • M.E2 := by
  simp only [E2, H2, comm_add_left, comm_sub_right, comm_smul_right, comm_mul_left, comm_mul_right,
    comm_one_right, comm_skew M.E M.H, M.c_H_E, comm_skew M.E M.q0, M.c_q0_E,
    comm_skew M.E M.p0, M.c_p0_E, M.c_q1i_H, M.c_q1i_q0, M.c_q1i_p0,
    M.c_p0_H, M.c_p0_q0, comm_self, M.c_q1_H, comm_skew M.q1 M.q0, M.c_q0_q1,
    comm_skew M.q1 M.p0, M.c_p0_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_e2_y0 : comm M.E2 M.y0 = 0 := by
  simp only [E2, y0, comm_add_left, comm_sub_right, comm_add_right, comm_smul_right,
    comm_mul_left, comm_mul_right, comm_self,
    M.c_E_U, comm_skew M.E M.q1i, M.c_q1i_E, comm_skew M.E M.q0, M.c_q0_E,
    comm_skew M.E M.p0, M.c_p0_E, comm_skew M.E M.p1, M.c_p1_E,
    comm_skew M.E M.q1, M.c_q1_E,
    M.c_q1i_U, M.c_q1i_q0, M.c_q1i_p0, M.c_q1i_p1, M.c_q1i_q1,
    M.c_p0_U, M.c_p0_q0, M.c_p0_E, M.c_p0_p1, M.c_p0_q1, comm_skew M.p0 M.q1i,
    M.c_q1_U, M.c_q1_E, comm_skew M.q1 M.q1i, comm_skew M.q1 M.q0, M.c_q0_q1,
    comm_skew M.q1 M.p0, comm_skew M.q1 M.p1, M.c_p1_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_f2_h2 : comm M.F2 M.H2 = (2 : K) • M.F2 := by
  simp only [F2, H2, comm_sub_left, comm_sub_right, comm_smul_left, comm_smul_right,
    comm_mul_left, comm_mul_right, comm_one_right, comm_skew M.F M.H, M.c_H_F,
    comm_skew M.F M.q0, M.c_q0_F, comm_skew M.F M.p0, M.c_p0_F,
    M.c_q1_H, comm_skew M.q1 M.q0, M.c_q0_q1, comm_skew M.q1 M.p0, M.c_p0_q1,
    M.c_q0_H, comm_self, comm_skew M.q0 M.p0, M.c_p0_q0, M.c_q1i_H, M.c_q1i_q0, M.c_q1i_p0]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_f2_y0 : comm M.F2 M.y0 = M.y1 := by
  simp only [F2, y0, y1, comm_sub_left, comm_sub_right, comm_add_right, comm_smul_left,
    comm_smul_right, comm_mul_left, comm_mul_right, comm_self,
    M.c_F_U, comm_skew M.F M.q1i, M.c_q1i_F, comm_skew M.F M.q0, M.c_q0_F,
    comm_skew M.F M.p0, M.c_p0_F, comm_skew M.F M.E, M.c_E_F,
    comm_skew M.F M.p1, M.c_p1_F, comm_skew M.F M.q1, M.c_q1_F,
    M.c_q1_U, M.c_q1_E, comm_skew M.q1 M.q1i, M.c_q1i_q1, comm_skew M.q1 M.q0, M.c_q0_q1,
    comm_skew M.q1 M.p0, M.c_p0_q1, comm_skew M.q1 M.p1, M.c_p1_q1,
    M.c_q0_U, M.c_q0_E, comm_skew M.q0 M.q1i, M.c_q1i_q0, comm_skew M.q0 M.p0, M.c_p0_q0,
    comm_skew M.q0 M.p1, M.c_p1_q0,
    M.c_q1i_U, M.c_q1i_p0, M.c_q1i_E, M.c_q1i_p1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_h2_y0 : comm M.H2 M.y0 = M.y0 := by
  simp only [H2, y0, comm_sub_left, comm_sub_right, comm_add_right, comm_smul_left, comm_smul_right,
    comm_mul_left, comm_mul_right, comm_one_left, comm_self,
    M.c_H_U, M.c_H_E, comm_skew M.H M.q1i, M.c_q1i_H, comm_skew M.H M.q0, M.c_q0_H,
    comm_skew M.H M.p0, M.c_p0_H, comm_skew M.H M.p1, M.c_p1_H,
    comm_skew M.H M.q1, M.c_q1_H,
    M.c_q0_U, M.c_q0_E, comm_skew M.q0 M.q1i, M.c_q1i_q0, comm_skew M.q0 M.p0, M.c_p0_q0,
    comm_skew M.q0 M.p1, M.c_p1_q0, M.c_q0_q1,
    M.c_p0_U, M.c_p0_E, comm_skew M.p0 M.q1i, M.c_q1i_p0, M.c_p0_p1, M.c_p0_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_h1_y1 : comm M.H1 M.y1 = -M.y1 := by
  rw [← M.bc_f2_y0, comm_jacobi, M.bc_h1_f2, M.bc_h1_y0, comm_zero_left, comm_neg_right, zero_add]
lemma bc_e2_y1 : comm M.E2 M.y1 = M.y0 := by
  rw [← M.bc_f2_y0, comm_jacobi, M.bc_e2_f2, M.bc_e2_y0, M.bc_h2_y0, comm_zero_right, add_zero]
lemma bc_h2_y1 : comm M.H2 M.y1 = -M.y1 := by
  rw [← M.bc_f2_y0, comm_jacobi, comm_skew M.H2 M.F2, M.bc_f2_h2, M.bc_h2_y0,
    comm_neg_left, comm_smul_left]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma bc_f2_y1 : comm M.F2 M.y1 = 0 := by
  simp only [F2, y1, comm_sub_left, comm_sub_right, comm_add_right, comm_smul_left, comm_smul_right,
    comm_mul_left, comm_mul_right, comm_self,
    M.c_F_V, comm_skew M.F M.q0, M.c_q0_F, comm_skew M.F M.q1i, M.c_q1i_F,
    comm_skew M.F M.p0, M.c_p0_F, comm_skew M.F M.p1, M.c_p1_F,
    comm_skew M.F M.H, M.c_H_F, comm_skew M.F M.q1, M.c_q1_F,
    M.c_q1_V, M.c_q1_H, M.c_q1_F, comm_skew M.q1 M.q0, M.c_q0_q1,
    comm_skew M.q1 M.q1i, M.c_q1i_q1, comm_skew M.q1 M.p0, M.c_p0_q1,
    comm_skew M.q1 M.p1, M.c_p1_q1,
    M.c_q0_V, M.c_q0_H, M.c_q0_F, comm_skew M.q0 M.q1i, M.c_q1i_q0,
    comm_skew M.q0 M.p0, M.c_p0_q0, comm_skew M.q0 M.p1, M.c_p1_q0,
    M.c_q1i_V, M.c_q1i_H, M.c_q1i_F, M.c_q1i_q0, M.c_q1i_p0, M.c_q1i_p1, M.c_q1i_q1]
  simp only [mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

def toSp4Partial : Sp4Partial K R where
  z := M.Z
  zi := M.q1i
  x0 := M.x0
  x1 := M.x1
  h1 := M.H1
  e2 := M.E2
  f2 := M.F2
  h2 := M.H2
  y0 := M.y0
  y1 := M.y1
  hzi_l := M.hq1_l
  hzi_r := M.hq1_r
  c_z_x0 := M.bc_z_x0
  c_z_x1 := M.bc_z_x1
  c_z_h1 := M.bc_z_h1
  c_z_e2 := M.bc_z_e2
  c_z_f2 := M.bc_z_f2
  c_z_h2 := M.bc_z_h2
  c_z_y0 := M.bc_z_y0
  c_z_y1 := M.bc_z_y1
  c_x0_x1 := M.bc_x0_x1
  c_x0_h1 := M.bc_x0_h1
  c_x0_e2 := M.bc_x0_e2
  c_x0_f2 := M.bc_x0_f2
  c_x0_h2 := M.bc_x0_h2
  c_x0_y0 := M.bc_x0_y0
  c_x0_y1 := M.bc_x0_y1
  c_x1_h1 := M.bc_x1_h1
  c_x1_e2 := M.bc_x1_e2
  c_x1_f2 := M.bc_x1_f2
  c_x1_h2 := M.bc_x1_h2
  c_x1_y0 := M.bc_x1_y0
  c_x1_y1 := M.bc_x1_y1
  c_h1_e2 := M.bc_h1_e2
  c_h1_f2 := M.bc_h1_f2
  c_h1_h2 := M.bc_h1_h2
  c_h1_y0 := M.bc_h1_y0
  c_h1_y1 := M.bc_h1_y1
  c_e2_f2 := M.bc_e2_f2
  c_e2_h2 := M.bc_e2_h2
  c_e2_y0 := M.bc_e2_y0
  c_e2_y1 := M.bc_e2_y1
  c_f2_h2 := M.bc_f2_h2
  c_f2_y0 := M.bc_f2_y0
  c_f2_y1 := M.bc_f2_y1
  c_h2_y0 := M.bc_h2_y0
  c_h2_y1 := M.bc_h2_y1

def W : R := M.toSp4Partial.w

lemma rt_q0 : M.toSp4Partial.q0 = M.q0 := rfl
lemma rt_q1 : M.toSp4Partial.q1 = M.q1 := rfl
lemma rt_p0 : M.toSp4Partial.p0 = M.p0 := by
  simp only [Sp4Partial.p0, toSp4Partial, x1, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma rt_H : M.toSp4Partial.H = M.H := by
  simp only [Sp4Partial.H, toSp4Partial, x0, x1, H2, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma rt_p1 : M.toSp4Partial.p1 = M.p1 := by
  simp only [Sp4Partial.p1, M.rt_q0, M.rt_p0, M.rt_H]
  change (2⁻¹ : K) • ((M.H1 - M.q0 * M.p0 - M.H) * M.q1i) = M.p1
  simp only [H1, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma rt_E : M.toSp4Partial.E = M.E := by
  simp only [Sp4Partial.E, toSp4Partial, x1, E2, Z, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma rt_F : M.toSp4Partial.F = M.F := by
  simp only [Sp4Partial.F, toSp4Partial, x0, F2, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma rt_U : M.toSp4Partial.U = M.U := by
  simp only [Sp4Partial.U, toSp4Partial, Z, x0, x1, H1, E2, H2, y0, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma rt_V : M.toSp4Partial.V = M.V := by
  simp only [Sp4Partial.V, toSp4Partial, x0, x1, H1, F2, H2, y1, mul_assoc, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, sub_neg_eq_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_zero, zero_smul, one_smul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, M.m_p0_q0, M.m_p1_q0, M.m_p1_p0, M.m_q1_q0, M.m_q1_p0, M.m_q1_p1, M.m_q1i_q0, M.m_q1i_p0, M.m_q1i_p1, M.m_q1_E, M.m_q1_F, M.m_q1_H, M.m_q1_U, M.m_q1_V, M.m_q1i_E, M.m_q1i_F, M.m_q1i_H, M.m_q1i_U, M.m_q1i_V, M.m_E_q0, M.m_F_q0, M.m_H_q0, M.m_U_q0, M.m_V_q0, M.m_E_p0, M.m_F_p0, M.m_H_p0, M.m_U_p0, M.m_V_p0, M.m_E_p1, M.m_F_p1, M.m_H_p1, M.m_U_p1, M.m_V_p1, M.m_F_E, M.m_H_E, M.m_H_F, M.m_U_E, M.m_U_F, M.m_U_H, M.m_V_E, M.m_V_F, M.m_V_H, M.hq1_r, M.hq1_l, mul_ctx M.m_p0_q0, mul_ctx M.m_p1_q0, mul_ctx M.m_p1_p0, mul_ctx M.m_q1_q0, mul_ctx M.m_q1_p0, mul_ctx M.m_q1_p1, mul_ctx M.m_q1i_q0, mul_ctx M.m_q1i_p0, mul_ctx M.m_q1i_p1, mul_ctx M.m_q1_E, mul_ctx M.m_q1_F, mul_ctx M.m_q1_H, mul_ctx M.m_q1_U, mul_ctx M.m_q1_V, mul_ctx M.m_q1i_E, mul_ctx M.m_q1i_F, mul_ctx M.m_q1i_H, mul_ctx M.m_q1i_U, mul_ctx M.m_q1i_V, mul_ctx M.m_E_q0, mul_ctx M.m_F_q0, mul_ctx M.m_H_q0, mul_ctx M.m_U_q0, mul_ctx M.m_V_q0, mul_ctx M.m_E_p0, mul_ctx M.m_F_p0, mul_ctx M.m_H_p0, mul_ctx M.m_U_p0, mul_ctx M.m_V_p0, mul_ctx M.m_E_p1, mul_ctx M.m_F_p1, mul_ctx M.m_H_p1, mul_ctx M.m_U_p1, mul_ctx M.m_V_p1, mul_ctx M.m_F_E, mul_ctx M.m_H_E, mul_ctx M.m_H_F, mul_ctx M.m_U_E, mul_ctx M.m_U_F, mul_ctx M.m_U_H, mul_ctx M.m_V_E, mul_ctx M.m_V_F, mul_ctx M.m_V_H, mul_ctx M.hq1_r, mul_ctx M.hq1_l]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module
lemma rt_C : M.toSp4Partial.C = M.C := by
  have h1 := M.toSp4Partial.comm_U_V
  rw [M.rt_U, M.rt_V, M.rt_E, M.rt_F, M.rt_H, M.c_U_V] at h1
  have h2 : M.toSp4Partial.C - M.C = 0 := by
    calc M.toSp4Partial.C - M.C
        = ((2 : K) • (M.E * M.F + M.F * M.E) + M.H * M.H - M.C) -
          ((2 : K) • (M.E * M.F + M.F * M.E) + M.H * M.H - M.toSp4Partial.C) := by abel
      _ = 0 := by rw [h1, sub_self]
  exact sub_eq_zero.1 h2

lemma bc_y0_W : comm M.y0 M.W = 0 := by
  have h1 : comm M.toSp4Partial.C M.y0 = 0 := by rw [M.rt_C]; exact M.c_C_all M.y0
  have h2 := M.toSp4Partial.comm_C_y0
  change comm M.toSp4Partial.C M.y0 = (2 : K) • (comm M.W M.y0 * M.q1) at h2
  rw [h1] at h2
  have h3 : comm M.W M.y0 * M.q1 = 0 := eq_of_two_smul K (by simpa [smul_zero] using h2.symm)
  exact comm_symm_zero (eq_of_mul_right_unit M.hq1_r (by simpa using h3))

lemma bc_y1_W : comm M.y1 M.W = 0 := by
  have h1 : comm M.toSp4Partial.C M.y1 = 0 := by rw [M.rt_C]; exact M.c_C_all M.y1
  have h2 := M.toSp4Partial.comm_C_y1
  change comm M.toSp4Partial.C M.y1 = (2 : K) • (comm M.W M.y1 * M.q1) at h2
  rw [h1] at h2
  have h3 : comm M.W M.y1 * M.q1 = 0 := eq_of_two_smul K (by simpa [smul_zero] using h2.symm)
  exact comm_symm_zero (eq_of_mul_right_unit M.hq1_r (by simpa using h3))

end ALocModel

-- Concrete instantiation on AlgALoc K
variable (K : Type) [Field K] [CharZero K]

private def a_q0  : AlgALoc K := mkALoc K (FreeAlgebra.ι K (.inl (.inl (.inl 0))))
private def a_q1  : AlgALoc K := mkALoc K (FreeAlgebra.ι K (.inl (.inl (.inl 1))))
private def a_p0  : AlgALoc K := mkALoc K (FreeAlgebra.ι K (.inl (.inl (.inr 0))))
private def a_p1  : AlgALoc K := mkALoc K (FreeAlgebra.ι K (.inl (.inl (.inr 1))))
private def a_E   : AlgALoc K := mkALoc K (FreeAlgebra.ι K (.inl (.inr 0)))
private def a_F   : AlgALoc K := mkALoc K (FreeAlgebra.ι K (.inl (.inr 1)))
private def a_H   : AlgALoc K := mkALoc K (FreeAlgebra.ι K (.inl (.inr 2)))
private def a_U   : AlgALoc K := mkALoc K (FreeAlgebra.ι K (.inl (.inr 3)))
private def a_V   : AlgALoc K := mkALoc K (FreeAlgebra.ι K (.inl (.inr 4)))
private def a_C   : AlgALoc K := mkALoc K (FreeAlgebra.ι K (.inl (.inr 5)))
private def a_q1i : AlgALoc K := mkALoc K (FreeAlgebra.ι K (.inr ()))

private lemma a_q1_mul_q1i : a_q1 K * a_q1i K = 1 :=
  Quotient.sound (RingCon.le_ringConGen _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
private lemma a_q1i_mul_q1 : a_q1i K * a_q1 K = 1 :=
  Quotient.sound (RingCon.le_ringConGen _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)))

private lemma mkALoc_of_rA {x y : FreeAlgebra K ((Fin 2 ⊕ Fin 2) ⊕ Fin 6)} (h : rA_rel K x y) :
    mkALoc K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (X := GenALoc) (.inl t)) x) =
      mkALoc K (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (X := GenALoc) (.inl t)) y) :=
  Quotient.sound (RingCon.le_ringConGen _ _ (Or.inl ⟨x, y, h, rfl, rfl⟩))

private lemma mkALoc_of_weyl {x y : Operators K 2} (h : WeylRel K 2 x y) :
    mkALoc K (FreeAlgebra.lift K (fun t : Fin 2 ⊕ Fin 2 => FreeAlgebra.ι K (X := GenALoc) (.inl (.inl t))) x) =
      mkALoc K (FreeAlgebra.lift K (fun t : Fin 2 ⊕ Fin 2 => FreeAlgebra.ι K (X := GenALoc) (.inl (.inl t))) y) := by
  have hcomp : (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (X := GenALoc) (.inl t))).comp
      (FreeAlgebra.lift K (fun t : Fin 2 ⊕ Fin 2 => FreeAlgebra.ι K (X := (Fin 2 ⊕ Fin 2) ⊕ Fin 6) (.inl t))) =
      FreeAlgebra.lift K (fun t : Fin 2 ⊕ Fin 2 => FreeAlgebra.ι K (X := GenALoc) (.inl (.inl t))) := by
    apply FreeAlgebra.hom_ext; funext t; simp
  have hx := congrArg (fun φ => φ x) hcomp
  have hy := congrArg (fun φ => φ y) hcomp
  simp only [AlgHom.comp_apply] at hx hy
  rw [← hx, ← hy]
  exact mkALoc_of_rA K (Or.inl ⟨x, y, h, rfl, rfl⟩)

private lemma mkALoc_of_cross (x : Fin 2 ⊕ Fin 2) (y : Fin 6) :
    mkALoc K (FreeAlgebra.ι K (.inl (.inl x))) * mkALoc K (FreeAlgebra.ι K (.inl (.inr y))) =
      mkALoc K (FreeAlgebra.ι K (.inl (.inr y))) * mkALoc K (FreeAlgebra.ι K (.inl (.inl x))) := by
  have h := mkALoc_of_rA K (Or.inr (Or.inl ⟨x, y, rfl, rfl⟩))
  simpa only [map_mul, FreeAlgebra.lift_ι_apply] using h

private lemma mkALoc_of_rM {x y : FreeAlgebra K (Fin 6)} (h : rM_rel K x y) :
    mkALoc K (FreeAlgebra.lift K (fun t : Fin 6 => FreeAlgebra.ι K (X := GenALoc) (.inl (.inr t))) x) =
      mkALoc K (FreeAlgebra.lift K (fun t : Fin 6 => FreeAlgebra.ι K (X := GenALoc) (.inl (.inr t))) y) := by
  have hcomp : (FreeAlgebra.lift K (fun t => FreeAlgebra.ι K (X := GenALoc) (.inl t))).comp
      (FreeAlgebra.lift K (fun t : Fin 6 => FreeAlgebra.ι K (X := (Fin 2 ⊕ Fin 2) ⊕ Fin 6) (.inr t))) =
      FreeAlgebra.lift K (fun t : Fin 6 => FreeAlgebra.ι K (X := GenALoc) (.inl (.inr t))) := by
    apply FreeAlgebra.hom_ext; funext t; simp
  have hx := congrArg (fun φ => φ x) hcomp
  have hy := congrArg (fun φ => φ y) hcomp
  simp only [AlgHom.comp_apply] at hx hy
  rw [← hx, ← hy]
  exact mkALoc_of_rA K (Or.inr (Or.inr ⟨x, y, h, rfl, rfl⟩))

private lemma ac_cross (x : Fin 2 ⊕ Fin 2) (y : Fin 6) :
    comm (mkALoc K (FreeAlgebra.ι K (.inl (.inl x)))) (mkALoc K (FreeAlgebra.ι K (.inl (.inr y)))) = 0 := by
  rw [comm_eq_zero_iff]; exact mkALoc_of_cross K x y

private lemma ac_C_all (x : AlgALoc K) : comm (a_C K) x = 0 := by
  rw [comm_eq_zero_iff]
  have hC_gen : ∀ i : Fin 6, a_C K * mkALoc K (FreeAlgebra.ι K (.inl (.inr i))) =
      mkALoc K (FreeAlgebra.ι K (.inl (.inr i))) * a_C K := fun i => by
    have h := mkALoc_of_rM K (Or.inl ⟨i, rfl, rfl⟩); simpa [a_C] using h
  have hC_q1i : a_C K * a_q1i K = a_q1i K * a_C K := by
    have hq1C : a_q1 K * a_C K = a_C K * a_q1 K := mkALoc_of_cross K (.inl 1) 5
    apply eq_of_mul_right_unit (a_q1_mul_q1i K)
    calc a_C K * a_q1i K * a_q1 K = a_C K * (a_q1i K * a_q1 K) := by rw [mul_assoc]
      _ = a_C K := by rw [a_q1i_mul_q1, mul_one]
      _ = (a_q1i K * a_q1 K) * a_C K := by rw [a_q1i_mul_q1, one_mul]
      _ = a_q1i K * (a_q1 K * a_C K) := by rw [mul_assoc]
      _ = a_q1i K * (a_C K * a_q1 K) := by rw [hq1C]
      _ = a_q1i K * a_C K * a_q1 K := by rw [← mul_assoc]
  induction x using Quotient.inductionOn' with
  | h p =>
    induction p using FreeAlgebra.induction with
    | grade0 k =>
      change a_C K * algebraMap K (AlgALoc K) k = algebraMap K (AlgALoc K) k * a_C K
      exact (Algebra.commutes k (a_C K)).symm
    | grade1 g =>
      change a_C K * mkALoc K (FreeAlgebra.ι K g) = mkALoc K (FreeAlgebra.ι K g) * a_C K
      rcases g with (x | y) | ⟨⟩
      · exact (mkALoc_of_cross K x 5).symm
      · exact hC_gen y
      · exact hC_q1i
    | add p q hp hq =>
      change a_C K * mkALoc K (p + q) = mkALoc K (p + q) * a_C K
      change a_C K * mkALoc K p = mkALoc K p * a_C K at hp
      change a_C K * mkALoc K q = mkALoc K q * a_C K at hq
      rw [map_add, mul_add, add_mul, hp, hq]
    | mul p q hp hq =>
      change a_C K * mkALoc K (p * q) = mkALoc K (p * q) * a_C K
      change a_C K * mkALoc K p = mkALoc K p * a_C K at hp
      change a_C K * mkALoc K q = mkALoc K q * a_C K at hq
      rw [map_mul, ← mul_assoc, hp, mul_assoc, hq, ← mul_assoc]

private lemma two_smul_eq_two_mul_ALoc (x : AlgALoc K) : (2 : K) • x = 2 * x := by
  have : (2 : K) • x = algebraMap K (AlgALoc K) 2 * x := Algebra.smul_def 2 x
  simpa only [map_ofNat] using this

private lemma neg_two_smul_eq_ALoc (x : AlgALoc K) : (-2 : K) • x = -(2 * x) := by
  have h : (-2 : K) • x = algebraMap K (AlgALoc K) (-2) * x := Algebra.smul_def (-2) x
  rw [h, map_neg, map_ofNat]
  exact neg_mul (2 : AlgALoc K) x

private def AModel : ALocModel K (AlgALoc K) where
  q0 := a_q0 K
  q1 := a_q1 K
  p0 := a_p0 K
  p1 := a_p1 K
  E := a_E K
  F := a_F K
  H := a_H K
  U := a_U K
  V := a_V K
  C := a_C K
  q1i := a_q1i K
  hq1_r := a_q1_mul_q1i K
  hq1_l := a_q1i_mul_q1 K
  c_q0_q1 := (comm_eq_zero_iff _ _).2 (by simpa [a_q0, a_q1] using mkALoc_of_weyl K (WeylRel.positions 0 1))
  c_p0_p1 := (comm_eq_zero_iff _ _).2 (by simpa [a_p0, a_p1] using mkALoc_of_weyl K (WeylRel.derivatives 0 1))
  c_p0_q0 := by
    have h : a_p0 K * a_q0 K = a_q0 K * a_p0 K + 1 := by
      simpa [a_p0, a_q0] using mkALoc_of_weyl K (WeylRel.mixed 0 0)
    simp only [comm, h]; abel
  c_p0_q1 := (comm_eq_zero_iff _ _).2 (by simpa [a_p0, a_q1] using mkALoc_of_weyl K (WeylRel.mixed 0 1))
  c_p1_q0 := (comm_eq_zero_iff _ _).2 (by simpa [a_p1, a_q0] using mkALoc_of_weyl K (WeylRel.mixed 1 0))
  c_p1_q1 := by
    have h : a_p1 K * a_q1 K = a_q1 K * a_p1 K + 1 := by
      simpa [a_p1, a_q1] using mkALoc_of_weyl K (WeylRel.mixed 1 1)
    simp only [comm, h]; abel
  c_q0_E := ac_cross K (.inl 0) 0
  c_q0_F := ac_cross K (.inl 0) 1
  c_q0_H := ac_cross K (.inl 0) 2
  c_q0_U := ac_cross K (.inl 0) 3
  c_q0_V := ac_cross K (.inl 0) 4
  c_q1_E := ac_cross K (.inl 1) 0
  c_q1_F := ac_cross K (.inl 1) 1
  c_q1_H := ac_cross K (.inl 1) 2
  c_q1_U := ac_cross K (.inl 1) 3
  c_q1_V := ac_cross K (.inl 1) 4
  c_p0_E := ac_cross K (.inr 0) 0
  c_p0_F := ac_cross K (.inr 0) 1
  c_p0_H := ac_cross K (.inr 0) 2
  c_p0_U := ac_cross K (.inr 0) 3
  c_p0_V := ac_cross K (.inr 0) 4
  c_p1_E := ac_cross K (.inr 1) 0
  c_p1_F := ac_cross K (.inr 1) 1
  c_p1_H := ac_cross K (.inr 1) 2
  c_p1_U := ac_cross K (.inr 1) 3
  c_p1_V := ac_cross K (.inr 1) 4
  c_H_E := by
    have h := mkALoc_of_rM K (Or.inr (Or.inl ⟨rfl, rfl⟩))
    simp only [map_mul, map_add, map_ofNat, FreeAlgebra.lift_ι_apply] at h
    change a_H K * a_E K = a_E K * a_H K + 2 * a_E K at h
    rw [two_smul_eq_two_mul_ALoc]; simp only [comm, h]; abel
  c_H_F := by
    have h := mkALoc_of_rM K (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    simp only [map_mul, map_sub, map_ofNat, FreeAlgebra.lift_ι_apply] at h
    change a_H K * a_F K = a_F K * a_H K - 2 * a_F K at h
    rw [neg_two_smul_eq_ALoc]; simp only [comm, h]; abel
  c_E_F := by
    have h := mkALoc_of_rM K (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply] at h
    change a_E K * a_F K = a_F K * a_E K + a_H K at h
    simp only [comm, h]; abel
  c_H_U := by
    have h := mkALoc_of_rM K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply] at h
    change a_H K * a_U K = a_U K * a_H K + a_U K at h
    simp only [comm, h]; abel
  c_H_V := by
    have h := mkALoc_of_rM K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply] at h
    change a_H K * a_V K = a_V K * a_H K - a_V K at h
    simp only [comm, h]; abel
  c_E_U := (comm_eq_zero_iff _ _).2 <| by
    have h := mkALoc_of_rM K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
    simp only [map_mul, FreeAlgebra.lift_ι_apply] at h
    exact h
  c_E_V := by
    have h := mkALoc_of_rM K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
    simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply] at h
    change a_E K * a_V K = a_V K * a_E K + a_U K at h
    simp only [comm, h]; abel
  c_F_U := by
    have h := mkALoc_of_rM K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
    simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply] at h
    change a_F K * a_U K = a_U K * a_F K + a_V K at h
    simp only [comm, h]; abel
  c_F_V := (comm_eq_zero_iff _ _).2 <| by
    have h := mkALoc_of_rM K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))
    simp only [map_mul, FreeAlgebra.lift_ι_apply] at h
    exact h
  c_U_V := by
    have h := mkALoc_of_rM K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))))
    simp only [map_mul, map_add, map_sub, map_ofNat, FreeAlgebra.lift_ι_apply] at h
    change a_U K * a_V K = a_V K * a_U K + 2 * (a_E K * a_F K + a_F K * a_E K) + a_H K * a_H K - a_C K at h
    rw [two_smul_eq_two_mul_ALoc]; simp only [comm, h]; abel
  c_C_all := ac_C_all K

private abbrev Z_A  := (AModel K).Z
private abbrev x0_A := (AModel K).x0
private abbrev x1_A := (AModel K).x1
private abbrev H1_A := (AModel K).H1
private abbrev E2_A := (AModel K).E2
private abbrev F2_A := (AModel K).F2
private abbrev H2_A := (AModel K).H2
private abbrev y0_A := (AModel K).y0
private abbrev y1_A := (AModel K).y1
private abbrev W_A  := (AModel K).W
private abbrev S_A  := (AModel K).toSp4Partial

private lemma A_c_f2_y0 : comm (F2_A K) (y0_A K) = y1_A K := (AModel K).bc_f2_y0
private lemma rt_p0 : (S_A K).p0 = a_p0 K := (AModel K).rt_p0
private lemma rt_H : (S_A K).H = a_H K := (AModel K).rt_H
private lemma rt_p1 : (S_A K).p1 = a_p1 K := (AModel K).rt_p1
private lemma rt_E : (S_A K).E = a_E K := (AModel K).rt_E
private lemma rt_F : (S_A K).F = a_F K := (AModel K).rt_F
private lemma rt_U : (S_A K).U = a_U K := (AModel K).rt_U
private lemma rt_V : (S_A K).V = a_V K := (AModel K).rt_V
private lemma rt_C : (S_A K).C = a_C K := (AModel K).rt_C

private def basisMat : Fin 10 → Sp4 K
  | 0 => mZ K
  | 1 => mx0 K
  | 2 => mx1 K
  | 3 => mH1 K
  | 4 => mE2 K
  | 5 => mF2 K
  | 6 => mH2 K
  | 7 => my0 K
  | 8 => my1 K
  | 9 => mW K

private def coordSp4 (M : Sp4 K) : Fin 10 → K
  | 0 => M.1 i0 i2
  | 1 => M.1 i0 i1
  | 2 => M.1 i0 i3
  | 3 => M.1 i0 i0
  | 4 => M.1 i1 i3
  | 5 => M.1 i3 i1
  | 6 => M.1 i1 i1
  | 7 => M.1 i1 i0
  | 8 => M.1 i2 i1
  | 9 => M.1 i2 i0

private def basisA : Fin 10 → AlgALoc K
  | 0 => Z_A K
  | 1 => x0_A K
  | 2 => x1_A K
  | 3 => H1_A K
  | 4 => E2_A K
  | 5 => F2_A K
  | 6 => H2_A K
  | 7 => y0_A K
  | 8 => y1_A K
  | 9 => W_A K

private lemma sp4_eq_sum (M : Sp4 K) : M = ∑ i : Fin 10, coordSp4 K M i • basisMat K i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [coordSp4, basisMat, Fin.succ_zero_eq_one]
  convert sp4_decomp K M using 1
  abel

private def psiLin : Sp4 K →ₗ[K] AlgALoc K where
  toFun M := ∑ i : Fin 10, coordSp4 K M i • basisA K i
  map_add' M N := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> simp [coordSp4, algALoc_add_smul]
  map_smul' k M := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> simp [coordSp4, algALoc_smul_smul]

private lemma psiLin_basis (j : Fin 10) : psiLin K (basisMat K j) = basisA K j := by
  simp only [psiLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · fin_cases j <;> simp [coordSp4, basisMat, mZ, mx0, mx1, mH1, mE2, mF2, mH2, my0, my1, mW,
      mkSp4, eMat, i0, i1, i2, i3, Matrix.single, algALoc_one_smul]
  · intro i _ hij
    fin_cases j <;> fin_cases i <;> first | exact absurd rfl hij |
      simp [coordSp4, basisMat, mZ, mx0, mx1, mH1, mE2, mF2, mH2, my0, my1, mW,
        mkSp4, eMat, i0, i1, i2, i3, Matrix.single, algALoc_zero_smul]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma psiLin_bracket_lt {i j : Fin 10} (hij : i < j) :
    psiLin K ⁅basisMat K i, basisMat K j⁆ = comm (basisA K i) (basisA K j) := by
  have h0 : psiLin K (mZ K) = (AModel K).Z := psiLin_basis K 0
  have h1 : psiLin K (mx0 K) = (AModel K).x0 := psiLin_basis K 1
  have h2 : psiLin K (mx1 K) = (AModel K).x1 := psiLin_basis K 2
  have h3 : psiLin K (mH1 K) = (AModel K).H1 := psiLin_basis K 3
  have h4 : psiLin K (mE2 K) = (AModel K).E2 := psiLin_basis K 4
  have h5 : psiLin K (mF2 K) = (AModel K).F2 := psiLin_basis K 5
  have h6 : psiLin K (mH2 K) = (AModel K).H2 := psiLin_basis K 6
  have h7 : psiLin K (my0 K) = (AModel K).y0 := psiLin_basis K 7
  have h8 : psiLin K (my1 K) = (AModel K).y1 := psiLin_basis K 8
  have h9 : psiLin K (mW K) = (AModel K).W := psiLin_basis K 9
  fin_cases i <;> fin_cases j <;> try (exfalso; exact absurd hij (by decide))
  · simp [basisMat, basisA, br_Z_x0, (AModel K).bc_z_x0]
  · simp [basisMat, basisA, br_Z_x1, (AModel K).bc_z_x1]
  · simp [basisMat, basisA, br_Z_H1, map_smul, h0, (AModel K).bc_z_h1, algALoc_neg_smul]
  · simp [basisMat, basisA, br_Z_E2, (AModel K).bc_z_e2]
  · simp [basisMat, basisA, br_Z_F2, (AModel K).bc_z_f2]
  · simp [basisMat, basisA, br_Z_H2, (AModel K).bc_z_h2]
  · simp [basisMat, basisA, br_Z_y0, map_neg, h2, (AModel K).bc_z_y0]
  · simp [basisMat, basisA, br_Z_y1, h1, (AModel K).bc_z_y1]
  · simp only [basisMat, basisA, br_Z_W, h3]; exact (AModel K).toSp4Partial.c_z_w.symm
  · simp [basisMat, basisA, br_x0_x1, map_smul, h0, (AModel K).bc_x0_x1]
  · simp [basisMat, basisA, br_x0_H1, map_neg, h1, (AModel K).bc_x0_h1]
  · simp [basisMat, basisA, br_x0_E2, h2, (AModel K).bc_x0_e2]
  · simp [basisMat, basisA, br_x0_F2, (AModel K).bc_x0_f2]
  · simp [basisMat, basisA, br_x0_H2, h1, (AModel K).bc_x0_h2]
  · simp [basisMat, basisA, br_x0_y0, map_sub, h3, h6, (AModel K).bc_x0_y0]
  · simp [basisMat, basisA, br_x0_y1, map_smul, h5, (AModel K).bc_x0_y1, algALoc_neg_smul]
  · simp only [basisMat, basisA, br_x0_W, map_neg, h8]; exact (AModel K).toSp4Partial.c_x0_w.symm
  · simp [basisMat, basisA, br_x1_H1, map_neg, h2, (AModel K).bc_x1_h1]
  · simp [basisMat, basisA, br_x1_E2, (AModel K).bc_x1_e2]
  · simp [basisMat, basisA, br_x1_F2, h1, (AModel K).bc_x1_f2]
  · simp [basisMat, basisA, br_x1_H2, map_neg, h2, (AModel K).bc_x1_h2]
  · simp [basisMat, basisA, br_x1_y0, map_smul, h4, (AModel K).bc_x1_y0, algALoc_neg_smul]
  · simp [basisMat, basisA, br_x1_y1, map_add, h3, h6, (AModel K).bc_x1_y1]
  · simp only [basisMat, basisA, br_x1_W, h7]; exact (AModel K).toSp4Partial.c_x1_w.symm
  · simp [basisMat, basisA, br_H1_E2, (AModel K).bc_h1_e2]
  · simp [basisMat, basisA, br_H1_F2, (AModel K).bc_h1_f2]
  · simp [basisMat, basisA, br_H1_H2, (AModel K).bc_h1_h2]
  · simp [basisMat, basisA, br_H1_y0, map_neg, h7, (AModel K).bc_h1_y0]
  · simp [basisMat, basisA, br_H1_y1, map_neg, h8, (AModel K).bc_h1_y1]
  · simp only [basisMat, basisA, br_H1_W, map_smul, h9]; exact (AModel K).toSp4Partial.c_h1_w.symm
  · simp [basisMat, basisA, br_E2_F2, h6, (AModel K).bc_e2_f2]
  · simp [basisMat, basisA, br_E2_H2, map_smul, h4, (AModel K).bc_e2_h2, algALoc_neg_smul]
  · simp [basisMat, basisA, br_E2_y0, (AModel K).bc_e2_y0]
  · simp [basisMat, basisA, br_E2_y1, h7, (AModel K).bc_e2_y1]
  · simp only [basisMat, basisA, br_E2_W, map_zero]; exact (AModel K).toSp4Partial.c_e2_w.symm
  · simp [basisMat, basisA, br_F2_H2, map_smul, h5, (AModel K).bc_f2_h2]
  · simp [basisMat, basisA, br_F2_y0, h8, (AModel K).bc_f2_y0]
  · simp [basisMat, basisA, br_F2_y1, (AModel K).bc_f2_y1]
  · simp only [basisMat, basisA, br_F2_W, map_zero]; exact (AModel K).toSp4Partial.c_f2_w.symm
  · simp [basisMat, basisA, br_H2_y0, h7, (AModel K).bc_h2_y0]
  · simp [basisMat, basisA, br_H2_y1, map_neg, h8, (AModel K).bc_h2_y1]
  · simp only [basisMat, basisA, br_H2_W, map_zero]; exact (AModel K).toSp4Partial.c_h2_w.symm
  · simp only [basisMat, basisA, br_y0_y1, map_smul, h9]; exact (AModel K).toSp4Partial.c_y0_y1.symm
  · simp [basisMat, basisA, br_y0_W, (AModel K).bc_y0_W]
  · simp [basisMat, basisA, br_y1_W, (AModel K).bc_y1_W]

private lemma psiLin_bracket_basis (i j : Fin 10) :
    psiLin K ⁅basisMat K i, basisMat K j⁆ = comm (basisA K i) (basisA K j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact psiLin_bracket_lt K hij
  · simp [lie_self, comm_self]
  · rw [← lie_skew, map_neg, psiLin_bracket_lt K hji, ← comm_skew]

private def psiALoc : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] AlgALoc K :=
  letI : LieRing (AlgALoc K) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (AlgALoc K) := LieAlgebra.ofAssociativeAlgebra
  let psiLie : Sp4 K →ₗ⁅K⁆ AlgALoc K :=
    { psiLin K with
      map_lie' := fun {M N} => by
        change psiLin K ⁅M, N⁆ = comm (psiLin K M) (psiLin K N)
        conv_lhs => rw [sp4_eq_sum K M, sp4_eq_sum K N]
        simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, psiLin_bracket_basis]
        have hM : psiLin K M = ∑ i : Fin 10, coordSp4 K M i • basisA K i := rfl
        have hN : psiLin K N = ∑ j : Fin 10, coordSp4 K N j • basisA K j := rfl
        rw [hM, hN]
        simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib,
          smul_mul_assoc, mul_smul_comm, smul_sub]
        congr 1
        simp only [algALoc_smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact algALoc_smul_comm K _ _ _ }
  UniversalEnvelopingAlgebra.lift K psiLie

private lemma psiALoc_basis (i : Fin 10) :
    psiALoc K (UniversalEnvelopingAlgebra.ι K (basisMat K i)) = basisA K i := by
  simp only [psiALoc, UniversalEnvelopingAlgebra.lift_ι_apply]
  exact psiLin_basis K i

end ALocReverseMap

section OreAndMain

-- Direct subalgebra for ALL k at once (clean, no extra step needed!)
private def oreSubalgebra {K R : Type*} [Field K] [Ring R] [Algebra K R] (s : R) :
    Subalgebra K R where
  carrier := {a : R | ∀ k : ℕ, ∃ (m : ℕ) (b : R), a * s ^ m = s ^ k * b}
  zero_mem' := fun k => ⟨0, 0, by simp⟩
  add_mem' := by
    intro x y hx hy k
    rcases hx k with ⟨m1, b1, h1⟩
    rcases hy k with ⟨m2, b2, h2⟩
    refine ⟨m1 + m2, b1 * s ^ m2 + b2 * s ^ m1, ?_⟩
    have hpow : s ^ (m1 + m2) = s ^ m2 * s ^ m1 := by rw [add_comm, pow_add]
    calc (x + y) * s ^ (m1 + m2)
        = x * (s ^ m1 * s ^ m2) + y * (s ^ m2 * s ^ m1) := by
          rw [add_mul]; congr 1
          · rw [pow_add]
          · exact congrArg (y * ·) hpow
      _ = (x * s ^ m1) * s ^ m2 + (y * s ^ m2) * s ^ m1 := by simp only [mul_assoc]
      _ = (s ^ k * b1) * s ^ m2 + (s ^ k * b2) * s ^ m1 := by rw [h1, h2]
      _ = s ^ k * (b1 * s ^ m2 + b2 * s ^ m1) := by noncomm_ring
  mul_mem' := by
    intro x y hx hy k
    rcases hx k with ⟨m1, b1, h1⟩
    rcases hy m1 with ⟨m2, b2, h2⟩
    refine ⟨m2, b1 * b2, ?_⟩
    calc (x * y) * s ^ m2 = x * (y * s ^ m2) := by rw [mul_assoc]
      _ = x * (s ^ m1 * b2) := by rw [h2]
      _ = (x * s ^ m1) * b2 := by rw [← mul_assoc]
      _ = (s ^ k * b1) * b2 := by rw [h1]
      _ = s ^ k * (b1 * b2) := by rw [mul_assoc]
  algebraMap_mem' := fun r k => ⟨k, algebraMap K R r, by rw [Algebra.commutes]⟩

-- Helper: if a has ad(s)-step of order 1 (a * s = s * (a + c)) where c commutes with s, or direct induction
private lemma mem_oreSubalgebra_of_comm {K R : Type*} [Field K] [Ring R] [Algebra K R]
    {s a : R} (h : s * a = a * s) : a ∈ oreSubalgebra (K := K) s := by
  intro k
  refine ⟨k, a, ?_⟩
  exact (Commute.pow_right h.symm k)

private lemma mem_oreSubalgebra_of_shift {K R : Type*} [Field K] [Ring R] [Algebra K R]
    {s a : R} (c : K) (h : a * s = s * (a + c • 1)) : a ∈ oreSubalgebra (K := K) s := by
  have hclean : ∀ k : ℕ, a * s ^ k = s ^ k * (a + (k : K) • (c • 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ, ← mul_assoc, ihn, mul_assoc, add_mul, h]
      have hc : (((n : ℕ) : K) • (c • (1 : R))) * s = s * (((n : ℕ) : K) • (c • (1 : R))) := by
        simp [smul_mul_assoc, mul_smul_comm]
      rw [hc, ← mul_add, ← mul_assoc, ← pow_succ]
      congr 1
      push_cast
      module
  intro k
  exact ⟨k, a + (k : K) • (c • 1), hclean k⟩

-- Helper: if a * s = s * a + d and d commutes with s, then a * s^2 = s * (a * s + d) ->
-- in fact a * s^(k+1) = ... better: prove for any k, a * s^(k+1) = s^k * (a * s + k • d)!
private lemma mem_oreSubalgebra_of_deg2 {K R : Type*} [Field K] [Ring R] [Algebra K R]
    {s a d : R} (h1 : a * s = s * a + d) (h2 : s * d = d * s) :
    a ∈ oreSubalgebra (K := K) s := by
  have hclean : ∀ k : ℕ, a * s ^ (k + 1) = s ^ k * (a * s + (k : K) • d) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (a * s + (k : K) • d) * s = s * (a * s + ((k + 1 : ℕ) : K) • d) := by
        have hds : ((k : K) • d) * s = s * ((k : K) • d) := by
          simp [smul_mul_assoc, mul_smul_comm, h2]
        calc (a * s + (k : K) • d) * s
            = (s * a + d) * s + ((k : K) • d) * s := by rw [add_mul, h1]
          _ = s * (a * s) + s * d + s * ((k : K) • d) := by rw [add_mul, mul_assoc s a s, ← h2, hds]
          _ = s * (a * s + (d + (k : K) • d)) := by rw [← mul_add, ← mul_add, add_assoc]
          _ = s * (a * s + ((k + 1 : ℕ) : K) • d) := by
              congr 2
              push_cast
              rw [add_smul, one_smul, add_comm]
      calc a * s ^ (k + 1 + 1)
          = a * s ^ (k + 1) * s := by rw [pow_succ, mul_assoc]
        _ = s ^ k * (a * s + (k : K) • d) * s := by rw [ih]
        _ = s ^ k * ((a * s + (k : K) • d) * s) := by rw [mul_assoc]
        _ = s ^ k * (s * (a * s + ((k + 1 : ℕ) : K) • d)) := by rw [hstep]
        _ = s ^ (k + 1) * (a * s + ((k + 1 : ℕ) : K) • d) := by rw [← mul_assoc, ← pow_succ]
  intro k
  exact ⟨k + 1, a * s + (k : K) • d, hclean k⟩

-- Right Ore for uZ in U(sp_4)
private lemma uZ_right_ore (K : Type) [Field K] [CharZero K]
    (u : UniversalEnvelopingAlgebra K (Sp4 K)) (k : ℕ) :
    ∃ (m : ℕ) (v : UniversalEnvelopingAlgebra K (Sp4 K)),
      u * UniversalEnvelopingAlgebra.ι K (mZ K) ^ m =
        UniversalEnvelopingAlgebra.ι K (mZ K) ^ k * v := by
  let uZ := UniversalEnvelopingAlgebra.ι K (mZ K)
  let S := oreSubalgebra (K := K) uZ
  letI : LieRing (UniversalEnvelopingAlgebra K (Sp4 K)) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (UniversalEnvelopingAlgebra K (Sp4 K)) := LieAlgebra.ofAssociativeAlgebra
  have hlie : ∀ A B : Sp4 K,
      UniversalEnvelopingAlgebra.ι K A * UniversalEnvelopingAlgebra.ι K B -
      UniversalEnvelopingAlgebra.ι K B * UniversalEnvelopingAlgebra.ι K A =
      UniversalEnvelopingAlgebra.ι K ⁅A, B⁆ := by
    intro A B
    exact ((UniversalEnvelopingAlgebra.ι K).map_lie A B).symm
  have hbasis : ∀ i : Fin 10, UniversalEnvelopingAlgebra.ι K (basisMat K i) ∈ S := by
    intro i
    fin_cases i
    · -- mZ
      exact mem_oreSubalgebra_of_comm rfl
    · -- mx0
      apply mem_oreSubalgebra_of_comm
      have h := hlie (mZ K) (mx0 K)
      rw [br_Z_x0, map_zero, sub_eq_zero] at h
      exact h
    · -- mx1
      apply mem_oreSubalgebra_of_comm
      have h := hlie (mZ K) (mx1 K)
      rw [br_Z_x1, map_zero, sub_eq_zero] at h
      exact h
    · -- mH1
      apply mem_oreSubalgebra_of_shift (2 : K)
      have h := hlie (mZ K) (mH1 K)
      rw [br_Z_H1, map_smul] at h
      change uZ * UniversalEnvelopingAlgebra.ι K (mH1 K) -
        UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ = (-2 : K) • uZ at h
      calc UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ
          = uZ * UniversalEnvelopingAlgebra.ι K (mH1 K) -
              (uZ * UniversalEnvelopingAlgebra.ι K (mH1 K) - UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ) := by abel
        _ = uZ * UniversalEnvelopingAlgebra.ι K (mH1 K) - (-2 : K) • uZ := by rw [h]
        _ = uZ * (UniversalEnvelopingAlgebra.ι K (mH1 K) + (2 : K) • 1) := by
            simp only [mul_add, mul_smul_comm, mul_one, neg_smul, sub_neg_eq_add]
    · -- mE2
      apply mem_oreSubalgebra_of_comm
      have h := hlie (mZ K) (mE2 K)
      rw [br_Z_E2, map_zero, sub_eq_zero] at h
      exact h
    · -- mF2
      apply mem_oreSubalgebra_of_comm
      have h := hlie (mZ K) (mF2 K)
      rw [br_Z_F2, map_zero, sub_eq_zero] at h
      exact h
    · -- mH2
      apply mem_oreSubalgebra_of_comm
      have h := hlie (mZ K) (mH2 K)
      rw [br_Z_H2, map_zero, sub_eq_zero] at h
      exact h
    · -- my0: uy0 * uZ = uZ * uy0 + ux1
      apply mem_oreSubalgebra_of_deg2 (d := UniversalEnvelopingAlgebra.ι K (mx1 K))
      · have h := hlie (mZ K) (my0 K)
        rw [br_Z_y0, map_neg] at h
        change uZ * UniversalEnvelopingAlgebra.ι K (my0 K) -
          UniversalEnvelopingAlgebra.ι K (my0 K) * uZ = -UniversalEnvelopingAlgebra.ι K (mx1 K) at h
        calc UniversalEnvelopingAlgebra.ι K (my0 K) * uZ
            = uZ * UniversalEnvelopingAlgebra.ι K (my0 K) -
                (uZ * UniversalEnvelopingAlgebra.ι K (my0 K) - UniversalEnvelopingAlgebra.ι K (my0 K) * uZ) := by abel
          _ = uZ * UniversalEnvelopingAlgebra.ι K (my0 K) + UniversalEnvelopingAlgebra.ι K (mx1 K) := by rw [h, sub_neg_eq_add]
      · have h := hlie (mZ K) (mx1 K)
        rw [br_Z_x1, map_zero, sub_eq_zero] at h
        exact h
    · -- my1: uy1 * uZ = uZ * uy1 + (-ux0)
      apply mem_oreSubalgebra_of_deg2 (d := -UniversalEnvelopingAlgebra.ι K (mx0 K))
      · have h := hlie (mZ K) (my1 K)
        rw [br_Z_y1] at h
        change uZ * UniversalEnvelopingAlgebra.ι K (my1 K) -
          UniversalEnvelopingAlgebra.ι K (my1 K) * uZ = UniversalEnvelopingAlgebra.ι K (mx0 K) at h
        calc UniversalEnvelopingAlgebra.ι K (my1 K) * uZ
            = uZ * UniversalEnvelopingAlgebra.ι K (my1 K) -
                (uZ * UniversalEnvelopingAlgebra.ι K (my1 K) - UniversalEnvelopingAlgebra.ι K (my1 K) * uZ) := by abel
          _ = uZ * UniversalEnvelopingAlgebra.ι K (my1 K) + -UniversalEnvelopingAlgebra.ι K (mx0 K) := by rw [h]; abel
      · have h := hlie (mZ K) (mx0 K)
        rw [br_Z_x0, map_zero, sub_eq_zero] at h
        show uZ * (-UniversalEnvelopingAlgebra.ι K (mx0 K)) = (-UniversalEnvelopingAlgebra.ι K (mx0 K)) * uZ
        rw [mul_neg, neg_mul, h]
    · -- mW: uW * uZ^2 = uZ * (uW * uZ - uH1) ? Check: uZ * uW = uW * uZ + uH1!
      -- Let's prove uW * uZ^(k+1) = uZ^k * (uW * uZ - k • uH1 - (k*(k-1)) • 1) by induction!
      -- Even simpler: (uW * uZ - uH1) * uZ vs uZ * uW = uW * uZ + uH1:
      -- uW * uZ = uZ * uW - uH1. Check:
      -- uW * uZ^(n+2) = uZ^n * (uW * uZ^2 - n • (uH1 * uZ) - (n*(n+1)) • uZ)
      have hZW : uZ * UniversalEnvelopingAlgebra.ι K (mW K) =
          UniversalEnvelopingAlgebra.ι K (mW K) * uZ + UniversalEnvelopingAlgebra.ι K (mH1 K) := by
        have h := hlie (mZ K) (mW K); rw [br_Z_W] at h
        change uZ * UniversalEnvelopingAlgebra.ι K (mW K) -
          UniversalEnvelopingAlgebra.ι K (mW K) * uZ = UniversalEnvelopingAlgebra.ι K (mH1 K) at h
        rw [← h]; abel
      have hZH : uZ * UniversalEnvelopingAlgebra.ι K (mH1 K) =
          UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ - (2 : K) • uZ := by
        have h := hlie (mZ K) (mH1 K); rw [br_Z_H1, map_smul] at h
        change uZ * UniversalEnvelopingAlgebra.ι K (mH1 K) -
          UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ = (-2 : K) • uZ at h
        calc uZ * UniversalEnvelopingAlgebra.ι K (mH1 K)
            = UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ +
                (uZ * UniversalEnvelopingAlgebra.ι K (mH1 K) - UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ) := by abel
          _ = UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ - (2 : K) • uZ := by rw [h]; module
      have hW_pow : ∀ n : ℕ,
          UniversalEnvelopingAlgebra.ι K (mW K) * uZ ^ (n + 2) =
            uZ ^ n * (UniversalEnvelopingAlgebra.ι K (mW K) * uZ ^ 2 -
              (n : K) • (UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ) -
              ((n : K) * ((n : K) + 1)) • uZ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have hstep :
              (UniversalEnvelopingAlgebra.ι K (mW K) * uZ ^ 2 -
                (n : K) • (UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ) -
                ((n : K) * ((n : K) + 1)) • uZ) * uZ =
              uZ * (UniversalEnvelopingAlgebra.ι K (mW K) * uZ ^ 2 -
                ((n + 1 : ℕ) : K) • (UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ) -
                (((n + 1 : ℕ) : K) * (((n + 1 : ℕ) : K) + 1)) • uZ) := by
            have h1 : UniversalEnvelopingAlgebra.ι K (mW K) * uZ ^ 2 * uZ =
                uZ * (UniversalEnvelopingAlgebra.ι K (mW K) * uZ ^ 2 - UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ - (2 : K) • uZ) := by
              simp only [pow_two, mul_sub, ← mul_assoc, hZW, hZH, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc]
              apply eq_of_sixteen_smul K
              simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
              try norm_num
              all_goals module
            have h2 : UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ * uZ =
                uZ * (UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ + (2 : K) • uZ) := by
              simp only [mul_add, ← mul_assoc, hZH, sub_mul, mul_smul_comm, smul_mul_assoc]
              apply eq_of_sixteen_smul K
              simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
              try norm_num
              all_goals module
            simp only [sub_mul, smul_mul_assoc, h1, h2]
            simp only [mul_sub, mul_add, mul_smul_comm, smul_sub, smul_add, smul_smul]
            push_cast
            have hring : ∀ (a b c : UniversalEnvelopingAlgebra K (Sp4 K)),
                a - b - (2 : K) • c - (n : K) • (b + (2 : K) • c) - ((n : K) * ((n : K) + 1)) • c =
                a - ((n : K) + 1) • b - (((n : K) + 1) * ((n : K) + 1 + 1)) • c := by
              intro a b c
              apply eq_of_sixteen_smul K
              simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
              try norm_num
              all_goals module
            have := hring (uZ * (UniversalEnvelopingAlgebra.ι K (mW K) * uZ ^ 2))
              (uZ * (UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ)) (uZ * uZ)
            simpa only [mul_sub, mul_add, mul_smul_comm, smul_sub, smul_add, smul_smul] using this
          calc UniversalEnvelopingAlgebra.ι K (mW K) * uZ ^ (n + 1 + 2)
              = UniversalEnvelopingAlgebra.ι K (mW K) * uZ ^ (n + 2) * uZ := by rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ, mul_assoc]
            _ = uZ ^ n * (UniversalEnvelopingAlgebra.ι K (mW K) * uZ ^ 2 -
                  (n : K) • (UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ) -
                  ((n : K) * ((n : K) + 1)) • uZ) * uZ := by rw [ihn]
            _ = uZ ^ n * ((UniversalEnvelopingAlgebra.ι K (mW K) * uZ ^ 2 -
                  (n : K) • (UniversalEnvelopingAlgebra.ι K (mH1 K) * uZ) -
                  ((n : K) * ((n : K) + 1)) • uZ) * uZ) := by rw [mul_assoc]
            _ = uZ ^ (n + 1) * _ := by rw [hstep, ← mul_assoc, ← pow_succ]
      intro m
      exact ⟨m + 2, _, hW_pow m⟩
  have hall_sp4 : ∀ M : Sp4 K, UniversalEnvelopingAlgebra.ι K M ∈ S := by
    intro M
    rw [sp4_eq_sum K M, map_sum]
    apply S.sum_mem
    intro i _
    rw [map_smul]
    exact S.smul_mem (hbasis i) _
  have hall : ∀ x : UniversalEnvelopingAlgebra K (Sp4 K), x ∈ S := by
    intro x
    induction x using Quotient.inductionOn' with
    | h t =>
      induction t using TensorAlgebra.induction with
      | algebraMap r =>
        change UniversalEnvelopingAlgebra.mkAlgHom K (Sp4 K) (algebraMap K _ r) ∈ S
        rw [AlgHom.commutes]
        exact S.algebraMap_mem r
      | ι M =>
        exact hall_sp4 M
      | mul a b ha hb =>
        change UniversalEnvelopingAlgebra.mkAlgHom K (Sp4 K) (a * b) ∈ S
        rw [map_mul]
        exact S.mul_mem ha hb
      | add a b ha hb =>
        change UniversalEnvelopingAlgebra.mkAlgHom K (Sp4 K) (a + b) ∈ S
        rw [map_add]
        exact S.add_mem ha hb
  exact hall u k

-- Right Ore for q1A in AlgA K
private lemma q1A_right_ore (K : Type) [Field K] [CharZero K] (a : AlgA K) (k : ℕ) :
    ∃ (m : ℕ) (b : AlgA K), a * q1A K ^ m = q1A K ^ k * b := by
  let S := oreSubalgebra (K := K) (q1A K)
  have hall : ∀ x : AlgA K, x ∈ S := by
    intro x
    induction x using Quotient.inductionOn' with
    | h p =>
      induction p using FreeAlgebra.induction with
      | grade0 r =>
        change mkA K (algebraMap K _ r) ∈ S
        rw [AlgHom.commutes]
        exact S.algebraMap_mem r
      | grade1 g =>
        change mkA K (FreeAlgebra.ι K g) ∈ S
        rcases g with (i | i) | y
        · fin_cases i
          · dsimp only [Fin.zero_eta]
            apply mem_oreSubalgebra_of_comm
            have h := q1A_comm_jB K (mkB K (FreeAlgebra.ι K (.inl false)))
            simpa [jB_to_A, mkA, mkB] using h
          · dsimp only [Fin.mk_one]
            exact mem_oreSubalgebra_of_comm rfl
        · fin_cases i
          · dsimp only [Fin.zero_eta]
            apply mem_oreSubalgebra_of_comm
            have h := q1A_comm_jB K (mkB K (FreeAlgebra.ι K (.inl true)))
            simpa [jB_to_A, mkA, mkB] using h
          · dsimp only [Fin.mk_one]
            exact mem_oreSubalgebra_of_deg2 (d := 1) (p1A_mul_q1A K) (by simp)
        · apply mem_oreSubalgebra_of_comm
          have h := q1A_comm_jB K (mkB K (FreeAlgebra.ι K (.inr y)))
          simpa [jB_to_A, mkA, mkB] using h
      | add a b ha hb =>
        change mkA K (a + b) ∈ S
        rw [map_add]
        exact S.add_mem ha hb
      | mul a b ha hb =>
        change mkA K (a * b) ∈ S
        rw [map_mul]
        exact S.mul_mem ha hb
  exact hall a k

-- Build Θ_loc : AlgALoc K →ₐ[K] D from any Sp4Partial with comm w y0 = 0
private def mkThetaLoc {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra K D]
    (S : Sp4Partial K D) (hw0 : comm S.w S.y0 = 0) : AlgALoc K →ₐ[K] D :=
  let gFun : GenALoc → D := fun g =>
    match g with
    | .inl (.inl (.inl 0)) => S.q0
    | .inl (.inl (.inl 1)) => S.q1
    | .inl (.inl (.inr 0)) => S.p0
    | .inl (.inl (.inr 1)) => S.p1
    | .inl (.inr 0)        => S.E
    | .inl (.inr 1)        => S.F
    | .inl (.inr 2)        => S.H
    | .inl (.inr 3)        => S.U
    | .inl (.inr 4)        => S.V
    | .inl (.inr 5)        => S.C
    | .inr ()              => S.zi
  RingCon.liftₐ (ringConGen (rALoc_rel K)) (FreeAlgebra.lift K gFun) <| by
    rw [RingCon.ringConGen_le]
    intro a b hab
    change FreeAlgebra.lift K gFun a = FreeAlgebra.lift K gFun b
    rcases hab with ⟨x, y, hxy, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hxy with ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩
      · cases huv with
        | positions i j =>
          fin_cases i <;> fin_cases j <;> simp only [map_mul, FreeAlgebra.lift_ι_apply, gFun]
          · exact (mul_comm_of_comm_zero S.comm_z_q0).symm
          · exact mul_comm_of_comm_zero S.comm_z_q0
        | derivatives i j =>
          fin_cases i <;> fin_cases j <;> simp only [map_mul, FreeAlgebra.lift_ι_apply, gFun]
          · exact (mul_comm_of_comm_zero S.comm_p1_p0).symm
          · exact mul_comm_of_comm_zero S.comm_p1_p0
        | mixed i j =>
          fin_cases i <;> fin_cases j <;>
            simp only [map_mul, map_add, map_one, map_zero, FreeAlgebra.lift_ι_apply, gFun, ↓reduceIte]
          · rw [mul_eq_add_comm, S.comm_p0_q0]
          · rw [if_neg (by decide)]
            simp only [map_zero, add_zero]
            exact (mul_comm_of_comm_zero S.comm_z_p0).symm
          · rw [if_neg (by decide)]
            simp only [map_zero, add_zero]
            exact mul_comm_of_comm_zero S.comm_p1_q0
          · rw [mul_eq_add_comm, S.comm_p1_q1]
      · rcases u with i | i <;> fin_cases i <;> fin_cases v <;>
          simp only [map_mul, FreeAlgebra.lift_ι_apply, gFun]
        · exact mul_comm_of_comm_zero S.comm_q0_E
        · exact mul_comm_of_comm_zero S.comm_q0_F
        · exact mul_comm_of_comm_zero S.comm_q0_H
        · exact mul_comm_of_comm_zero S.comm_q0_U
        · exact mul_comm_of_comm_zero S.comm_q0_V
        · exact (mul_comm_of_comm_zero S.comm_C_q0).symm
        · exact mul_comm_of_comm_zero S.comm_z_E
        · exact mul_comm_of_comm_zero S.comm_z_F
        · exact mul_comm_of_comm_zero S.comm_z_H
        · exact mul_comm_of_comm_zero S.comm_z_U
        · exact mul_comm_of_comm_zero S.comm_z_V
        · exact (mul_comm_of_comm_zero S.comm_C_q1).symm
        · exact mul_comm_of_comm_zero S.comm_p0_E
        · exact mul_comm_of_comm_zero S.comm_p0_F
        · exact mul_comm_of_comm_zero S.comm_p0_H
        · exact mul_comm_of_comm_zero S.comm_p0_U
        · exact mul_comm_of_comm_zero S.comm_p0_V
        · exact (mul_comm_of_comm_zero S.comm_C_p0).symm
        · exact mul_comm_of_comm_zero S.comm_p1_E
        · exact mul_comm_of_comm_zero S.comm_p1_F
        · exact mul_comm_of_comm_zero S.comm_p1_H
        · exact mul_comm_of_comm_zero S.comm_p1_U
        · exact mul_comm_of_comm_zero S.comm_p1_V
        · exact (mul_comm_of_comm_zero S.comm_C_p1).symm
      · rcases huv with ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · fin_cases i <;> simp only [map_mul, FreeAlgebra.lift_ι_apply, gFun]
          · exact mul_comm_of_comm_zero S.comm_C_E
          · exact mul_comm_of_comm_zero S.comm_C_F
          · exact mul_comm_of_comm_zero S.comm_C_H
          · exact mul_comm_of_comm_zero (S.comm_C_U_of_comm_w_y0 hw0)
          · exact mul_comm_of_comm_zero (S.comm_C_V_of_comm_w_y0 hw0)
        · simp only [map_mul, map_add, map_ofNat, FreeAlgebra.lift_ι_apply, gFun]
          rw [mul_eq_add_comm, S.comm_H_E, two_mul]; module
        · simp only [map_mul, map_sub, map_ofNat, FreeAlgebra.lift_ι_apply, gFun]
          rw [mul_eq_add_comm, S.comm_H_F, two_mul]; module
        · simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply, gFun]
          rw [mul_eq_add_comm, S.comm_E_F]
        · simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply, gFun]
          rw [mul_eq_add_comm, S.comm_H_U]
        · simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, gFun]
          rw [mul_eq_add_comm, S.comm_H_V]; abel
        · simp only [map_mul, FreeAlgebra.lift_ι_apply, gFun]
          exact mul_comm_of_comm_zero S.comm_E_U
        · simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply, gFun]
          rw [mul_eq_add_comm, S.comm_E_V]
        · simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply, gFun]
          rw [mul_eq_add_comm, S.comm_F_U]
        · simp only [map_mul, FreeAlgebra.lift_ι_apply, gFun]
          exact mul_comm_of_comm_zero S.comm_F_V
        · simp only [map_mul, map_add, map_sub, map_ofNat, FreeAlgebra.lift_ι_apply, gFun]
          rw [mul_eq_add_comm, S.comm_U_V, two_mul]; module
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, gFun, Sp4Partial.q1]
      exact S.hzi_r
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, gFun, Sp4Partial.q1]
      exact S.hzi_l

private lemma mkThetaLoc_ι {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra K D]
    (S : Sp4Partial K D) (hw0 : comm S.w S.y0 = 0) (g : GenALoc) :
    mkThetaLoc S hw0 (mkALoc K (FreeAlgebra.ι K g)) =
      match g with
      | .inl (.inl (.inl 0)) => S.q0
      | .inl (.inl (.inl 1)) => S.q1
      | .inl (.inl (.inr 0)) => S.p0
      | .inl (.inl (.inr 1)) => S.p1
      | .inl (.inr 0)        => S.E
      | .inl (.inr 1)        => S.F
      | .inl (.inr 2)        => S.H
      | .inl (.inr 3)        => S.U
      | .inl (.inr 4)        => S.V
      | .inl (.inr 5)        => S.C
      | .inr ()              => S.zi := by
  simp [mkThetaLoc, mkALoc]

-- Reverse reconstruction lemmas in ANY Sp4Partial K R:
-- Applying the reverse formulas to S.q0..S.V, S.zi recovers S.z..S.y1, S.w!
private lemma Sp4Partial.rec_x1 {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R]
    (S : Sp4Partial K R) : (-2 : K) • (S.p0 * S.q1) = S.x1 := by
  simp only [Sp4Partial.p0, Sp4Partial.q1, smul_mul_assoc, mul_assoc, S.hzi_l, mul_one, smul_smul]
  norm_num

private lemma Sp4Partial.rec_h1 {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R]
    (S : Sp4Partial K R) : (2 : K) • (S.p1 * S.q1) + S.q0 * S.p0 + S.H = S.h1 := by
  simp only [Sp4Partial.p1, Sp4Partial.q1, smul_mul_assoc, mul_assoc, S.hzi_l, mul_one, smul_smul]
  norm_num; abel

private lemma Sp4Partial.rec_e2 {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R]
    (S : Sp4Partial K R) : S.E * S.zi + S.p0 * S.p0 * S.q1 = S.e2 := by
  have h1 : S.p0 * S.p0 * S.q1 = (4⁻¹ : K) • (S.x1 * S.x1 * S.zi) := by
    have hzx1 : S.zi * S.x1 = S.x1 * S.zi := mul_comm_of_comm_zero S.c_zi_x1
    simp only [Sp4Partial.p0, Sp4Partial.q1, smul_mul_assoc, mul_smul_comm, smul_smul]
    have h2 : S.x1 * S.zi * (S.x1 * S.zi) * S.z = S.x1 * S.x1 * S.zi := by
      calc S.x1 * S.zi * (S.x1 * S.zi) * S.z
          = S.x1 * (S.zi * S.x1) * (S.zi * S.z) := by simp only [mul_assoc]
        _ = S.x1 * (S.x1 * S.zi) * 1 := by rw [hzx1, S.hzi_l]
        _ = S.x1 * S.x1 * S.zi := by simp only [mul_one, mul_assoc]
    rw [h2]; norm_num
  rw [h1]
  simp only [Sp4Partial.E, add_mul, smul_mul_assoc, mul_assoc, S.hzi_r, mul_one]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma Sp4Partial.rec_f2 {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R]
    (S : Sp4Partial K R) : S.F * S.q1 - (4⁻¹ : K) • (S.q0 * S.q0 * S.zi) = S.f2 := by
  simp only [Sp4Partial.F, Sp4Partial.q1, Sp4Partial.q0, add_mul, smul_mul_assoc, mul_assoc,
    S.hzi_l, mul_one]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma Sp4Partial.rec_h2 {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R]
    (S : Sp4Partial K R) : S.H - S.q0 * S.p0 - (2⁻¹ : K) • (1 : R) = S.h2 := by
  simp only [Sp4Partial.H, Sp4Partial.q0, Sp4Partial.p0, mul_smul_comm, mul_assoc]
  apply eq_of_sixteen_smul K
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
  try norm_num
  all_goals module

private lemma Sp4Partial.rec_y0 {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R]
    (S : Sp4Partial K R) :
    S.U * S.zi - S.q0 * S.p0 * S.p0 + S.q0 * S.E * S.zi * S.zi -
      (2⁻¹ : K) • S.p0 - (2 : K) • (S.p0 * S.p1 * S.q1) = S.y0 := by
  apply eq_of_mul_right_unit S.hzi_r
  -- Compare with S.U = S.y0 * S.z - S.x0 * S.e2 - 2⁻¹ • (S.x1 * (S.h1 - S.h2))!
  have h1 : S.U * S.zi * S.z = S.U := by rw [mul_assoc, S.hzi_l, mul_one]
  have h2 : S.q0 * S.E * S.zi * S.zi * S.z - S.q0 * S.p0 * S.p0 * S.z =
      S.x0 * S.e2 - (2⁻¹ : K) • (S.x0 * S.x1 * S.x1 * S.zi) := by
    have hA : S.q0 * S.E * S.zi * S.zi * S.z = S.x0 * (S.E * S.zi) := by
      simp only [Sp4Partial.q0, mul_assoc, S.hzi_l, mul_one]
    have hB : S.q0 * S.p0 * S.p0 * S.z = S.x0 * (S.p0 * S.p0 * S.q1) := by
      simp only [Sp4Partial.q0, Sp4Partial.q1, mul_assoc]
    have hC : S.E * S.zi - S.p0 * S.p0 * S.q1 = S.e2 - (2⁻¹ : K) • (S.x1 * S.x1 * S.zi) := by
      have hrec := S.rec_e2
      have hpp : S.p0 * S.p0 * S.q1 = (4⁻¹ : K) • (S.x1 * S.x1 * S.zi) := by
        have hzx1 : S.zi * S.x1 = S.x1 * S.zi := mul_comm_of_comm_zero S.c_zi_x1
        simp only [Sp4Partial.p0, Sp4Partial.q1, smul_mul_assoc, mul_smul_comm, smul_smul]
        have : S.x1 * S.zi * (S.x1 * S.zi) * S.z = S.x1 * S.x1 * S.zi := by
          calc S.x1 * S.zi * (S.x1 * S.zi) * S.z
              = S.x1 * (S.zi * S.x1) * (S.zi * S.z) := by simp only [mul_assoc]
            _ = S.x1 * (S.x1 * S.zi) * 1 := by rw [hzx1, S.hzi_l]
            _ = S.x1 * S.x1 * S.zi := by simp only [mul_one, mul_assoc]
        rw [this]; norm_num
      calc S.E * S.zi - S.p0 * S.p0 * S.q1
          = (S.E * S.zi + S.p0 * S.p0 * S.q1) - (2 : K) • (S.p0 * S.p0 * S.q1) := by 
            apply eq_of_sixteen_smul K
            simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
            try norm_num
            all_goals module
        _ = S.e2 - (2 : K) • ((4⁻¹ : K) • (S.x1 * S.x1 * S.zi)) := by rw [hrec, hpp]
        _ = S.e2 - (2⁻¹ : K) • (S.x1 * S.x1 * S.zi) := by simp only [smul_smul]; norm_num
    rw [hA, hB, ← mul_sub, hC, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc]
  have h3' : (2 : K) • (S.p0 * S.p1 * S.q1) * S.z + (2⁻¹ : K) • S.p0 * S.z =
      (-(2⁻¹ : K)) • (S.x1 * (S.h1 - S.h2)) - (2⁻¹ : K) • (S.x0 * S.x1 * S.x1 * S.zi) := by
    have h2p1z : (2 : K) • (S.p1 * S.q1) = S.h1 - S.h2 + S.x0 * S.x1 * S.zi - (2⁻¹ : K) • (1 : R) := by
      simp only [Sp4Partial.p1, Sp4Partial.q1, Sp4Partial.H, Sp4Partial.q0, Sp4Partial.p0,
        smul_mul_assoc, mul_smul_comm, mul_assoc, S.hzi_l, mul_one, smul_smul]
      apply eq_of_sixteen_smul K
      simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
      try norm_num
      all_goals module
    have hp0_mul : (2 : K) • (S.p0 * S.p1 * S.q1) * S.z =
        S.p0 * (S.h1 - S.h2 + S.x0 * S.x1 * S.zi - (2⁻¹ : K) • (1 : R)) * S.z := by
      rw [← h2p1z, mul_smul_comm, smul_mul_assoc, mul_assoc S.p0, smul_mul_assoc]
    rw [hp0_mul]
    have hzx1 : S.zi * S.x1 = S.x1 * S.zi := mul_comm_of_comm_zero S.c_zi_x1
    have hzx0 : S.zi * S.x0 = S.x0 * S.zi := mul_comm_of_comm_zero S.c_zi_x0
    have hzih1 : S.zi * S.h1 = S.h1 * S.zi + (2 : K) • S.zi := by
      have := S.c_zi_h1; simp only [comm] at this; rw [← this]; abel
    have hzih2 : S.zi * S.h2 = S.h2 * S.zi := mul_comm_of_comm_zero S.c_zi_h2
    have hx1x0 : S.x1 * S.x0 = S.x0 * S.x1 - (2 : K) • S.z := S.m_x1_x0
    have hm1 : S.x1 * S.zi * S.h1 * S.z = S.x1 * S.h1 + (2 : K) • S.x1 := by
      calc S.x1 * S.zi * S.h1 * S.z
          = S.x1 * (S.zi * S.h1) * S.z := by simp only [mul_assoc]
        _ = S.x1 * (S.h1 * S.zi + (2 : K) • S.zi) * S.z := by rw [hzih1]
        _ = S.x1 * S.h1 * (S.zi * S.z) + (2 : K) • (S.x1 * (S.zi * S.z)) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = S.x1 * S.h1 + (2 : K) • S.x1 := by rw [S.hzi_l, mul_one, mul_one]
    have hm2 : S.x1 * S.zi * S.h2 * S.z = S.x1 * S.h2 := by
      calc S.x1 * S.zi * S.h2 * S.z
          = S.x1 * (S.zi * S.h2) * S.z := by simp only [mul_assoc]
        _ = S.x1 * S.h2 * (S.zi * S.z) := by rw [hzih2]; simp only [mul_assoc]
        _ = S.x1 * S.h2 := by rw [S.hzi_l, mul_one]
    have hm3 : S.x1 * S.zi * (S.x0 * S.x1 * S.zi) * S.z = S.x0 * S.x1 * S.x1 * S.zi - (2 : K) • S.x1 := by
      calc S.x1 * S.zi * (S.x0 * S.x1 * S.zi) * S.z
          = S.x1 * (S.zi * S.x0) * S.x1 * (S.zi * S.z) := by simp only [mul_assoc]
        _ = (S.x1 * S.x0) * (S.zi * S.x1) * 1 := by rw [hzx0, S.hzi_l]; simp only [mul_assoc]
        _ = (S.x0 * S.x1 - (2 : K) • S.z) * (S.x1 * S.zi) := by rw [hx1x0, hzx1, mul_one]
        _ = S.x0 * S.x1 * S.x1 * S.zi - (2 : K) • (S.x1 * (S.z * S.zi)) := by
            rw [sub_mul, smul_mul_assoc, ← mul_assoc, ← mul_assoc, ← S.m_x1_z,
              mul_assoc S.x1 S.z S.zi]
        _ = S.x0 * S.x1 * S.x1 * S.zi - (2 : K) • S.x1 := by rw [S.hzi_r, mul_one]
    have hm4 : S.x1 * S.zi * S.z = S.x1 := by rw [mul_assoc, S.hzi_l, mul_one]
    simp only [Sp4Partial.p0, smul_mul_assoc, mul_add, mul_sub, add_mul, sub_mul,
      mul_smul_comm, mul_one, hm1, hm2, hm3, hm4]
    apply eq_of_sixteen_smul K
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
    try norm_num
    all_goals module
  simp only [sub_mul, add_mul, h1]
  calc S.U - S.q0 * S.p0 * S.p0 * S.z + S.q0 * S.E * S.zi * S.zi * S.z -
        (2⁻¹ : K) • S.p0 * S.z - (2 : K) • (S.p0 * S.p1 * S.q1) * S.z
      = S.U + (S.q0 * S.E * S.zi * S.zi * S.z - S.q0 * S.p0 * S.p0 * S.z) -
          ((2 : K) • (S.p0 * S.p1 * S.q1) * S.z + (2⁻¹ : K) • S.p0 * S.z) := by abel
    _ = S.U + (S.x0 * S.e2 - (2⁻¹ : K) • (S.x0 * S.x1 * S.x1 * S.zi)) -
          ((-(2⁻¹ : K)) • (S.x1 * (S.h1 - S.h2)) - (2⁻¹ : K) • (S.x0 * S.x1 * S.x1 * S.zi)) := by
        rw [h2, h3']
    _ = S.y0 * S.z := by
      simp only [Sp4Partial.U]
      apply eq_of_sixteen_smul K
      simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, smul_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
      try norm_num
      all_goals module

-- Split main theorem into small modular lemmas to keep heartbeats and RAM low!
private lemma pow_mul_inv_pow_eq_one {D : Type} [DivisionRing D] {z : D} (hz : z ≠ 0) :
    ∀ n : ℕ, z ^ n * z⁻¹ ^ n = 1
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc z z⁻¹, mul_inv_cancel₀ hz, one_mul,
        pow_mul_inv_pow_eq_one hz n]

private lemma inv_pow_mul_pow_eq_one {D : Type} [DivisionRing D] {z : D} (hz : z ≠ 0) :
    ∀ n : ℕ, z⁻¹ ^ n * z ^ n = 1
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc z⁻¹ z, inv_mul_cancel₀ hz, one_mul,
        inv_pow_mul_pow_eq_one hz n]

private lemma a_q1_pow_mul_q1i_pow (K : Type) [Field K] [CharZero K] :
    ∀ n : ℕ, a_q1 K ^ n * a_q1i K ^ n = 1
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (a_q1 K) (a_q1i K), a_q1_mul_q1i, one_mul,
        a_q1_pow_mul_q1i_pow K n]

private lemma a_q1i_pow_mul_q1_pow (K : Type) [Field K] [CharZero K] :
    ∀ n : ℕ, a_q1i K ^ n * a_q1 K ^ n = 1
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (a_q1i K) (a_q1 K), a_q1i_mul_q1, one_mul,
        a_q1i_pow_mul_q1_pow K n]

private lemma hlieD_of_hom {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra K D]
    (f : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] D) (i j : Fin 10) :
    comm (f (UniversalEnvelopingAlgebra.ι K (basisMat K i)))
         (f (UniversalEnvelopingAlgebra.ι K (basisMat K j))) =
      f (UniversalEnvelopingAlgebra.ι K ⁅basisMat K i, basisMat K j⁆) := by
  letI : LieRing (UniversalEnvelopingAlgebra K (Sp4 K)) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (UniversalEnvelopingAlgebra K (Sp4 K)) := LieAlgebra.ofAssociativeAlgebra
  simp only [comm, ← map_mul, ← map_sub]
  congr 1
  exact ((UniversalEnvelopingAlgebra.ι K).map_lie (basisMat K i) (basisMat K j)).symm

private noncomputable def sp4PartialOfHom {K D : Type} [Field K] [CharZero K]
    [DivisionRing D] [Algebra K D]
    (f : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] D)
    (hzD : f (UniversalEnvelopingAlgebra.ι K (basisMat K 0)) ≠ 0) : Sp4Partial K D :=
  let gD : Fin 10 → D := fun i => f (UniversalEnvelopingAlgebra.ι K (basisMat K i))
  { z := gD 0
    zi := (gD 0)⁻¹
    x0 := gD 1
    x1 := gD 2
    h1 := gD 3
    e2 := gD 4
    f2 := gD 5
    h2 := gD 6
    y0 := gD 7
    y1 := gD 8
    hzi_l := inv_mul_cancel₀ hzD
    hzi_r := mul_inv_cancel₀ hzD
    c_z_x0 := by rw [hlieD_of_hom]; simp [basisMat, br_Z_x0]
    c_z_x1 := by rw [hlieD_of_hom]; simp [basisMat, br_Z_x1]
    c_z_h1 := by rw [hlieD_of_hom]; simp [basisMat, br_Z_H1, gD]
    c_z_e2 := by rw [hlieD_of_hom]; simp [basisMat, br_Z_E2]
    c_z_f2 := by rw [hlieD_of_hom]; simp [basisMat, br_Z_F2]
    c_z_h2 := by rw [hlieD_of_hom]; simp [basisMat, br_Z_H2]
    c_z_y0 := by rw [hlieD_of_hom]; simp [basisMat, br_Z_y0, gD]
    c_z_y1 := by rw [hlieD_of_hom]; simp [basisMat, br_Z_y1, gD]
    c_x0_x1 := by rw [hlieD_of_hom]; simp [basisMat, br_x0_x1, gD]
    c_x0_h1 := by rw [hlieD_of_hom]; simp [basisMat, br_x0_H1, gD]
    c_x0_e2 := by rw [hlieD_of_hom]; simp [basisMat, br_x0_E2, gD]
    c_x0_f2 := by rw [hlieD_of_hom]; simp [basisMat, br_x0_F2]
    c_x0_h2 := by rw [hlieD_of_hom]; simp [basisMat, br_x0_H2, gD]
    c_x0_y0 := by rw [hlieD_of_hom]; simp [basisMat, br_x0_y0, gD]
    c_x0_y1 := by rw [hlieD_of_hom]; simp [basisMat, br_x0_y1, gD]
    c_x1_h1 := by rw [hlieD_of_hom]; simp [basisMat, br_x1_H1, gD]
    c_x1_e2 := by rw [hlieD_of_hom]; simp [basisMat, br_x1_E2]
    c_x1_f2 := by rw [hlieD_of_hom]; simp [basisMat, br_x1_F2, gD]
    c_x1_h2 := by rw [hlieD_of_hom]; simp [basisMat, br_x1_H2, gD]
    c_x1_y0 := by rw [hlieD_of_hom]; simp [basisMat, br_x1_y0, gD]
    c_x1_y1 := by rw [hlieD_of_hom]; simp [basisMat, br_x1_y1, gD]
    c_h1_e2 := by rw [hlieD_of_hom]; simp [basisMat, br_H1_E2]
    c_h1_f2 := by rw [hlieD_of_hom]; simp [basisMat, br_H1_F2]
    c_h1_h2 := by rw [hlieD_of_hom]; simp [basisMat, br_H1_H2]
    c_h1_y0 := by rw [hlieD_of_hom]; simp [basisMat, br_H1_y0, gD]
    c_h1_y1 := by rw [hlieD_of_hom]; simp [basisMat, br_H1_y1, gD]
    c_e2_f2 := by rw [hlieD_of_hom]; simp [basisMat, br_E2_F2, gD]
    c_e2_h2 := by rw [hlieD_of_hom]; simp [basisMat, br_E2_H2, gD]
    c_e2_y0 := by rw [hlieD_of_hom]; simp [basisMat, br_E2_y0]
    c_e2_y1 := by rw [hlieD_of_hom]; simp [basisMat, br_E2_y1, gD]
    c_f2_h2 := by rw [hlieD_of_hom]; simp [basisMat, br_F2_H2, gD]
    c_f2_y0 := by rw [hlieD_of_hom]; simp [basisMat, br_F2_y0, gD]
    c_f2_y1 := by rw [hlieD_of_hom]; simp [basisMat, br_F2_y1]
    c_h2_y0 := by rw [hlieD_of_hom]; simp [basisMat, br_H2_y0, gD]
    c_h2_y1 := by rw [hlieD_of_hom]; simp [basisMat, br_H2_y1, gD] }

private lemma sp4PartialOfHom_w {K D : Type} [Field K] [CharZero K]
    [DivisionRing D] [Algebra K D]
    (f : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] D)
    (hzD : f (UniversalEnvelopingAlgebra.ι K (basisMat K 0)) ≠ 0) :
    (sp4PartialOfHom f hzD).w = f (UniversalEnvelopingAlgebra.ι K (basisMat K 9)) := by
  simp only [Sp4Partial.w, sp4PartialOfHom, hlieD_of_hom]
  change (-(2⁻¹ : K)) • f (UniversalEnvelopingAlgebra.ι K ⁅my0 K, my1 K⁆) =
    f (UniversalEnvelopingAlgebra.ι K (mW K))
  rw [br_y0_y1 K, map_smul, map_smul, smul_smul]
  norm_num

private lemma sp4PartialOfHom_comm_w_y0 {K D : Type} [Field K] [CharZero K]
    [DivisionRing D] [Algebra K D]
    (f : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] D)
    (hzD : f (UniversalEnvelopingAlgebra.ι K (basisMat K 0)) ≠ 0) :
    comm (sp4PartialOfHom f hzD).w (sp4PartialOfHom f hzD).y0 = 0 := by
  rw [sp4PartialOfHom_w, comm_skew]
  change -comm (f (UniversalEnvelopingAlgebra.ι K (basisMat K 7)))
    (f (UniversalEnvelopingAlgebra.ι K (basisMat K 9))) = 0
  rw [hlieD_of_hom]
  simp [basisMat, br_y0_W]

private lemma thetaLoc_comp_psiALoc {K D : Type} [Field K] [CharZero K]
    [DivisionRing D] [Algebra K D]
    (f : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] D)
    (hzD : f (UniversalEnvelopingAlgebra.ι K (basisMat K 0)) ≠ 0) :
    (mkThetaLoc (sp4PartialOfHom f hzD) (sp4PartialOfHom_comm_w_y0 f hzD)).comp (psiALoc K) = f := by
  let S_D := sp4PartialOfHom f hzD
  let hwD_y0 := sp4PartialOfHom_comm_w_y0 f hzD
  let Θloc := mkThetaLoc S_D hwD_y0
  let gD : Fin 10 → D := fun i => f (UniversalEnvelopingAlgebra.ι K (basisMat K i))
  have hΘloc_gens :
      Θloc (a_q0 K) = S_D.q0 ∧ Θloc (a_q1 K) = S_D.q1 ∧ Θloc (a_p0 K) = S_D.p0 ∧
      Θloc (a_p1 K) = S_D.p1 ∧ Θloc (a_E K) = S_D.E ∧ Θloc (a_F K) = S_D.F ∧
      Θloc (a_H K) = S_D.H ∧ Θloc (a_U K) = S_D.U ∧ Θloc (a_V K) = S_D.V ∧
      Θloc (a_C K) = S_D.C ∧ Θloc (a_q1i K) = S_D.zi := by
    refine ⟨mkThetaLoc_ι S_D hwD_y0 _, mkThetaLoc_ι S_D hwD_y0 _, mkThetaLoc_ι S_D hwD_y0 _,
      mkThetaLoc_ι S_D hwD_y0 _, mkThetaLoc_ι S_D hwD_y0 _, mkThetaLoc_ι S_D hwD_y0 _,
      mkThetaLoc_ι S_D hwD_y0 _, mkThetaLoc_ι S_D hwD_y0 _, mkThetaLoc_ι S_D hwD_y0 _,
      mkThetaLoc_ι S_D hwD_y0 _, mkThetaLoc_ι S_D hwD_y0 _⟩
  have hΘ_psi_basis : ∀ i : Fin 10, Θloc (basisA K i) = gD i := by
    intro i
    fin_cases i
    · exact hΘloc_gens.2.1
    · exact hΘloc_gens.1
    · simp only [basisA, x1_A, ALocModel.x1, AModel, map_smul, map_mul, hΘloc_gens]; exact S_D.rec_x1
    · simp only [basisA, H1_A, ALocModel.H1, AModel, map_add, map_smul, map_mul, hΘloc_gens]; exact S_D.rec_h1
    · simp only [basisA, E2_A, ALocModel.E2, AModel, map_add, map_mul, hΘloc_gens]; exact S_D.rec_e2
    · simp only [basisA, F2_A, ALocModel.F2, AModel, map_sub, map_smul, map_mul, hΘloc_gens]; exact S_D.rec_f2
    · simp only [basisA, H2_A, ALocModel.H2, AModel, map_sub, map_smul, map_mul, map_one, hΘloc_gens]; exact S_D.rec_h2
    · simp only [basisA, y0_A, ALocModel.y0, AModel, map_sub, map_add, map_smul, map_mul, hΘloc_gens]; exact S_D.rec_y0
    · have hF : Θloc (basisA K 5) = gD 5 := by
        simp only [basisA, F2_A, ALocModel.F2, AModel, map_sub, map_smul, map_mul, hΘloc_gens]; exact S_D.rec_f2
      have hY0 : Θloc (basisA K 7) = gD 7 := by
        simp only [basisA, y0_A, ALocModel.y0, AModel, map_sub, map_add, map_smul, map_mul, hΘloc_gens]; exact S_D.rec_y0
      change Θloc (y1_A K) = gD 8
      rw [← A_c_f2_y0 K]
      simp only [comm, map_sub, map_mul]
      change comm (Θloc (basisA K 5)) (Θloc (basisA K 7)) = gD 8
      rw [hF, hY0, hlieD_of_hom]
      simp [basisMat, br_F2_y0, gD]
    · have hY0 : Θloc (basisA K 7) = gD 7 := by
        simp only [basisA, y0_A, ALocModel.y0, AModel, map_sub, map_add, map_smul, map_mul, hΘloc_gens]; exact S_D.rec_y0
      have hY1 : Θloc (basisA K 8) = gD 8 := by
        have hF : Θloc (basisA K 5) = gD 5 := by
          simp only [basisA, F2_A, ALocModel.F2, AModel, map_sub, map_smul, map_mul, hΘloc_gens]; exact S_D.rec_f2
        change Θloc (y1_A K) = gD 8
        rw [← A_c_f2_y0 K]
        simp only [comm, map_sub, map_mul]
        change comm (Θloc (basisA K 5)) (Θloc (basisA K 7)) = gD 8
        rw [hF, hY0, hlieD_of_hom]
        simp [basisMat, br_F2_y0, gD]
      change Θloc (W_A K) = gD 9
      simp only [W_A, ALocModel.W, Sp4Partial.w, ALocModel.toSp4Partial, AModel, comm, map_smul, map_sub, map_mul]
      change (-(2⁻¹ : K)) • comm (Θloc (basisA K 7)) (Θloc (basisA K 8)) = gD 9
      rw [hY0, hY1]
      exact sp4PartialOfHom_w f hzD
  letI : LieRing D := LieRing.ofAssociativeRing
  letI : LieAlgebra K D := LieAlgebra.ofAssociativeAlgebra
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro M
  change Θloc (psiALoc K (UniversalEnvelopingAlgebra.ι K M)) = f (UniversalEnvelopingAlgebra.ι K M)
  rw [sp4_eq_sum K M, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, psiALoc_basis, hΘ_psi_basis i]
  rfl

private noncomputable def szSubalgebra {K D : Type} [Field K] [CharZero K]
    [DivisionRing D] [Algebra K D]
    (f : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] D)
    (hzD : f (UniversalEnvelopingAlgebra.ι K (basisMat K 0)) ≠ 0) : Subalgebra K D :=
  let ιU := UniversalEnvelopingAlgebra.ι K (L := Sp4 K)
  let zD := f (ιU (mZ K))
  let ziD := zD⁻¹
  have hfZ : f (UniversalEnvelopingAlgebra.ι K (mZ K)) = zD := rfl
  have hfZ' : f (ιU (mZ K)) = zD := rfl
  have hz_zi_pow : ∀ n : ℕ, zD ^ n * ziD ^ n = 1 := pow_mul_inv_pow_eq_one hzD
  have hzi_z_pow : ∀ n : ℕ, ziD ^ n * zD ^ n = 1 := inv_pow_mul_pow_eq_one hzD
  { carrier := {d : D | ∃ (u : UniversalEnvelopingAlgebra K (Sp4 K)) (k : ℕ), d = f u * ziD ^ k}
    zero_mem' := ⟨0, 0, by simp⟩
    add_mem' := by
      rintro d1 d2 ⟨u1, k1, rfl⟩ ⟨u2, k2, rfl⟩
      refine ⟨u1 * ιU (mZ K) ^ k2 + u2 * ιU (mZ K) ^ k1, k1 + k2, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, add_mul, hfZ']
      have hzinv : ∀ a b : ℕ, zD ^ b * ziD ^ (a + b) = ziD ^ a := fun a b => by
        rw [add_comm, pow_add, ← mul_assoc, hz_zi_pow, one_mul]
      have hzinv2 : ∀ a b : ℕ, zD ^ a * ziD ^ (a + b) = ziD ^ b := fun a b => by
        rw [pow_add, ← mul_assoc, hz_zi_pow, one_mul]
      rw [mul_assoc (f u1), hzinv k1 k2, mul_assoc (f u2), hzinv2 k1 k2]
    mul_mem' := by
      rintro d1 d2 ⟨u1, k1, rfl⟩ ⟨u2, k2, rfl⟩
      rcases uZ_right_ore K u2 k1 with ⟨m, v, hmv⟩
      refine ⟨u1 * v, m + k2, ?_⟩
      have h1 : f u2 * zD ^ m = zD ^ k1 * f v := by
        simpa only [map_mul, map_pow, hfZ] using congrArg f hmv
      have h2 : ziD ^ k1 * f u2 = f v * ziD ^ m := by
        calc ziD ^ k1 * f u2
            = ziD ^ k1 * (f u2 * (zD ^ m * ziD ^ m)) := by rw [hz_zi_pow, mul_one]
          _ = ziD ^ k1 * (f u2 * zD ^ m) * ziD ^ m := by simp only [mul_assoc]
          _ = ziD ^ k1 * (zD ^ k1 * f v) * ziD ^ m := by rw [h1]
          _ = (ziD ^ k1 * zD ^ k1) * f v * ziD ^ m := by simp only [mul_assoc]
          _ = f v * ziD ^ m := by rw [hzi_z_pow, one_mul]
      calc f u1 * ziD ^ k1 * (f u2 * ziD ^ k2)
          = f u1 * (ziD ^ k1 * f u2) * ziD ^ k2 := by simp only [mul_assoc]
        _ = f u1 * (f v * ziD ^ m) * ziD ^ k2 := by rw [h2]
        _ = f (u1 * v) * ziD ^ (m + k2) := by rw [map_mul, pow_add]; simp only [mul_assoc]
    algebraMap_mem' := fun r => ⟨algebraMap K _ r, 0, by simp [AlgHom.commutes]⟩ }

private lemma psiDOfHom_wd {K D : Type} [Field K] [CharZero K]
    [DivisionRing D] [Algebra K D]
    (f : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] D)
    (hf_inj : Function.Injective f)
    (hzD : f (UniversalEnvelopingAlgebra.ι K (basisMat K 0)) ≠ 0)
    {u1 u2 : UniversalEnvelopingAlgebra K (Sp4 K)} {k1 k2 : ℕ}
    (heq : f u1 * (f (UniversalEnvelopingAlgebra.ι K (mZ K)))⁻¹ ^ k1 =
           f u2 * (f (UniversalEnvelopingAlgebra.ι K (mZ K)))⁻¹ ^ k2) :
    psiALoc K u1 * a_q1i K ^ k1 = psiALoc K u2 * a_q1i K ^ k2 := by
  let ιU := UniversalEnvelopingAlgebra.ι K (L := Sp4 K)
  let zD := f (ιU (mZ K))
  let ziD := zD⁻¹
  have hpsiZ : psiALoc K (ιU (mZ K)) = a_q1 K := psiALoc_basis K 0
  have hzi_z_pow : ∀ n : ℕ, ziD ^ n * zD ^ n = 1 := inv_pow_mul_pow_eq_one hzD
  have ha_q1_q1i_pow : ∀ n : ℕ, a_q1 K ^ n * a_q1i K ^ n = 1 := a_q1_pow_mul_q1i_pow K
  change f u1 * ziD ^ k1 = f u2 * ziD ^ k2 at heq
  have hmul : f (u1 * ιU (mZ K) ^ k2) = f (u2 * ιU (mZ K) ^ k1) := by
    have hr1 : ziD ^ k1 * zD ^ (k1 + k2) = zD ^ k2 := by
      rw [pow_add, ← mul_assoc, hzi_z_pow, one_mul]
    have hr2 : ziD ^ k2 * zD ^ (k1 + k2) = zD ^ k1 := by
      rw [add_comm, pow_add, ← mul_assoc, hzi_z_pow, one_mul]
    have h3 := congrArg (· * zD ^ (k1 + k2)) heq
    simp only [mul_assoc, hr1, hr2] at h3
    rw [map_mul, map_mul, map_pow, map_pow]
    exact h3
  have hu : u1 * ιU (mZ K) ^ k2 = u2 * ιU (mZ K) ^ k1 := hf_inj hmul
  have hpsi := congrArg (psiALoc K) hu
  simp only [map_mul, map_pow, hpsiZ] at hpsi
  have h4 := congrArg (· * a_q1i K ^ (k1 + k2)) hpsi
  have ha1 : a_q1 K ^ k2 * a_q1i K ^ (k1 + k2) = a_q1i K ^ k1 := by
    rw [add_comm, pow_add, ← mul_assoc, ha_q1_q1i_pow, one_mul]
  have ha2 : a_q1 K ^ k1 * a_q1i K ^ (k1 + k2) = a_q1i K ^ k2 := by
    rw [pow_add, ← mul_assoc, ha_q1_q1i_pow, one_mul]
  simpa only [mul_assoc, ha1, ha2] using h4

private noncomputable def psiDOfHom {K D : Type} [Field K] [CharZero K]
    [DivisionRing D] [Algebra K D]
    (f : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] D)
    (hf_inj : Function.Injective f)
    (hzD : f (UniversalEnvelopingAlgebra.ι K (basisMat K 0)) ≠ 0) :
    szSubalgebra f hzD →ₐ[K] AlgALoc K :=
  let ιU := UniversalEnvelopingAlgebra.ι K (L := Sp4 K)
  let zD := f (ιU (mZ K))
  let ziD := zD⁻¹
  have hfZ : f (UniversalEnvelopingAlgebra.ι K (mZ K)) = zD := rfl
  have hfZ' : f (ιU (mZ K)) = zD := rfl
  have hpsiZ : psiALoc K (UniversalEnvelopingAlgebra.ι K (mZ K)) = a_q1 K := psiALoc_basis K 0
  have hpsiZ' : psiALoc K (ιU (mZ K)) = a_q1 K := psiALoc_basis K 0
  have hz_zi_pow : ∀ n : ℕ, zD ^ n * ziD ^ n = 1 := pow_mul_inv_pow_eq_one hzD
  have hzi_z_pow : ∀ n : ℕ, ziD ^ n * zD ^ n = 1 := inv_pow_mul_pow_eq_one hzD
  have ha_q1_q1i_pow : ∀ n : ℕ, a_q1 K ^ n * a_q1i K ^ n = 1 := a_q1_pow_mul_q1i_pow K
  have ha_q1i_q1_pow : ∀ n : ℕ, a_q1i K ^ n * a_q1 K ^ n = 1 := a_q1i_pow_mul_q1_pow K
  let ψDfun : szSubalgebra f hzD → AlgALoc K := fun d =>
    psiALoc K d.2.choose * a_q1i K ^ d.2.choose_spec.choose
  have hψD_eq : ∀ (d : szSubalgebra f hzD) (u : UniversalEnvelopingAlgebra K (Sp4 K)) (k : ℕ),
      d.1 = f u * ziD ^ k → ψDfun d = psiALoc K u * a_q1i K ^ k := fun d u k hdu =>
    psiDOfHom_wd f hf_inj hzD (d.2.choose_spec.choose_spec.symm.trans hdu)
  { toFun := ψDfun
    map_one' := by rw [hψD_eq 1 1 0 (by simp), map_one, pow_zero, mul_one]
    map_zero' := by rw [hψD_eq 0 0 0 (by simp), map_zero, zero_mul]
    map_add' := by
      rintro ⟨d1, u1, k1, rfl⟩ ⟨d2, u2, k2, rfl⟩
      have h1 : ψDfun ⟨f u1 * ziD ^ k1, ⟨u1, k1, rfl⟩⟩ = psiALoc K u1 * a_q1i K ^ k1 :=
        hψD_eq _ u1 k1 rfl
      have h2 : ψDfun ⟨f u2 * ziD ^ k2, ⟨u2, k2, rfl⟩⟩ = psiALoc K u2 * a_q1i K ^ k2 :=
        hψD_eq _ u2 k2 rfl
      have hsum : f u1 * ziD ^ k1 + f u2 * ziD ^ k2 =
          f (u1 * ιU (mZ K) ^ k2 + u2 * ιU (mZ K) ^ k1) * ziD ^ (k1 + k2) := by
        rw [map_add, map_mul, map_mul, map_pow, map_pow, add_mul, hfZ']
        have hz1 : zD ^ k2 * ziD ^ (k1 + k2) = ziD ^ k1 := by
          rw [add_comm, pow_add, ← mul_assoc, hz_zi_pow, one_mul]
        have hz2 : zD ^ k1 * ziD ^ (k1 + k2) = ziD ^ k2 := by
          rw [pow_add, ← mul_assoc, hz_zi_pow, one_mul]
        rw [mul_assoc (f u1), hz1, mul_assoc (f u2), hz2]
      rw [h1, h2, hψD_eq _ _ _ hsum, map_add, map_mul, map_mul, map_pow, map_pow, add_mul, hpsiZ']
      have ha1 : a_q1 K ^ k2 * a_q1i K ^ (k1 + k2) = a_q1i K ^ k1 := by
        rw [add_comm, pow_add, ← mul_assoc, ha_q1_q1i_pow, one_mul]
      have ha2 : a_q1 K ^ k1 * a_q1i K ^ (k1 + k2) = a_q1i K ^ k2 := by
        rw [pow_add, ← mul_assoc, ha_q1_q1i_pow, one_mul]
      rw [mul_assoc (psiALoc K u1), ha1, mul_assoc (psiALoc K u2), ha2]
    map_mul' := by
      rintro ⟨d1, u1, k1, rfl⟩ ⟨d2, u2, k2, rfl⟩
      have h1 : ψDfun ⟨f u1 * ziD ^ k1, ⟨u1, k1, rfl⟩⟩ = psiALoc K u1 * a_q1i K ^ k1 :=
        hψD_eq _ u1 k1 rfl
      have h2 : ψDfun ⟨f u2 * ziD ^ k2, ⟨u2, k2, rfl⟩⟩ = psiALoc K u2 * a_q1i K ^ k2 :=
        hψD_eq _ u2 k2 rfl
      rcases uZ_right_ore K u2 k1 with ⟨m, v, hmv⟩
      have hprodD : f u1 * ziD ^ k1 * (f u2 * ziD ^ k2) = f (u1 * v) * ziD ^ (m + k2) := by
        have hf1 : f u2 * zD ^ m = zD ^ k1 * f v := by
          simpa only [map_mul, map_pow, hfZ] using congrArg f hmv
        have hf2 : ziD ^ k1 * f u2 = f v * ziD ^ m := by
          calc ziD ^ k1 * f u2 = ziD ^ k1 * (f u2 * (zD ^ m * ziD ^ m)) := by rw [hz_zi_pow, mul_one]
            _ = ziD ^ k1 * (f u2 * zD ^ m) * ziD ^ m := by simp only [mul_assoc]
            _ = ziD ^ k1 * (zD ^ k1 * f v) * ziD ^ m := by rw [hf1]
            _ = (ziD ^ k1 * zD ^ k1) * f v * ziD ^ m := by simp only [mul_assoc]
            _ = f v * ziD ^ m := by rw [hzi_z_pow, one_mul]
        calc f u1 * ziD ^ k1 * (f u2 * ziD ^ k2)
            = f u1 * (ziD ^ k1 * f u2) * ziD ^ k2 := by simp only [mul_assoc]
          _ = f u1 * (f v * ziD ^ m) * ziD ^ k2 := by rw [hf2]
          _ = f (u1 * v) * ziD ^ (m + k2) := by rw [map_mul, pow_add]; simp only [mul_assoc]
      have hprodA : a_q1i K ^ k1 * psiALoc K u2 = psiALoc K v * a_q1i K ^ m := by
        have hp1 : psiALoc K u2 * a_q1 K ^ m = a_q1 K ^ k1 * psiALoc K v := by
          simpa only [map_mul, map_pow, hpsiZ] using congrArg (psiALoc K) hmv
        calc a_q1i K ^ k1 * psiALoc K u2
            = a_q1i K ^ k1 * (psiALoc K u2 * (a_q1 K ^ m * a_q1i K ^ m)) := by rw [ha_q1_q1i_pow, mul_one]
          _ = a_q1i K ^ k1 * (psiALoc K u2 * a_q1 K ^ m) * a_q1i K ^ m := by simp only [mul_assoc]
          _ = a_q1i K ^ k1 * (a_q1 K ^ k1 * psiALoc K v) * a_q1i K ^ m := by rw [hp1]
          _ = (a_q1i K ^ k1 * a_q1 K ^ k1) * psiALoc K v * a_q1i K ^ m := by simp only [mul_assoc]
          _ = psiALoc K v * a_q1i K ^ m := by rw [ha_q1i_q1_pow, one_mul]
      rw [h1, h2, hψD_eq _ _ _ hprodD, map_mul, pow_add]
      calc psiALoc K u1 * psiALoc K v * (a_q1i K ^ m * a_q1i K ^ k2)
          = psiALoc K u1 * (psiALoc K v * a_q1i K ^ m) * a_q1i K ^ k2 := by simp only [mul_assoc]
        _ = psiALoc K u1 * (a_q1i K ^ k1 * psiALoc K u2) * a_q1i K ^ k2 := by rw [hprodA]
        _ = psiALoc K u1 * a_q1i K ^ k1 * (psiALoc K u2 * a_q1i K ^ k2) := by simp only [mul_assoc]
    commutes' := fun r => by
      rw [hψD_eq _ (algebraMap K _ r) 0 (by simp [AlgHom.commutes]), AlgHom.commutes, pow_zero, mul_one] }

private lemma psiDOfHom_eq {K D : Type} [Field K] [CharZero K]
    [DivisionRing D] [Algebra K D]
    (f : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] D)
    (hf_inj : Function.Injective f)
    (hzD : f (UniversalEnvelopingAlgebra.ι K (basisMat K 0)) ≠ 0)
    (d : szSubalgebra f hzD) (u : UniversalEnvelopingAlgebra K (Sp4 K)) (k : ℕ)
    (hdu : d.1 = f u * (f (UniversalEnvelopingAlgebra.ι K (mZ K)))⁻¹ ^ k) :
    psiDOfHom f hf_inj hzD d = psiALoc K u * a_q1i K ^ k :=
  psiDOfHom_wd f hf_inj hzD (d.2.choose_spec.choose_spec.symm.trans hdu)

private lemma thetaLoc_injective {K D : Type} [Field K] [CharZero K]
    [DivisionRing D] [Algebra K D]
    (f : UniversalEnvelopingAlgebra K (Sp4 K) →ₐ[K] D)
    (hf_inj : Function.Injective f)
    (hzD : f (UniversalEnvelopingAlgebra.ι K (basisMat K 0)) ≠ 0) :
    Function.Injective (mkThetaLoc (sp4PartialOfHom f hzD) (sp4PartialOfHom_comm_w_y0 f hzD)) := by
  let ιU := UniversalEnvelopingAlgebra.ι K (L := Sp4 K)
  let gD : Fin 10 → D := fun i => f (ιU (basisMat K i))
  let S_D := sp4PartialOfHom f hzD
  let hwD_y0 := sp4PartialOfHom_comm_w_y0 f hzD
  let Θloc := mkThetaLoc S_D hwD_y0
  let zD := gD 0
  let ziD := zD⁻¹
  let hSZ_sub := szSubalgebra f hzD
  let ψD := psiDOfHom f hf_inj hzD
  have hmem_gD : ∀ i : Fin 10, gD i ∈ hSZ_sub := fun i => ⟨ιU (basisMat K i), 0, by simp [gD]⟩
  have hmem_ziD : ziD ∈ hSZ_sub := ⟨1, 1, by rw [map_one, one_mul, pow_one]; rfl⟩
  have hmem_p0 : S_D.p0 ∈ hSZ_sub := hSZ_sub.smul_mem (hSZ_sub.mul_mem (hmem_gD 2) hmem_ziD) _
  have hmem_H : S_D.H ∈ hSZ_sub :=
    hSZ_sub.add_mem (hSZ_sub.sub_mem (hSZ_sub.smul_mem hSZ_sub.one_mem _)
      (hSZ_sub.smul_mem (hSZ_sub.mul_mem (hSZ_sub.mul_mem (hmem_gD 1) (hmem_gD 2)) hmem_ziD) _)) (hmem_gD 6)
  have hmem_p1 : S_D.p1 ∈ hSZ_sub :=
    hSZ_sub.smul_mem (hSZ_sub.mul_mem (hSZ_sub.sub_mem (hSZ_sub.sub_mem (hmem_gD 3)
      (hSZ_sub.mul_mem (hmem_gD 1) hmem_p0)) hmem_H) hmem_ziD) _
  have hmem_E : S_D.E ∈ hSZ_sub :=
    hSZ_sub.add_mem (hSZ_sub.smul_mem (hSZ_sub.mul_mem (hmem_gD 2) (hmem_gD 2)) _)
      (hSZ_sub.mul_mem (hmem_gD 4) (hmem_gD 0))
  have hmem_F : S_D.F ∈ hSZ_sub :=
    hSZ_sub.add_mem (hSZ_sub.smul_mem (hSZ_sub.mul_mem (hSZ_sub.mul_mem
      (hSZ_sub.mul_mem (hmem_gD 1) (hmem_gD 1)) hmem_ziD) hmem_ziD) _)
      (hSZ_sub.mul_mem (hmem_gD 5) hmem_ziD)
  have hmem_U : S_D.U ∈ hSZ_sub :=
    hSZ_sub.sub_mem (hSZ_sub.sub_mem (hSZ_sub.mul_mem (hmem_gD 7) (hmem_gD 0))
      (hSZ_sub.mul_mem (hmem_gD 1) (hmem_gD 4)))
      (hSZ_sub.smul_mem (hSZ_sub.mul_mem (hmem_gD 2) (hSZ_sub.sub_mem (hmem_gD 3) (hmem_gD 6))) _)
  have hmem_V : S_D.V ∈ hSZ_sub :=
    hSZ_sub.add_mem (hSZ_sub.add_mem (hmem_gD 8)
      (hSZ_sub.smul_mem (hSZ_sub.mul_mem (hSZ_sub.mul_mem (hmem_gD 1)
        (hSZ_sub.add_mem (hmem_gD 3) (hmem_gD 6))) hmem_ziD) _))
      (hSZ_sub.mul_mem (hSZ_sub.mul_mem (hmem_gD 2) (hmem_gD 5)) hmem_ziD)
  have hmem_C : S_D.C ∈ hSZ_sub := by
    have hWmem : S_D.w ∈ hSZ_sub := by rw [sp4PartialOfHom_w]; exact hmem_gD 9
    exact hSZ_sub.add_mem (hSZ_sub.add_mem (hSZ_sub.sub_mem (hSZ_sub.add_mem (hSZ_sub.add_mem
      (hSZ_sub.add_mem (hSZ_sub.add_mem (hSZ_sub.smul_mem hSZ_sub.one_mem _)
        (hSZ_sub.mul_mem (hmem_gD 1) (hmem_gD 7)))
        (hSZ_sub.mul_mem (hmem_gD 2) (hmem_gD 8)))
        (hSZ_sub.smul_mem (hSZ_sub.mul_mem (hmem_gD 3) (hmem_gD 3)) _))
        (hSZ_sub.smul_mem (hSZ_sub.mul_mem (hmem_gD 4) (hmem_gD 5)) _))
        (hmem_gD 6))
        (hSZ_sub.smul_mem (hSZ_sub.mul_mem (hmem_gD 6) (hmem_gD 6)) _))
        (hSZ_sub.smul_mem (hSZ_sub.mul_mem hWmem (hmem_gD 0)) _)
  have hΘloc_mem : ∀ x : AlgALoc K, Θloc x ∈ hSZ_sub := by
    intro x
    induction x using Quotient.inductionOn' with
    | h p =>
      induction p using FreeAlgebra.induction with
      | grade0 r =>
        change Θloc (algebraMap K _ r) ∈ hSZ_sub
        rw [AlgHom.commutes]
        exact hSZ_sub.algebraMap_mem r
      | grade1 g =>
        change mkThetaLoc S_D hwD_y0 (mkALoc K (FreeAlgebra.ι K g)) ∈ hSZ_sub
        rw [mkThetaLoc_ι]
        rcases g with ((i | i) | y) | ⟨⟩
        · fin_cases i
          · exact hmem_gD 1
          · exact hmem_gD 0
        · fin_cases i
          · exact hmem_p0
          · exact hmem_p1
        · fin_cases y
          · exact hmem_E
          · exact hmem_F
          · exact hmem_H
          · exact hmem_U
          · exact hmem_V
          · exact hmem_C
        · exact hmem_ziD
      | add a b ha hb =>
        change Θloc (mkALoc K (a + b)) ∈ hSZ_sub
        rw [map_add, map_add]; exact hSZ_sub.add_mem ha hb
      | mul a b ha hb =>
        change Θloc (mkALoc K (a * b)) ∈ hSZ_sub
        rw [map_mul, map_mul]; exact hSZ_sub.mul_mem ha hb
  let ΘlocSub : AlgALoc K →ₐ[K] hSZ_sub := Θloc.codRestrict hSZ_sub hΘloc_mem
  have hψD_gD : ∀ i : Fin 10, ψD ⟨gD i, hmem_gD i⟩ = basisA K i := fun i => by
    change psiDOfHom f hf_inj hzD ⟨gD i, hmem_gD i⟩ = basisA K i
    rw [psiDOfHom_eq f hf_inj hzD _ (ιU (basisMat K i)) 0 (by simp [gD]), pow_zero, mul_one,
      psiALoc_basis]
  have hψD_ziD : ψD ⟨ziD, hmem_ziD⟩ = a_q1i K := by
    change psiDOfHom f hf_inj hzD ⟨ziD, hmem_ziD⟩ = a_q1i K
    rw [psiDOfHom_eq f hf_inj hzD _ 1 1 (by rw [map_one, one_mul, pow_one]; rfl), map_one, one_mul, pow_one]
  have hψD_p0 : ψD ⟨S_D.p0, hmem_p0⟩ = a_p0 K := by
    have h : (⟨S_D.p0, hmem_p0⟩ : hSZ_sub) =
        (-(2⁻¹ : K)) • (⟨gD 2, hmem_gD 2⟩ * ⟨ziD, hmem_ziD⟩) := rfl
    rw [h, map_smul, map_mul, hψD_gD 2, hψD_ziD]
    exact rt_p0 K
  have hψD_H : ψD ⟨S_D.H, hmem_H⟩ = a_H K := by
    have h : (⟨S_D.H, hmem_H⟩ : hSZ_sub) =
        (2⁻¹ : K) • (1 : hSZ_sub) -
        (2⁻¹ : K) • (⟨gD 1, hmem_gD 1⟩ * ⟨gD 2, hmem_gD 2⟩ * ⟨ziD, hmem_ziD⟩) +
        ⟨gD 6, hmem_gD 6⟩ := rfl
    rw [h, map_add, map_sub, map_smul, map_one, map_smul, map_mul, map_mul,
      hψD_gD 1, hψD_gD 2, hψD_ziD, hψD_gD 6]
    exact rt_H K
  have hψD_p1 : ψD ⟨S_D.p1, hmem_p1⟩ = a_p1 K := by
    have h : (⟨S_D.p1, hmem_p1⟩ : hSZ_sub) =
        (2⁻¹ : K) • ((⟨gD 3, hmem_gD 3⟩ - ⟨gD 1, hmem_gD 1⟩ * ⟨S_D.p0, hmem_p0⟩ -
          ⟨S_D.H, hmem_H⟩) * ⟨ziD, hmem_ziD⟩) := rfl
    rw [h, map_smul, map_mul, map_sub, map_sub, map_mul, hψD_gD 3, hψD_gD 1, hψD_p0, hψD_H,
      hψD_ziD, ← rt_p0 K, ← rt_H K]
    exact rt_p1 K
  have hψD_E : ψD ⟨S_D.E, hmem_E⟩ = a_E K := by
    have h : (⟨S_D.E, hmem_E⟩ : hSZ_sub) =
        (-(4⁻¹ : K)) • (⟨gD 2, hmem_gD 2⟩ * ⟨gD 2, hmem_gD 2⟩) +
        ⟨gD 4, hmem_gD 4⟩ * ⟨gD 0, hmem_gD 0⟩ := rfl
    rw [h, map_add, map_smul, map_mul, map_mul, hψD_gD 2, hψD_gD 4, hψD_gD 0]
    exact rt_E K
  have hψD_F : ψD ⟨S_D.F, hmem_F⟩ = a_F K := by
    have h : (⟨S_D.F, hmem_F⟩ : hSZ_sub) =
        (4⁻¹ : K) • (⟨gD 1, hmem_gD 1⟩ * ⟨gD 1, hmem_gD 1⟩ * ⟨ziD, hmem_ziD⟩ * ⟨ziD, hmem_ziD⟩) +
        ⟨gD 5, hmem_gD 5⟩ * ⟨ziD, hmem_ziD⟩ := rfl
    rw [h, map_add, map_smul, map_mul, map_mul, map_mul, map_mul, hψD_gD 1, hψD_ziD, hψD_gD 5]
    exact rt_F K
  have hψD_U : ψD ⟨S_D.U, hmem_U⟩ = a_U K := by
    have h : (⟨S_D.U, hmem_U⟩ : hSZ_sub) =
        ⟨gD 7, hmem_gD 7⟩ * ⟨gD 0, hmem_gD 0⟩ - ⟨gD 1, hmem_gD 1⟩ * ⟨gD 4, hmem_gD 4⟩ -
        (2⁻¹ : K) • (⟨gD 2, hmem_gD 2⟩ * (⟨gD 3, hmem_gD 3⟩ - ⟨gD 6, hmem_gD 6⟩)) := rfl
    rw [h, map_sub, map_sub, map_smul, map_mul, map_mul, map_mul, map_sub,
      hψD_gD 7, hψD_gD 0, hψD_gD 1, hψD_gD 4, hψD_gD 2, hψD_gD 3, hψD_gD 6]
    exact rt_U K
  have hψD_V : ψD ⟨S_D.V, hmem_V⟩ = a_V K := by
    have h : (⟨S_D.V, hmem_V⟩ : hSZ_sub) =
        ⟨gD 8, hmem_gD 8⟩ +
        (2⁻¹ : K) • (⟨gD 1, hmem_gD 1⟩ * (⟨gD 3, hmem_gD 3⟩ + ⟨gD 6, hmem_gD 6⟩) * ⟨ziD, hmem_ziD⟩) +
        ⟨gD 2, hmem_gD 2⟩ * ⟨gD 5, hmem_gD 5⟩ * ⟨ziD, hmem_ziD⟩ := rfl
    rw [h, map_add, map_add, map_smul, map_mul, map_mul, map_add, map_mul, map_mul,
      hψD_gD 8, hψD_gD 1, hψD_gD 3, hψD_gD 6, hψD_ziD, hψD_gD 2, hψD_gD 5]
    exact rt_V K
  have hψD_C : ψD ⟨S_D.C, hmem_C⟩ = a_C K := by
    have h : (⟨S_D.C, hmem_C⟩ : hSZ_sub) =
        (5 / 4 : K) • (1 : hSZ_sub) +
        ⟨gD 1, hmem_gD 1⟩ * ⟨gD 7, hmem_gD 7⟩ +
        ⟨gD 2, hmem_gD 2⟩ * ⟨gD 8, hmem_gD 8⟩ +
        (2⁻¹ : K) • (⟨gD 3, hmem_gD 3⟩ * ⟨gD 3, hmem_gD 3⟩) +
        (2 : K) • (⟨gD 4, hmem_gD 4⟩ * ⟨gD 5, hmem_gD 5⟩) -
        ⟨gD 6, hmem_gD 6⟩ +
        (2⁻¹ : K) • (⟨gD 6, hmem_gD 6⟩ * ⟨gD 6, hmem_gD 6⟩) +
        (2 : K) • (⟨gD 9, hmem_gD 9⟩ * ⟨gD 0, hmem_gD 0⟩) := by
      apply Subtype.ext
      change S_D.C = (5 / 4 : K) • (1 : D) + gD 1 * gD 7 + gD 2 * gD 8 +
        (2⁻¹ : K) • (gD 3 * gD 3) + (2 : K) • (gD 4 * gD 5) - gD 6 +
        (2⁻¹ : K) • (gD 6 * gD 6) + (2 : K) • (gD 9 * gD 0)
      unfold Sp4Partial.C
      have hw : S_D.w = gD 9 := sp4PartialOfHom_w f hzD
      rw [hw]
      rfl
    rw [h, map_add, map_add, map_sub, map_add, map_add, map_add, map_add,
      map_smul, map_one, map_smul, map_smul, map_smul, map_smul,
      map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      hψD_gD 1, hψD_gD 7, hψD_gD 2, hψD_gD 8, hψD_gD 3, hψD_gD 4, hψD_gD 5,
      hψD_gD 6, hψD_gD 9, hψD_gD 0]
    exact rt_C K
  have hleft_inv : ψD.comp ΘlocSub = AlgHom.id K (AlgALoc K) := by
    apply RingCon.Quotient.hom_extₐ
    apply FreeAlgebra.hom_ext
    funext g
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply]
    change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K g))) = mkALoc K (FreeAlgebra.ι K g)
    have hsub : ∀ (g' : GenALoc) (y : hSZ_sub), Θloc (mkALoc K (FreeAlgebra.ι K g')) = y.1 →
        ΘlocSub (mkALoc K (FreeAlgebra.ι K g')) = y := fun _ _ h => Subtype.ext h
    match g with
    | .inl (.inl (.inl ⟨0, _⟩)) =>
      change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K (.inl (.inl (.inl 0)))))) = a_q0 K
      rw [hsub _ ⟨gD 1, hmem_gD 1⟩ (mkThetaLoc_ι S_D hwD_y0 _)]; exact hψD_gD 1
    | .inl (.inl (.inl ⟨1, _⟩)) =>
      change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K (.inl (.inl (.inl 1)))))) = a_q1 K
      rw [hsub _ ⟨gD 0, hmem_gD 0⟩ (mkThetaLoc_ι S_D hwD_y0 _)]; exact hψD_gD 0
    | .inl (.inl (.inl ⟨_ + 2, h⟩)) => omega
    | .inl (.inl (.inr ⟨0, _⟩)) =>
      change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K (.inl (.inl (.inr 0)))))) = a_p0 K
      rw [hsub _ ⟨S_D.p0, hmem_p0⟩ (mkThetaLoc_ι S_D hwD_y0 _)]; exact hψD_p0
    | .inl (.inl (.inr ⟨1, _⟩)) =>
      change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K (.inl (.inl (.inr 1)))))) = a_p1 K
      rw [hsub _ ⟨S_D.p1, hmem_p1⟩ (mkThetaLoc_ι S_D hwD_y0 _)]; exact hψD_p1
    | .inl (.inl (.inr ⟨_ + 2, h⟩)) => omega
    | .inl (.inr ⟨0, _⟩) =>
      change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K (.inl (.inr 0))))) = a_E K
      rw [hsub _ ⟨S_D.E, hmem_E⟩ (mkThetaLoc_ι S_D hwD_y0 _)]; exact hψD_E
    | .inl (.inr ⟨1, _⟩) =>
      change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K (.inl (.inr 1))))) = a_F K
      rw [hsub _ ⟨S_D.F, hmem_F⟩ (mkThetaLoc_ι S_D hwD_y0 _)]; exact hψD_F
    | .inl (.inr ⟨2, _⟩) =>
      change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K (.inl (.inr 2))))) = a_H K
      rw [hsub _ ⟨S_D.H, hmem_H⟩ (mkThetaLoc_ι S_D hwD_y0 _)]; exact hψD_H
    | .inl (.inr ⟨3, _⟩) =>
      change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K (.inl (.inr 3))))) = a_U K
      rw [hsub _ ⟨S_D.U, hmem_U⟩ (mkThetaLoc_ι S_D hwD_y0 _)]; exact hψD_U
    | .inl (.inr ⟨4, _⟩) =>
      change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K (.inl (.inr 4))))) = a_V K
      rw [hsub _ ⟨S_D.V, hmem_V⟩ (mkThetaLoc_ι S_D hwD_y0 _)]; exact hψD_V
    | .inl (.inr ⟨5, _⟩) =>
      change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K (.inl (.inr 5))))) = a_C K
      rw [hsub _ ⟨S_D.C, hmem_C⟩ (mkThetaLoc_ι S_D hwD_y0 _)]; exact hψD_C
    | .inl (.inr ⟨_ + 6, h⟩) => omega
    | .inr () =>
      change ψD (ΘlocSub (mkALoc K (FreeAlgebra.ι K (.inr ())))) = a_q1i K
      rw [hsub _ ⟨ziD, hmem_ziD⟩ (mkThetaLoc_ι S_D hwD_y0 _)]; exact hψD_ziD
  intro x y hxy
  have h1 : ΘlocSub x = ΘlocSub y := Subtype.ext hxy
  have h2 := congrArg ψD h1
  have hx : ψD (ΘlocSub x) = x := congrArg (fun φ => φ x) hleft_inv
  have hy : ψD (ΘlocSub y) = y := congrArg (fun φ => φ y) hleft_inv
  rw [hx, hy] at h2
  exact h2

-- Main theorem proof!
theorem solve_H1 : OMA.R_mo_365710_R1_H3_R1.H1 := by
  intro K _ _ _ D _ _ f hf
  have hzD : f (UniversalEnvelopingAlgebra.ι K (basisMat K 0)) ≠ 0 := by
    intro h0
    apply uZ_ne_zero K
    apply hf.1
    simpa [basisMat] using h0
  let S_D := sp4PartialOfHom f hzD
  let hwD_y0 := sp4PartialOfHom_comm_w_y0 f hzD
  let Θloc : AlgALoc K →ₐ[K] D := mkThetaLoc S_D hwD_y0
  let Θ : AlgA K →ₐ[K] D := Θloc.comp (jA_to_ALoc K)
  let zD := f (UniversalEnvelopingAlgebra.ι K (basisMat K 0))
  let ziD := zD⁻¹
  have hΘ_comp_psi : Θloc.comp (psiALoc K) = f := thetaLoc_comp_psiALoc f hzD
  have hΘloc_inj : Function.Injective Θloc := thetaLoc_injective f hf.1 hzD
  have hΘ_inj : Function.Injective Θ.toRingHom :=
    hΘloc_inj.comp (jA_to_ALoc_injective K)
  have hz_zi_pow : ∀ n : ℕ, zD ^ n * ziD ^ n = 1 := pow_mul_inv_pow_eq_one hzD
  have hzi_z_pow : ∀ n : ℕ, ziD ^ n * zD ^ n = 1 := inv_pow_mul_pow_eq_one hzD
  have hq : Θ (q1A K) = zD := by
    change Θloc (jA_to_ALoc K (mkA K (FreeAlgebra.ι K (.inl (.inl 1))))) = zD
    have hj : jA_to_ALoc K (mkA K (FreeAlgebra.ι K (.inl (.inl 1)))) = a_q1 K := by
      simp [jA_to_ALoc, mkA, mkALoc, a_q1]
    rw [hj]
    exact mkThetaLoc_ι S_D hwD_y0 (.inl (.inl (.inl 1)))
  let Rq1 : Subalgebra K D :=
    { carrier := {d : D | ∃ (a : AlgA K) (k : ℕ), d = Θ a * ziD ^ k}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro d1 d2 ⟨a1, k1, rfl⟩ ⟨a2, k2, rfl⟩
        refine ⟨a1 * q1A K ^ k2 + a2 * q1A K ^ k1, k1 + k2, ?_⟩
        rw [map_add, map_mul, map_mul, map_pow, map_pow, add_mul, hq]
        have hz1 : zD ^ k2 * ziD ^ (k1 + k2) = ziD ^ k1 := by
          rw [add_comm, pow_add, ← mul_assoc, hz_zi_pow, one_mul]
        have hz2 : zD ^ k1 * ziD ^ (k1 + k2) = ziD ^ k2 := by
          rw [pow_add, ← mul_assoc, hz_zi_pow, one_mul]
        rw [mul_assoc (Θ a1), hz1, mul_assoc (Θ a2), hz2]
      mul_mem' := by
        rintro d1 d2 ⟨a1, k1, rfl⟩ ⟨a2, k2, rfl⟩
        rcases q1A_right_ore K a2 k1 with ⟨m, b, hmb⟩
        refine ⟨a1 * b, m + k2, ?_⟩
        have h1 : Θ a2 * zD ^ m = zD ^ k1 * Θ b := by
          simpa only [map_mul, map_pow, hq] using congrArg Θ hmb
        have h2 : ziD ^ k1 * Θ a2 = Θ b * ziD ^ m := by
          calc ziD ^ k1 * Θ a2 = ziD ^ k1 * (Θ a2 * (zD ^ m * ziD ^ m)) := by rw [hz_zi_pow, mul_one]
            _ = ziD ^ k1 * (Θ a2 * zD ^ m) * ziD ^ m := by simp only [mul_assoc]
            _ = ziD ^ k1 * (zD ^ k1 * Θ b) * ziD ^ m := by rw [h1]
            _ = (ziD ^ k1 * zD ^ k1) * Θ b * ziD ^ m := by simp only [mul_assoc]
            _ = Θ b * ziD ^ m := by rw [hzi_z_pow, one_mul]
        calc Θ a1 * ziD ^ k1 * (Θ a2 * ziD ^ k2)
            = Θ a1 * (ziD ^ k1 * Θ a2) * ziD ^ k2 := by simp only [mul_assoc]
          _ = Θ a1 * (Θ b * ziD ^ m) * ziD ^ k2 := by rw [h2]
          _ = Θ (a1 * b) * ziD ^ (m + k2) := by rw [map_mul, pow_add]; simp only [mul_assoc]
      algebraMap_mem' := fun r => ⟨algebraMap K _ r, 0, by simp [AlgHom.commutes]⟩ }
  have hΘloc_mem_Rq1 : ∀ x : AlgALoc K, Θloc x ∈ Rq1 := by
    intro x
    induction x using Quotient.inductionOn' with
    | h p =>
      induction p using FreeAlgebra.induction with
      | grade0 r =>
        change Θloc (algebraMap K _ r) ∈ Rq1
        rw [AlgHom.commutes]
        exact Rq1.algebraMap_mem r
      | grade1 g =>
        change Θloc (mkALoc K (FreeAlgebra.ι K g)) ∈ Rq1
        rcases g with x | ⟨⟩
        · refine ⟨mkA K (FreeAlgebra.ι K x), 0, ?_⟩
          simp [Θ, jA_to_ALoc, mkA, mkALoc]
        · refine ⟨1, 1, ?_⟩
          change mkThetaLoc S_D hwD_y0 (mkALoc K (FreeAlgebra.ι K (.inr ()))) = Θ 1 * ziD ^ 1
          rw [mkThetaLoc_ι S_D hwD_y0 (.inr ()), map_one, one_mul, pow_one]; rfl
      | add a b ha hb =>
        change Θloc (mkALoc K (a + b)) ∈ Rq1
        rw [map_add, map_add]; exact Rq1.add_mem ha hb
      | mul a b ha hb =>
        change Θloc (mkALoc K (a * b)) ∈ Rq1
        rw [map_mul, map_mul]; exact Rq1.mul_mem ha hb
  have hf_mem_Rq1 : ∀ u : UniversalEnvelopingAlgebra K (Sp4 K), f u ∈ Rq1 := by
    intro u
    have : f u = Θloc (psiALoc K u) := (congrArg (fun φ => φ u) hΘ_comp_psi).symm
    rw [this]
    exact hΘloc_mem_Rq1 (psiALoc K u)
  refine ⟨Θ, hΘ_inj, fun x => ?_⟩
  rcases hf.2 x with ⟨u, v, hv, rfl⟩
  rcases hf_mem_Rq1 u with ⟨a1, n1, hu⟩
  rcases hf_mem_Rq1 v with ⟨a2, n2, hvEq⟩
  have hfv_ne : f v ≠ 0 := by
    intro h0; apply hv; apply hf.1; change f v = f 0; rw [h0, map_zero]
  have ha2_ne : Θ a2 ≠ 0 := by
    intro h0
    rw [hvEq, h0, zero_mul] at hfv_ne
    exact hfv_ne rfl
  by_cases hle : n1 ≤ n2
  · refine ⟨a1 * q1A K ^ (n2 - n1), a2, ?_, ?_⟩
    · intro h0; apply ha2_ne; rw [h0, map_zero]
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hinv_zi : (ziD ^ n2)⁻¹ = zD ^ n2 :=
        (inv_pow ziD n2).symm.trans (congrArg (· ^ n2) (inv_inv zD))
      rw [hu, hvEq, mul_inv_rev, hinv_zi]
      have hpow : ziD ^ n1 * zD ^ n2 = zD ^ (n2 - n1) := by
        have hsplit : n2 = n1 + (n2 - n1) := (Nat.add_sub_cancel' hle).symm
        conv_lhs => rw [hsplit, pow_add, ← mul_assoc, hzi_z_pow, one_mul]
      simp only [map_mul, map_pow, hq]
      calc Θ a1 * ziD ^ n1 * (zD ^ n2 * (Θ a2)⁻¹)
          = Θ a1 * (ziD ^ n1 * zD ^ n2) * (Θ a2)⁻¹ := by simp only [mul_assoc]
        _ = Θ a1 * zD ^ (n2 - n1) * (Θ a2)⁻¹ := by rw [hpow]
  · have hlt : n2 ≤ n1 := by omega
    refine ⟨a1, a2 * q1A K ^ (n1 - n2), ?_, ?_⟩
    · intro h0
      have h1 : Θ (a2 * q1A K ^ (n1 - n2)) = 0 := by rw [h0, map_zero]
      rw [map_mul, map_pow, hq] at h1
      exact mul_ne_zero ha2_ne (pow_ne_zero _ hzD) h1
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hinv_zi : (ziD ^ n2)⁻¹ = zD ^ n2 :=
        (inv_pow ziD n2).symm.trans (congrArg (· ^ n2) (inv_inv zD))
      have hinv_z : (zD ^ (n1 - n2))⁻¹ = ziD ^ (n1 - n2) :=
        (inv_pow zD (n1 - n2)).symm
      rw [hu, hvEq, mul_inv_rev, hinv_zi]
      have hpow : ziD ^ n1 * zD ^ n2 = ziD ^ (n1 - n2) := by
        have hsplit : n1 = (n1 - n2) + n2 := (Nat.sub_add_cancel hlt).symm
        conv_lhs => rw [hsplit, pow_add, mul_assoc, hzi_z_pow, mul_one]
      simp only [map_mul, map_pow, hq, mul_inv_rev, hinv_z]
      calc Θ a1 * ziD ^ n1 * (zD ^ n2 * (Θ a2)⁻¹)
          = Θ a1 * (ziD ^ n1 * zD ^ n2) * (Θ a2)⁻¹ := by simp only [mul_assoc]
        _ = Θ a1 * (ziD ^ (n1 - n2) * (Θ a2)⁻¹) := by rw [hpow, mul_assoc]

end OreAndMain

end OMA.P_mo_365710_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1.H1 :=
  OMA.P_mo_365710_R1_H3_R1_H1.solve_H1
