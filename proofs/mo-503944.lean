import OMAStatements.S_mo_503944
import Mathlib

open OMA.S_mo_503944

namespace OMA503944

lemma mul2 (A B : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    (A * B) a b = A a 0 * B 0 b + A a 1 * B 1 b := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma mul4 (A B : Matrix (Fin 4) (Fin 4) ℂ) (a b : Fin 4) :
    (A * B) a b = A a 0 * B 0 b + A a 1 * B 1 b + A a 2 * B 2 b + A a 3 * B 3 b := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

lemma part1 :
    (∀ i : Fin 3, pauli i * pauli i = 1) ∧
    (∀ i j : Fin 3, i ≠ j → pauli i * pauli j + pauli j * pauli i = 0) ∧
    pauli 0 * pauli 1 = Complex.I • pauli 2 ∧
    pauli 1 * pauli 2 = Complex.I • pauli 0 ∧
    pauli 2 * pauli 0 = Complex.I • pauli 1 ∧
    (∀ i : Fin 3, (pauli i).conjTranspose = pauli i ∧ (pauli i).trace = 0 ∧ (pauli i).det = -1) := by
  have h2 : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ), M = N ↔ ∀ a b : Fin 2, M a b = N a b :=
    fun _ _ => ⟨fun h a b => h ▸ rfl, fun h => Matrix.ext h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rw [h2] <;> intro a b <;> fin_cases a <;> fin_cases b <;>
      (rw [mul2]; simp [pauli, Fin.isValue, Matrix.one_apply, Complex.I_mul_I])
  · intro i j hij; fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      rw [h2] <;> intro a b <;> fin_cases a <;> fin_cases b <;>
      (change (pauli _ * pauli _) _ _ + (pauli _ * pauli _) _ _ = 0;
       rw [mul2, mul2]; simp [pauli, Fin.isValue, Complex.I_mul_I])
  · rw [h2]; intro a b; fin_cases a <;> fin_cases b <;>
      (rw [mul2, Matrix.smul_apply, smul_eq_mul]; simp [pauli, Fin.isValue, Complex.I_mul_I])
  · rw [h2]; intro a b; fin_cases a <;> fin_cases b <;>
      (rw [mul2, Matrix.smul_apply, smul_eq_mul]; simp [pauli, Fin.isValue, Complex.I_mul_I])
  · rw [h2]; intro a b; fin_cases a <;> fin_cases b <;>
      (rw [mul2, Matrix.smul_apply, smul_eq_mul]; simp [pauli, Fin.isValue, Complex.I_mul_I])
  · intro i; fin_cases i <;> refine ⟨?_, ?_, ?_⟩
    · rw [h2]; intro a b; fin_cases a <;> fin_cases b <;>
        (rw [Matrix.conjTranspose_apply]; simp [pauli, Fin.isValue, Complex.conj_I])
    · simp [pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Fin.isValue]
    · rw [Matrix.det_fin_two]; simp [pauli, Fin.isValue, Complex.I_mul_I]
    · rw [h2]; intro a b; fin_cases a <;> fin_cases b <;>
        (rw [Matrix.conjTranspose_apply]; simp [pauli, Fin.isValue, Complex.conj_I])
    · simp [pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Fin.isValue]
    · rw [Matrix.det_fin_two]; simp [pauli, Fin.isValue, Complex.I_mul_I]
    · rw [h2]; intro a b; fin_cases a <;> fin_cases b <;>
        (rw [Matrix.conjTranspose_apply]; simp [pauli, Fin.isValue, Complex.conj_I])
    · simp [pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Fin.isValue]
    · rw [Matrix.det_fin_two]; simp [pauli, Fin.isValue, Complex.I_mul_I]

set_option maxHeartbeats 800000 in
lemma part2 :
    (∀ μ ν : Fin 4, gamma μ * gamma ν + gamma ν * gamma μ =
      (if μ = ν then 2 * mink μ else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    (gamma 0).conjTranspose = gamma 0 ∧
    (∀ i : Fin 3, (gamma i.succ).conjTranspose = -gamma i.succ) ∧
    (∀ μ : Fin 4, gamma 0 * (gamma μ).conjTranspose * gamma 0 = gamma μ) ∧
    (∀ μ : Fin 4, (gamma μ).trace = 0) ∧
    gamma5 = Matrix.diagonal ![1, 1, -1, -1] ∧
    gamma5 * gamma5 = 1 ∧
    gamma5.conjTranspose = gamma5 ∧
    gamma5.trace = 0 ∧
    (∀ μ : Fin 4, gamma5 * gamma μ + gamma μ * gamma5 = 0) ∧
    LinearIndependent ℂ gamma := by
  have hg5 : gamma5 = Matrix.diagonal ![1, 1, -1, -1] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      (unfold gamma5
       simp only [Matrix.smul_apply, smul_eq_mul, mul4]
       simp [gamma, Fin.isValue, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
         Fin.reduceFinMk, Complex.I_mul_I]
       try norm_num)
  have hcliff : ∀ μ ν : Fin 4, gamma μ * gamma ν + gamma ν * gamma μ =
      (if μ = ν then 2 * mink μ else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    intro μ ν; fin_cases μ <;> fin_cases ν <;>
      ext a b <;> fin_cases a <;> fin_cases b <;>
      (simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul4]
       simp [gamma, mink, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
         Fin.reduceFinMk, Complex.I_mul_I]
       try norm_num)
  have hh0 : (gamma 0).conjTranspose = gamma 0 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      (rw [Matrix.conjTranspose_apply]; simp [gamma, Fin.isValue])
  have hhi : ∀ i : Fin 3, (gamma i.succ).conjTranspose = -gamma i.succ := by
    intro i; fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      (rw [Matrix.conjTranspose_apply, Matrix.neg_apply]; simp [gamma, Fin.isValue, Complex.conj_I])
  have hdirac_adj : ∀ μ : Fin 4, gamma 0 * (gamma μ).conjTranspose * gamma 0 = gamma μ := by
    intro μ; fin_cases μ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      (simp only [mul4, Matrix.conjTranspose_apply]
       simp [gamma, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Complex.conj_I]
       try norm_num)
  have htr : ∀ μ : Fin 4, (gamma μ).trace = 0 := by
    intro μ; fin_cases μ <;> simp [gamma, Matrix.trace, Matrix.diag, Fin.sum_univ_four, Fin.isValue]
  have hg5_sq : gamma5 * gamma5 = 1 := by
    rw [hg5]; ext a b; fin_cases a <;> fin_cases b <;>
      (rw [mul4]; simp [Fin.isValue, Matrix.one_apply])
  have hg5_h : gamma5.conjTranspose = gamma5 := by
    rw [hg5]; ext a b; fin_cases a <;> fin_cases b <;>
      (rw [Matrix.conjTranspose_apply]; simp [Fin.isValue])
  have hg5_tr : gamma5.trace = 0 := by
    rw [hg5]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Fin.isValue]
  have hg5_anti : ∀ μ : Fin 4, gamma5 * gamma μ + gamma μ * gamma5 = 0 := by
    intro μ; rw [hg5]; fin_cases μ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      (simp only [Matrix.add_apply, mul4, Matrix.zero_apply]
       simp [gamma, Fin.isValue, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
       try norm_num)
  have hli : LinearIndependent ℂ gamma := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h02 := congrFun (congrFun hc 0) 2
    have h03 := congrFun (congrFun hc 0) 3
    have h13 := congrFun (congrFun hc 1) 3
    have h12 := congrFun (congrFun hc 1) 2
    simp [Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      gamma, Fin.isValue] at h02 h03 h13 h12
    have hc0 : c 0 = 0 := by linear_combination -(h02 + h13) / 2
    have hc3 : c 3 = 0 := by linear_combination (h02 - h13) / 2
    have hc1 : c 1 = 0 := by linear_combination (h03 + h12) / 2
    have hc2 : c 2 = 0 := by
      have h : c 2 * (-Complex.I * 2) = 0 := by linear_combination h03 - h12
      exact (mul_eq_zero.mp h).resolve_right (by simp [Complex.I_ne_zero])
    intro μ; fin_cases μ
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  exact ⟨hcliff, hh0, hhi, hdirac_adj, htr, hg5, hg5_sq, hg5_h, hg5_tr, hg5_anti, hli⟩

lemma part3 (v : Fin 4 → ℂ) :
    (diracSlash v + 1) * diracOp v =
      (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 - 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 ≠ 1 →
      ∀ δψ : Fin 4 → ℂ, (diracOp v).mulVec δψ = 0 → δψ = 0) := by
  have hsq : diracSlash v * diracSlash v =
      (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have hcliff := part2.1
    calc diracSlash v * diracSlash v
        = ∑ μ : Fin 4, ∑ ν : Fin 4, (v μ * v ν) • (gamma μ * gamma ν) := by
          unfold diracSlash
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ∑ μ : Fin 4, (v μ ^ 2 * mink μ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
          simp only [Fin.sum_univ_four]
          ext i j
          fin_cases i <;> fin_cases j <;>
            (simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul4]
             simp [gamma, mink, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
               Matrix.one_apply, Complex.I_mul_I]
             try ring)
      _ = (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
          simp only [Fin.sum_univ_four, mink, ← add_smul]
          congr 1; ring
  have hfact : (diracSlash v + 1) * diracOp v =
      (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 - 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    unfold diracOp
    calc (diracSlash v + 1) * (diracSlash v - 1)
        = diracSlash v * diracSlash v - 1 := by
          rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one]; abel
      _ = (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - 1 := by rw [hsq]
      _ = (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 - 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
          symm; rw [sub_smul, one_smul]
  refine ⟨hfact, fun hne δψ h0 => ?_⟩
  have h1 : ((diracSlash v + 1) * diracOp v).mulVec δψ = 0 := by
    rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  rw [hfact, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)

end OMA503944

theorem OMA.solution : type_of% @OMA.S_mo_503944.main :=
  ⟨OMA503944.part1, OMA503944.part2, OMA503944.part3⟩
