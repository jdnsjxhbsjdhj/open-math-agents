import OMAStatements.S_mo_316255
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316255.main := by
  intro K _ _ V _ _ _ G _ _ rho F hcomm VG _ hinv
  refine ⟨?_, !![1, 0; 0, 2], !![2, 0; 0, 1], !![1, 0; 0, -1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmem : ∀ v, v ∈ VG ↔ ∀ g, rho g v = v := by
      intro v
      simp [VG, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
    let P : Module.End K V := (Fintype.card G : K)⁻¹ • ∑ g : G, rho g
    have hP : ∀ v, P v ∈ VG := by
      intro v
      rw [hmem]
      intro h
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
      intro g
      simp [map_mul, Module.End.mul_apply]
    have hP1 : ∀ v ∈ VG, P v = v := by
      intro v hv
      rw [hmem] at hv
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hv, Finset.sum_const,
        Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hFP : ∀ v, (F * P) v ∈ VG := fun v => hinv _ (hP v)
    have h1 : F.restrict hinv = (F * P).restrict (fun v _ => hFP v) := by
      ext v
      simp [LinearMap.restrict_apply, Module.End.mul_apply, hP1 v.1 v.2]
    rw [h1, LinearMap.trace_restrict_eq_of_forall_mem VG (F * P) hFP]
    simp only [P, mul_smul_comm, Finset.mul_sum, map_smul, map_sum, smul_eq_mul]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro h
    have := congrFun (congrFun h 1) 1
    norm_num at this
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · norm_num [Matrix.trace_fin_two]
  · simp [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, add_comm]
  · norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
