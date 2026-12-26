import OMAStatements.S_mo_119826
import Mathlib

open OMA.S_mo_119826

theorem OMA.solution : type_of% @OMA.S_mo_119826.main := by
  intro F _ c₁ c₂ c₃ x
  let t : F := 2 * x.re + c₂ * x.imI
  let n : F := x.re * x.re + c₂ * x.re * x.imI - c₁ * x.imI * x.imI -
    c₃ * x.imJ * x.imJ - c₂ * c₃ * x.imJ * x.imK + c₁ * c₃ * x.imK * x.imK
  have hquad : x * x = t • x - n • (1 : QuaternionAlgebra F c₁ c₂ c₃) := by
    ext <;> simp [t, n] <;> ring
  refine ⟨⟨t, n, hquad⟩, ?_, ?_⟩
  · intro y hy
    let S : Submodule F (QuaternionAlgebra F c₁ c₂ c₃) :=
      Submodule.span F {(1 : QuaternionAlgebra F c₁ c₂ c₃), x}
    have h1 : (1 : QuaternionAlgebra F c₁ c₂ c₃) ∈ S :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hx : x ∈ S :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hmul_x : ∀ z ∈ S, x * z ∈ S := fun z hz => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro w (rfl | rfl)
        · simp [hx]
        · rw [hquad]
          exact S.sub_mem (S.smul_mem t hx) (S.smul_mem n h1)
      · simpa using S.zero_mem
      · intro u v _ _ hu hv; rw [mul_add]; exact S.add_mem hu hv
      · intro a u _ hu; rw [mul_smul_comm]; exact S.smul_mem a hu
    have hmul_S : ∀ z ∈ S, ∀ w ∈ S, z * w ∈ S := fun z hz => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro u (rfl | rfl)
        · intro w hw; simpa using hw
        · exact hmul_x
      · intro w _; simp [S.zero_mem]
      · intro u v _ _ hu hv w hw; rw [add_mul]; exact S.add_mem (hu w hw) (hv w hw)
      · intro a u _ hu w hw; rw [smul_mul_assoc]; exact S.smul_mem a (hu w hw)
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact hx
    | algebraMap r =>
      simpa [Algebra.algebraMap_eq_smul_one] using S.smul_mem r h1
    | add u v _ _ hu hv => exact S.add_mem hu hv
    | mul u v _ _ hu hv => exact hmul_S u hu v hv
  · intro hnot
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hnot
      refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
      have h1 : g 1 • x = -(g 0 • (1 : QuaternionAlgebra F c₁ c₂ c₃)) :=
        eq_neg_of_add_eq_zero_right hg
      have h2 := congrArg ((g 1)⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, ← neg_smul] at h2
      rw [h2]; ext <;> simp
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hg
      have hre := congrArg QuaternionAlgebra.re hg
      simpa using hre
    intro i; fin_cases i <;> assumption
