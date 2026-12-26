import OMAStatements.S_mo_362442
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_362442.main := by
  intro R A B _ _ _ _ _ _ _ g ψ hl hr φ
  have hφ (x : A) : φ x = MulOpposite.op x • φ 1 := by rw [← map_smul, op_smul_eq_mul, one_mul]
  obtain ⟨u, hu⟩ : ∃ u, ψ (φ 1) = u := ⟨_, rfl⟩
  have hψ (x : A) : ψ (φ x) = u * x := by rw [hφ, hr, hu]
  obtain ⟨v, hv⟩ := φ.surjective (ψ.symm 1)
  have h1 : u * v = 1 := by simp [← hψ, hv]
  obtain ⟨U, rfl⟩ : ∃ U : Aˣ, ↑U = u :=
    ⟨⟨u, v, h1, φ.injective (ψ.injective (by simp [hψ, ← mul_assoc, h1]))⟩, rfl⟩
  refine ⟨g.trans (MulSemiringAction.toAlgEquiv R A (ConjAct.toConjAct U⁻¹)),
    fun a => φ.eq_symm_apply.2 (ψ.injective ?_), ⟨U, fun a => rfl⟩, fun a x c => ψ.injective ?_,
    fun y => ⟨φ.symm y, by simp [← hφ]⟩⟩ <;>
  simp [hψ, hl, hr, hu, mul_assoc, ConjAct.units_smul_def]
