import OMAStatements.S_mo_503985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_503985.main := by
  intro N H _ _ φ
  refine ⟨SemidirectProduct.inl_injective, SemidirectProduct.rightHom_surjective, ?_, ?_, ?_⟩
  · ext x
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨n, rfl⟩; simp
    · intro hx; exact ⟨x.left, by ext <;> [simp; exact hx.symm]⟩
  · intro h n
    ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
  · rintro rfl
    refine ⟨{
      toFun := fun x ↦ (x.left, x.right)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun x y ↦ by
        apply Prod.ext
        · simp [SemidirectProduct.mul_left]
        · simp [SemidirectProduct.mul_right] }⟩
