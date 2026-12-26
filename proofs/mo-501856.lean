import OMAStatements.S_mo_501856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_501856.main := by
  intro K I _ _ χ
  dsimp only
  refine ⟨⟨SemidirectProduct.inl_injective, SemidirectProduct.rightHom_surjective, fun g t ↦ ?_⟩, ?_⟩
  · ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
  · intro P hP
    refine ⟨⟨{
      toFun := fun x ↦ (x.1.left, ⟨x.1.right, x.2⟩)
      invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }⟩, fun x y hx _ ↦ ?_⟩
    have hχ : χ x.right = 1 := hP hx
    constructor
    · simp [SemidirectProduct.mul_left, hχ]
    · rfl
