import OMAStatements.S_mo_319971
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319971.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R E₁ E₂ _ _ _ _ _ h12 h21
    have hdiag : ∀ (f : Module.End R (E₁ × E₂)) (x : E₁) (y : E₂),
        f (x, y) = ((f (x, 0)).1, (f (0, y)).2) := by
      intro f x y
      have hfst0 : (f (0, y)).1 = 0 := by
        let ψ : E₂ →ₗ[R] E₁ := (LinearMap.fst R E₁ E₂).comp (f.comp (LinearMap.inr R E₁ E₂))
        have hψ : ψ = 0 := h21 ψ
        exact congrArg (fun g : E₂ →ₗ[R] E₁ ↦ g y) hψ
      have hsnd0 : (f (x, 0)).2 = 0 := by
        let φ : E₁ →ₗ[R] E₂ := (LinearMap.snd R E₁ E₂).comp (f.comp (LinearMap.inl R E₁ E₂))
        have hφ : φ = 0 := h12 φ
        exact congrArg (fun g : E₁ →ₗ[R] E₂ ↦ g x) hφ
      have hadd : f (x, y) = f (x, 0) + f (0, y) := by
        rw [← map_add]; congr 1; ext <;> simp
      rw [hadd]
      apply Prod.ext <;> simp [hfst0, hsnd0]
    refine ⟨{
      toFun := fun f ↦
        ((LinearMap.fst R E₁ E₂).comp (f.comp (LinearMap.inl R E₁ E₂)),
         (LinearMap.snd R E₁ E₂).comp (f.comp (LinearMap.inr R E₁ E₂)))
      invFun := fun p ↦
        { toFun := fun xy ↦ (p.1 xy.1, p.2 xy.2)
          map_add' := fun a b ↦ by apply Prod.ext <;> simp
          map_smul' := fun r a ↦ by apply Prod.ext <;> simp }
      left_inv := fun f ↦ LinearMap.ext fun ⟨x, y⟩ ↦ (hdiag f x y).symm
      right_inv := fun ⟨f₁, f₂⟩ ↦ by
        apply Prod.ext <;> exact LinearMap.ext fun _ ↦ rfl
      map_mul' := fun f g ↦ by
        apply Prod.ext
        · refine LinearMap.ext fun x ↦ ?_
          change (f (g (x, 0))).1 = (f ((g (x, 0)).1, 0)).1
          have hg := hdiag g x 0
          rw [hg, hdiag f]
        · refine LinearMap.ext fun y ↦ ?_
          change (f (g (0, y))).2 = (f (0, (g (0, y)).2)).2
          have hg := hdiag g 0 y
          rw [hg, hdiag f]
      map_add' := fun f g ↦ by
        apply Prod.ext <;> ext x <;> rfl }⟩
  · intro E₁ E₂ _ _
    dsimp only
    let e : E₁ × E₂ →+ E₁ × E₂ :=
      { toFun := fun p ↦ (p.1, 0), map_zero' := rfl, map_add' := fun _ _ ↦ by simp }
    refine ⟨by ext ⟨x, y⟩ <;> rfl, ?_, ?_⟩
    · refine ⟨{
        toFun := fun p ↦ p.1.1
        invFun := fun x ↦ ⟨(x, 0), ⟨(x, 0), rfl⟩⟩
        left_inv := fun ⟨⟨x, y⟩, ⟨⟨a, b⟩, h⟩⟩ ↦ by
          apply Subtype.ext
          have hy : y = 0 := (congrArg Prod.snd h).symm
          subst hy; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }⟩
    · refine ⟨{
        toFun := fun p ↦ p.1.2
        invFun := fun y ↦ ⟨(0, y), rfl⟩
        left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
          apply Subtype.ext
          have hx : x = 0 := congrArg Prod.fst h
          subst hx; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }⟩
  · intro A B _ _ φ₁ φ₂ c₁ c₂ h
    have hc : c₁ = c₂ := by simpa using h 0
    subst hc
    refine ⟨?_, rfl⟩
    ext x
    exact add_right_cancel (h x)
