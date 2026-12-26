import OMAStatements.S_mo_260752

open OMA.S_mo_260752 MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_260752.main := by
  intro R _ G _ r ρ
  have one_of : ∀ {c : FreeGroup (Fin r) → MonoidAlgebra R G}, IsOneCocycle ρ c → c 1 = 0 := by
    intro c hc
    have h := hc.mul 1 1
    simp only [mul_one, map_one, ← one_def] at h
    simpa using congrArg (fun z => z - c 1) h.symm
  have inv_of : ∀ {c : FreeGroup (Fin r) → MonoidAlgebra R G}, IsOneCocycle ρ c →
      ∀ x, c x⁻¹ = -(single (ρ x⁻¹) (1 : R) * c x) := by
    intro c hc x
    have h := hc.mul x⁻¹ x
    rw [inv_mul_cancel, one_of hc] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  refine ⟨?_, ?_, ?_⟩
  · intro c₁ c₂ hc₁ hc₂ hgen
    funext x
    induction x using FreeGroup.induction_on with
    | C1 => rw [one_of hc₁, one_of hc₂]
    | of i => exact hgen i
    | inv_of i ih => rw [inv_of hc₁, inv_of hc₂, ih]
    | mul x y ihx ihy => rw [hc₁.mul, hc₂.mul, ihx, ihy]
  · intro v
    let act : G →* MulAut (Multiplicative (MonoidAlgebra R G)) :=
      { toFun := fun g =>
          { toFun := fun x => Multiplicative.ofAdd (single g (1 : R) * Multiplicative.toAdd x)
            invFun := fun x => Multiplicative.ofAdd (single g⁻¹ (1 : R) * Multiplicative.toAdd x)
            left_inv := fun x => by simp [← mul_assoc, single_mul_single, ← one_def]
            right_inv := fun x => by simp [← mul_assoc, single_mul_single, ← one_def]
            map_mul' := fun x y => by simp [mul_add] }
        map_one' := by ext x; simp [← one_def]
        map_mul' := fun g h => by ext x; simp [mul_assoc] }
    let φ : FreeGroup (Fin r) →* Multiplicative (MonoidAlgebra R G) ⋊[act] G :=
      FreeGroup.lift fun i => SemidirectProduct.mk (Multiplicative.ofAdd (v i)) (ρ (FreeGroup.of i))
    have hright : ∀ x, (φ x).right = ρ x := by
      intro x
      change (SemidirectProduct.rightHom.comp φ) x = ρ x
      congr 1
      ext i
      simp [φ]
    refine ⟨fun x => Multiplicative.toAdd (φ x).left, ⟨?_⟩, ?_⟩
    · intro x y
      simp only [map_mul, SemidirectProduct.mul_left, hright, toAdd_mul, act,
        MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd]
    · intro i
      simp [φ]
  · intro c hc x a
    refine ⟨⟨fun y z => ?_⟩, one_of hc, inv_of hc x⟩
    rw [hc.mul, add_mul, mul_assoc]
