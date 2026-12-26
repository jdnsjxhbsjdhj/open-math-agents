import OMAStatements.S_mo_211858

-- Credit: @mjkang-estrella
-- Identity functor on ℤ-modules, ℤ resolved by itself. A homotopy equivalence with an augmented injective
-- resolution splits a : ℤ ⟶ I⁰, but a = 2g by injectivity, so evaluation at 1 gives 2x = 2y + 1.
open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211858.main) := fun h ↦ by
  let Z := ModuleCat.of ℤ ℤ
  have K {Y : ModuleCat ℤ} [Injective Y] {a : Z ⟶ Y} {u k : Y ⟶ Z} {q p : Z ⟶ Z} (r : q ≫ 𝟙 Z = a ≫ u) (t : (q ≫ 𝟙 Z) ≫ p = a ≫ k + 0 + 𝟙 Z) : False := by
    let f := (2 : ℤ) • 𝟙 Z
    have : Mono f := (ModuleCat.mono_iff_injective _).2 (mul_right_injective₀ two_ne_zero)
    rw [r, ← Injective.comp_factorThru a f] at t
    have := congr($t (1 : ℤ))
    simp [f, Z, -Injective.comp_factorThru] at this
    omega
  have ⟨I, ⟨H⟩⟩ := h (ModuleCat ℤ) _ (𝟭 _) Z ⟨_, 𝟙 _, inferInstance, fun _ _ ↦ .of_iso ((injectiveResolution _).cocomplex_exactAt_succ _).isZero_homology ((injectiveResolution _).isoRightDerivedObj (𝟭 _) _)⟩
  have t := H.homotopyInvHomId.comm 0
  rw [dNext_eq _ (i' := 1) rfl, prevD_eq_zero _ _ (by simp)] at t
  exact K (Y := I.cocomplex.X 0) (H.inv.comm 0 1) t
