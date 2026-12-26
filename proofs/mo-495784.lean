import OMAStatements.S_mo_495784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_495784.main := by
  intro A B _ _ _ _ _ _ f hf
  let bA := Module.finBasis ℤ A
  let bB := Module.finBasis ℤ B
  have hle : Module.finrank ℤ A ≤ Module.finrank ℤ B := by
    have hli : LinearIndependent ℤ (fun i ↦ f (bA i)) :=
      bA.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
    have h1 := hli.fintype_card_le_finrank
    simpa [Fintype.card_fin] using h1
  refine ⟨hle, fun hB1 ⟨a0, ha0⟩ ↦ ?_⟩
  have hApos : 1 ≤ Module.finrank ℤ A := by
    by_contra h0
    have hfin0 : Module.finrank ℤ A = 0 := by omega
    have : Subsingleton A := Module.finrank_zero_iff.mp hfin0
    exact ha0 (Subsingleton.elim a0 0)
  have hA1 : Module.finrank ℤ A = 1 := by omega
  let eB : B ≃ₗ[ℤ] ℤ :=
    (bB.equivFun).trans ((LinearEquiv.funCongrLeft ℤ ℤ (finCongr hB1).symm).trans
      { toFun := fun g ↦ g 0
        invFun := fun z _ ↦ z
        left_inv := fun g ↦ by ext i; rw [Subsingleton.elim i 0]
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })
  let m : ℤ := eB (f a0)
  have hm : m ≠ 0 := fun h0 ↦ ha0 (hf (eB.injective (by rw [map_zero, map_zero]; exact h0)))
  have htors : ∀ q : B ⧸ LinearMap.range f, ∃ n : ℕ, 0 < n ∧ n • q = 0 := fun q ↦ by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
    change m.natAbs • (LinearMap.range f).mkQ b = 0
    rw [← map_nsmul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨(if 0 ≤ m then eB b else -eB b) • a0, ?_⟩
    apply eB.injective
    simp only [map_smul, map_nsmul, smul_eq_mul, nsmul_eq_mul]
    by_cases hpos : 0 ≤ m
    · rw [if_pos hpos, Int.natAbs_of_nonneg hpos]; ring
    · rw [if_neg hpos, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hpos)]; ring
  have hdep : ∀ x y : B, ∃ c d : ℤ, (c ≠ 0 ∨ d ≠ 0) ∧ c • x + d • y = 0 := fun x y ↦ by
    by_cases hx : eB x = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by
        apply eB.injective; simp [hx]⟩
    · refine ⟨eB y, -eB x, Or.inr (neg_ne_zero.mpr hx), ?_⟩
      apply eB.injective; simp [mul_comm]
  exact ⟨hA1, htors, hdep⟩
