import OMAStatements.S_mo_177677

open OMA.S_mo_177677

theorem OMA.solution : type_of% @OMA.S_mo_177677.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro F G V _ _ _ _ _ ρ m h
    intro homG
    let L : (Fin m → F) →ₗ[F] homG :=
      { toFun := fun c => ⟨LinearMap.pi (fun i => c i • LinearMap.id), by
          change ∀ g v i, c i • ρ g v = ρ g (c i • v)
          simp⟩
        map_add' := by
          intro a b
          apply Subtype.ext
          ext v i
          change (a i + b i) • v = a i • v + b i • v
          exact add_smul _ _ _
        map_smul' := by
          intro a b
          apply Subtype.ext
          ext v i
          change (a * b i) • v = a • b i • v
          exact mul_smul _ _ _ }
    have hL : Function.Bijective L := by
      constructor
      · intro a b hab
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        funext i
        have he := congrArg (fun f : homG => f.val v i) hab
        change a i • v = b i • v at he
        exact (smul_left_injective F hv) he
      · intro f
        have hc : ∀ i : Fin m, ∃ c : F,
            (LinearMap.proj i).comp f.val = c • LinearMap.id := by
          intro i
          apply h
          intro g v
          exact f.property g v i
        choose c hc using hc
        refine ⟨c, ?_⟩
        apply Subtype.ext
        ext v i
        exact (LinearMap.congr_fun (hc i) v).symm
    rw [← (LinearEquiv.ofBijective L hL).finrank_eq]
    simp
  · intro F V W _ _ _ _ _ _ _ S
    calc
      Module.finrank F S ≤ Module.finrank F (V →ₗ[F] W) := Submodule.finrank_le S
      _ = Module.finrank F V * Module.finrank F W := Module.finrank_linearMap F F V W
  · intro G _ _ χ₁ χ₂
    let f : G → ℂ := fun g => (χ₁ g : ℂ) * (χ₂ g : ℂ)⁻¹
    change ∑ g, f g = _
    by_cases h : χ₁ = χ₂
    · subst χ₂
      simp [f, Units.ne_zero]
    · rw [if_neg h]
      have hex : ∃ a : G, χ₁ a ≠ χ₂ a := by
        by_contra! he
        exact h (MonoidHom.ext he)
      obtain ⟨a, ha⟩ := hex
      have hfa : f a ≠ 1 := by
        intro he
        apply ha
        apply Units.ext
        exact (mul_inv_eq_one₀ (Units.ne_zero (χ₂ a))).mp he
      have hmul (g : G) : f (a * g) = f a * f g := by
        simp only [f, map_mul, Units.val_mul, mul_inv_rev]
        ring
      have hs : (∑ g, f g) = f a * (∑ g, f g) := by
        rw [Finset.mul_sum]
        exact (Fintype.sum_equiv (Equiv.mulLeft a) (fun g => f a * f g) f
          (fun g => (hmul g).symm)).symm
      have hz : (f a - 1) * (∑ g, f g) = 0 := by
        rw [sub_mul, one_mul, ← hs, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hfa)
