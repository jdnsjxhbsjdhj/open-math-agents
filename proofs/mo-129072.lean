import OMAStatements.S_mo_129072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129072.main := by
  constructor
  · intro A _
    let e : (Multiplicative (ℤ × ℤ) →* A) ≃* A × A :=
      { toFun := fun φ ↦ (φ (Multiplicative.ofAdd (1, 0)), φ (Multiplicative.ofAdd (0, 1)))
        invFun := fun p ↦
          { toFun := fun x ↦ p.1 ^ (Multiplicative.toAdd x).1 * p.2 ^ (Multiplicative.toAdd x).2
            map_one' := by simp
            map_mul' := fun x y ↦ by
              simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
              ac_rfl }
        left_inv := fun φ ↦ by
          apply MonoidHom.ext; intro x
          let m : ℤ := (Multiplicative.toAdd x).1
          let n : ℤ := (Multiplicative.toAdd x).2
          have hdecomp : x = (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) ^ m *
              (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) ^ n := by
            apply Multiplicative.toAdd.injective
            apply Prod.ext <;> simp [m, n]
          change φ (Multiplicative.ofAdd (1, 0)) ^ m * φ (Multiplicative.ofAdd (0, 1)) ^ n = φ x
          conv_rhs => rw [hdecomp]
          rw [map_mul, map_zpow, map_zpow]
        right_inv := fun ⟨u, v⟩ ↦ by simp
        map_mul' := fun _ _ ↦ rfl }
    exact ⟨⟨e⟩, fun φ ψ h ↦ e.injective h⟩
  · refine ⟨⟨by simp, by simp⟩, fun u v m n hu hv ↦ ⟨?_, ?_⟩⟩
    · simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, hu, hv,
        one_zpow, mul_one]
    · simp [Units.val_inv_eq_inv_val, hu]
