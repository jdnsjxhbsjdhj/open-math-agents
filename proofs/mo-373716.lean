import OMAStatements.S_mo_373716
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373716.main := by
  intro R _ p
  dsimp only
  let S := Localization.Away (p : R)
  have hunit : IsUnit (algebraMap R S (p : R)) :=
    IsLocalization.map_units S (⟨(p : R), Submonoid.mem_powers (p : R)⟩ : Submonoid.powers (p : R))
  refine ⟨hunit, ?_, ?_, ?_⟩
  · intro T _ f hf
    have hmap : ∀ y : Submonoid.powers (p : R), IsUnit (f y.1) := by
      rintro ⟨_, ⟨k, rfl⟩⟩
      rw [map_pow]; exact hf.pow k
    refine ⟨IsLocalization.lift hmap, IsLocalization.lift_comp hmap, fun g hg ↦ ?_⟩
    exact IsLocalization.ringHom_ext (Submonoid.powers (p : R)) (hg.trans (IsLocalization.lift_comp hmap).symm)
  · rintro ⟨k, hk⟩
    have hu : IsUnit (algebraMap R S ((p : R) ^ k)) := by
      rw [map_pow]; exact hunit.pow k
    rw [hk, map_zero] at hu
    exact subsingleton_of_zero_eq_one (by
      obtain ⟨u, h0⟩ := hu
      have : (0 : S) * (u⁻¹ : Sˣ) = 1 := by rw [← h0]; exact Units.mul_inv u
      simpa using this)
  · have htop : Ideal.span {algebraMap R S (p : R)} = ⊤ :=
      Ideal.span_singleton_eq_top.mpr hunit
    rw [htop]
    exact ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq.mpr (by trivial)⟩
