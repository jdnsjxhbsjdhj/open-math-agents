import OMAStatements.S_mo_406568
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406568.main := by
  refine ⟨fun S T => ?_, fun p hp => ?_⟩
  · rw [← Finsupp.supported_eq_span_single]
    constructor
    · intro h
      ext s
      have hs : (Finsupp.single s (1 : ℤ)) ∈ Finsupp.supported ℤ ℤ T := by
        rw [h]; trivial
      rw [Finsupp.mem_supported] at hs
      simp only [Set.mem_univ, iff_true]
      apply hs
      simp
    · rintro rfl
      exact Finsupp.supported_univ
  · have hu : IsUnit (((1 + p : ℤ)) : PadicInt p) := by
      rw [PadicInt.isUnit_iff]
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => ?_)
      rw [PadicInt.norm_int_lt_one_iff_dvd] at h
      have h1 : (p : ℤ) ∣ 1 := (dvd_add_left (dvd_refl (p : ℤ))).mp h
      have h2 : p ∣ 1 := by exact_mod_cast h1
      exact hp.out.one_lt.ne' (Nat.dvd_one.mp h2)
    obtain ⟨u, hu⟩ := hu
    refine ⟨((u⁻¹ : (PadicInt p)ˣ) : PadicInt p), Units.isUnit _, fun n hn => ?_⟩
    have h := u.mul_inv
    rw [hn, hu] at h
    have h1 : (1 + p : ℤ) * n = 1 := by exact_mod_cast h
    have h2 : (1 + p : ℤ) ∣ 1 := ⟨n, h1.symm⟩
    have h3 := Int.le_of_dvd one_pos h2
    have h4 := hp.out.pos
    omega
