import OMAReductions.R_mo_363266_R1

open Polynomial OMA.S_mo_363266

theorem OMA.solution : OMA.R_mo_363266_R1.H1 := by
  intro K _ _ α haev hadj
  have hα1 : α = 1 := by
    unfold f at haev
    rw [Finset.sum_range_one] at haev
    simp at haev
    exact sub_eq_zero.mp haev
  subst hα1
  have hbot_top : (⊥ : IntermediateField ℚ K) = ⊤ := by
    apply le_antisymm le_top
    rw [← hadj, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact (⊥ : IntermediateField ℚ K).one_mem
  have hsurj_Q : Function.Surjective (algebraMap ℚ K) := by
    intro x
    have hx_top : x ∈ (⊤ : IntermediateField ℚ K) := trivial
    rw [← hbot_top] at hx_top
    exact IntermediateField.mem_bot.mp hx_top
  have hsurj_Z : Function.Surjective (Int.castRingHom (NumberField.RingOfIntegers K)) := by
    intro z
    obtain ⟨q, hq⟩ := hsurj_Q (z : K)
    obtain ⟨P, hP_mon, hP_eval⟩ := NumberField.RingOfIntegers.isIntegral_coe z
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
      RingHom.ext_int _ _
    have hP_q : Polynomial.eval₂ (Int.castRingHom ℚ) q P = 0 := by
      apply (algebraMap ℚ K).injective
      rw [map_zero, Polynomial.hom_eval₂, hcomp, hq]
      exact hP_eval
    have hint_q : IsIntegral ℤ q := ⟨P, hP_mon, hP_q⟩
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
    refine ⟨m, ?_⟩
    apply Subtype.ext
    change ((m : NumberField.RingOfIntegers K) : K) = (z : K)
    have hcast : ((m : NumberField.RingOfIntegers K) : K) = algebraMap ℚ K (algebraMap ℤ ℚ m) := by
      simp
    rw [hcast, hm, hq]
  have hpid : IsPrincipalIdealRing (NumberField.RingOfIntegers K) :=
    IsPrincipalIdealRing.of_surjective (Int.castRingHom _) hsurj_Z
  exact NumberField.classNumber_eq_one_iff.mpr hpid
