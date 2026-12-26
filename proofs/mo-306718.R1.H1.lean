import OMAReductions.R_mo_306718_R1
import Mathlib

-- Step mo-306718.R1.H1: hypothesis H1 of reduction mo-306718.R1
-- Credit: @timlantin (AI-assisted: Claude Code)
-- H1 := ∀ f : Polynomial ℂ, f ≠ 0 → IsCohenMacaulay (Localization.Away f)
--
-- Proof. Localization.Away f is a Dedekind domain (a localization of the PID ℂ[X]), so it has
-- Krull dimension at most one and so does each of its localizations at a prime. For such a
-- local domain S: depth 0 is witnessed by the empty sequence; if dim S ≥ 1 then S is not a
-- field, and any nonzero element of the maximal ideal is a regular sequence of length one;
-- dim S ≥ 2 never happens.

namespace OMA.P_mo_306718_R1_H1

open OMA.S_mo_306718

theorem cm_of_dim_le_one (R : Type) [CommRing R] [IsDomain R]
    (hR : ringKrullDim R ≤ 1) : IsCohenMacaulay R := by
  intro P hP n hn
  have hdom : IsDomain (Localization.AtPrime P) := IsLocalization.isDomain_of_atPrime _ P
  have hdim : ringKrullDim (Localization.AtPrime P) ≤ 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
    exact le_trans Ideal.height_le_ringKrullDim_of_isPrime hR
  rcases n with _ | _ | n
  · exact ⟨[], rfl, by simp, RingTheory.Sequence.IsRegular.nil _ _⟩
  · have hnf : ¬ IsField (Localization.AtPrime P) := by
      intro hf
      rw [ringKrullDim_eq_zero_of_isField hf] at hn
      exact absurd hn (by decide)
    have hne : IsLocalRing.maximalIdeal (Localization.AtPrime P) ≠ ⊥ :=
      fun h => hnf (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨[x], rfl, by simpa using hxm, ?_⟩
    apply RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal
    · simpa using hxm
    · rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      exact (IsRegular.of_ne_zero hx0).left.isSMulRegular
  · exfalso
    have h2 := le_trans hn hdim
    have h3 : n + 1 + 1 ≤ 1 := by exact_mod_cast h2
    omega

end OMA.P_mo_306718_R1_H1

theorem OMA.solution : OMA.R_mo_306718_R1.H1 := by
  intro f hf
  have hle : Submonoid.powers f ≤ nonZeroDivisors (Polynomial ℂ) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hf
  have hdom : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  have hded : IsDedekindDomain (Localization.Away f) :=
    IsLocalization.isDedekindDomain (Polynomial ℂ) hle (Localization.Away f)
  apply OMA.P_mo_306718_R1_H1.cm_of_dim_le_one
  have : Ring.KrullDimLE 1 (Localization.Away f) := inferInstance
  exact_mod_cast Ring.krullDimLE_iff.mp this
