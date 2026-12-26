import OMAStatements.S_mo_90837
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_90837.main := by
  have hloc : ∀ (R : Type) [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime],
      Function.Injective (algebraMap R (Localization.AtPrime p)) := fun R _ _ p _ ↦
    IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  have hcomp : ∀ (S : Type) [CommRing S] [IsNoetherianRing S] [IsLocalRing S],
      IsHausdorff (IsLocalRing.maximalIdeal S) S ∧
        Function.Injective (AdicCompletion.of (IsLocalRing.maximalIdeal S) S) := fun S _ _ _ ↦ by
    have hmax : IsLocalRing.maximalIdeal S ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal S).ne_top
    have hhaus : IsHausdorff (IsLocalRing.maximalIdeal S) S := by
      refine ⟨fun x hx ↦ ?_⟩
      have hmem : x ∈ ⨅ n : ℕ, (IsLocalRing.maximalIdeal S) ^ n := by
        rw [Ideal.mem_iInf]
        intro n
        have h := hx n
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at h
        exact h
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal S) hmax] at hmem
      exact hmem
    exact ⟨hhaus, AdicCompletion.of_injective_iff.mpr hhaus⟩
  refine ⟨hloc, hcomp, fun R _ _ _ p _ ↦ ?_⟩
  exact (hcomp (Localization.AtPrime p)).2.comp (hloc R p)
