import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Lifting a residual character of a finite integral Hecke algebra

Pass to a minimal prime contained in the prescribed maximal ideal. A
nonzero integer is regular, so this component has characteristic zero.
It embeds in the complex numbers. The image of the original maximal
ideal on this component is maximal and still contains all congruences.
-/

open Polynomial

private lemma injective_specialisation {B : Type} [CommRing B] [IsDomain B]
    [Module.Finite ℤ B] (φ : B →ₐ[ℤ] ℂ) (x : B) (hx : φ x = 0) : x = 0 := by
  by_contra hn
  obtain ⟨P, hP, hz⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) x).isAlgebraic.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hn)
  have he := (aeval_algHom_apply φ x P).trans (by rw [hz, map_zero])
  rw [hx, ← coeff_zero_eq_aeval_zero'] at he
  exact hP (Int.cast_injective (α := ℂ) (he.trans Int.cast_zero.symm))

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro B bR hfin hreg J hJ
  haveI : J.IsMaximal := hJ
  obtain ⟨p, hp, hpJ⟩ := Ideal.exists_minimalPrimes_le (J := J) bot_le
  haveI : p.IsPrime := hp.1.1
  haveI : Module.IsTorsionFree ℤ (B ⧸ p) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro n hn
    by_contra h
    have hnp : (n : B) ∈ p := by
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      rw [map_intCast]
      rw [← map_intCast (algebraMap ℤ (B ⧸ p)) n, Int.cast_id]
      exact hn
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hnp hp (hreg n h)
  let φ : (B ⧸ p) →ₐ[ℤ] ℂ := IsAlgClosed.lift
  let χ : B →+* ℂ := φ.toRingHom.comp (Ideal.Quotient.mk p)
  have hker : RingHom.ker χ.rangeRestrict ≤ J := by
    intro x hx
    have he : φ (Ideal.Quotient.mk p x) = 0 :=
      congrArg (fun z : χ.range => (z : ℂ)) (RingHom.mem_ker.mp hx)
    exact hpJ (Ideal.Quotient.eq_zero_iff_mem.mp (injective_specialisation φ _ he))
  refine ⟨χ.range, χ.rangeRestrict, J.map χ.rangeRestrict,
    Ideal.IsMaximal.map_of_surjective_of_ker_le χ.rangeRestrict_surjective hker, ?_⟩
  exact fun _ hx => Ideal.mem_map_of_mem _ hx
