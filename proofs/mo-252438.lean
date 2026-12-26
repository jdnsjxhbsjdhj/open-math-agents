import OMAStatements.S_mo_252438
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_252438.main := by
  intro R K L _ _ _ _ _ _ _ _ _ _ _
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have key : ∀ P : K[X], P.Monic →
      (∀ a ∈ (P.map (algebraMap K L)).roots, IsIntegral R a) →
        ∃ Q : R[X], Q.map (algebraMap R K) = P := by
    intro P hP h
    have hl : P.map (algebraMap K L) ∈ lifts (algebraMap (integralClosure R L) L) := by
      have hs := (IsAlgClosed.splits (P.map (algebraMap K L))).eq_prod_roots_of_monic
        (hP.map (algebraMap K L))
      rw [hs]
      refine Subsemiring.multiset_prod_mem _ _ ?_
      intro q hq
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
      refine (mem_lifts _).2 ⟨X - C ⟨a, h a ha⟩, ?_⟩
      rw [Polynomial.map_sub, map_X, map_C]
      rfl
    obtain ⟨T, hT⟩ := (mem_lifts _).1 hl
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts P).2 fun n => ?_)
    have hc : IsIntegral R (algebraMap K L (P.coeff n)) := by
      rw [← coeff_map, ← hT, coeff_map]
      exact (T.coeff n).2
    exact IsIntegrallyClosed.isIntegral_iff.1
      ((isIntegral_algebraMap_iff (algebraMap K L).injective).1 hc)
  have back : ∀ P : K[X], P.Monic → (∃ Q : R[X], Q.map (algebraMap R K) = P) →
      ∀ a ∈ (P.map (algebraMap K L)).roots, IsIntegral R a := by
    rintro P hP ⟨Q, rfl⟩ a ha
    refine ⟨Q, monic_of_injective hinj hP, ?_⟩
    have := (mem_roots'.1 ha).2
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, IsRoot.def, eval_map] at this
  refine ⟨fun P hP => ⟨fun h => ?_, fun h => back P hP h.exists⟩, fun Q hQ => ?_, ?_⟩
  · obtain ⟨Q, hQ⟩ := key P hP h
    exact ⟨Q, hQ, fun Q' hQ' => map_injective _ hinj (hQ'.trans hQ.symm)⟩
  · exact ⟨hQ.free_quotient, finrank_quotient_span_eq_natDegree' hQ⟩
  · intro P hP n hn h
    refine key P hP fun a ha => back (P ^ n) (hP.pow n) h a ?_
    rw [Polynomial.map_pow, roots_pow]
    exact (Multiset.mem_nsmul_of_ne_zero hn).2 ha
