import OMAStatements.S_mo_232526
import Mathlib

open Polynomial DirectSum

theorem OMA.solution : type_of% @OMA.S_mo_232526.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ n M _ _ _ h
    have ht : Module.IsTorsion' M (Submonoid.powers (X : K[X])) := by
      intro m
      exact ⟨⟨X ^ n, n, rfl⟩, h m⟩
    obtain ⟨d, k, ⟨f⟩⟩ := Module.torsion_by_prime_power_decomposition
      (R := K[X]) (M := M) (p := X) Polynomial.irreducible_X ht
    refine ⟨Fin d, inferInstance, k, ?_, ⟨f⟩⟩
    intro i
    have h1 := h (f.symm (DirectSum.lof K[X] (Fin d)
      (fun i => K[X] ⧸ Ideal.span {(X : K[X]) ^ k i}) i (Ideal.Quotient.mk _ 1)))
    rw [← map_smul, ← map_smul] at h1
    have h2 := f.symm.map_eq_zero_iff.mp h1
    have h3 := congrArg (DirectSum.component K[X] (Fin d)
      (fun i => K[X] ⧸ Ideal.span {(X : K[X]) ^ k i}) i) h2
    rw [DirectSum.component.lof_self, map_zero] at h3
    have h4 : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ k i}) (X ^ n * 1) = 0 := h3
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h4
    exact (pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X).mp h4
  · intro K _ e
    rw [finrank_quotient_span_eq_natDegree, natDegree_X_pow]
  · intro K _ n e he m
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective m
    change Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ e}) (X ^ n * p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ he).mul_right p
