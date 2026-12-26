import OMAStatements.S_mo_427430
import Mathlib

namespace OMA_Helpers

open Polynomial in
lemma poly_zero {k A : Type} [Field k] [CommRing A] [Algebra k A] (p : Polynomial A)
    (h : {b : k | p.eval (algebraMap k A b) = 0}.Infinite) : p = 0 := by
  ext i
  rw [coeff_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  have hq : (∑ j ∈ Finset.range (p.natDegree + 1), monomial j (f (p.coeff j)) : k[X]) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine h.mono ?_
    intro b hb
    have hb' : p.eval (algebraMap k A b) = 0 := hb
    change eval b _ = 0
    rw [eval_finset_sum, ← map_zero f, ← hb', eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_monomial, ← map_pow, mul_comm (p.coeff j), ← Algebra.smul_def, map_smul,
      smul_eq_mul, mul_comm]
  by_cases hi : i < p.natDegree + 1
  · have h2 := congrArg (fun r => coeff r i) hq
    simpa [finset_sum_coeff, coeff_monomial, Nat.lt_succ_iff.mp hi] using h2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_427430.main := by
  intro k _ A _ _ z hk hz
  have hN : ∃ N : ℕ, {b : k | (z ^ N).eval (algebraMap k A b) = 0}.Infinite := by
    by_contra hcon
    push Not at hcon
    apply hk
    rw [← Set.countable_univ_iff]
    refine (Set.countable_iUnion fun N => (hcon N).countable).mono ?_
    intro b _
    obtain ⟨n, hn⟩ := hz b
    exact Set.mem_iUnion.mpr ⟨n, by simpa [Polynomial.eval_pow] using hn⟩
  obtain ⟨N, h⟩ := hN
  have h0 := OMA_Helpers.poly_zero (z ^ N) h
  exact ⟨N, h0, fun b => by rw [← Polynomial.eval_pow, h0, Polynomial.eval_zero]⟩
