import OMAStatements.S_mo_401654
import Mathlib

section

open OMA.S_mo_401654 Polynomial

private lemma K (n : ℕ) (p : ℝ[X]) : derivative^[n] p = 0 ↔ p.degree < n := by
  rw [degree_lt_iff_coeff_zero, Polynomial.ext_iff]
  simp [coeff_iterate_derivative, Nat.descFactorial_eq_zero_iff_lt]
  exact ⟨fun h m hm => Nat.sub_add_cancel hm ▸ h _, fun h m => h _ (by omega)⟩

theorem OMA.solution : type_of% @OMA.S_mo_401654.main := by
  refine ⟨fun h p => ⟨?_, ?_, ?_⟩, (and_iff_right_of_imp fun B n hn => ?_).2 fun n hn p => ?_⟩
  rotate_left 3
  -- degree invariance from the Bol identities and the kernel of `∂^n`
  refine ⟨fun p hp => ?_, ?_, fun p => ?_⟩
  simp only [← K, B n hn p, (K n p).2 hp]
  simp [virLm1, virL0, virL1]
  rcases n with _ | _ | n; omega
  rotate_left 3
  -- Bol intertwining: push `∂^n` through `L_{-1}, L_0, L_1` with Mathlib's iterated Leibniz rules
  cases n; omega
  refine ⟨?_, ?_, ?_, K _ p⟩ <;>
  simp only [virLm1, virL0, virL1, neg_mul, mul_comm (X : ℝ[X]),
    show X ^ 2 * derivative p = derivative p * X * X by ring,
    iterate_derivative_sub, iterate_derivative_neg, iterate_derivative_smul,
    iterate_derivative_mul_X (derivative p * X), iterate_derivative_mul_X p,
    iterate_derivative_derivative_mul_X]
  -- remaining polynomial identities: compare evaluations at every real point
  all_goals
    refine Polynomial.funext fun x => ?_
    simp [virCas, virL0, virL1, virLm1, ← Function.iterate_succ_apply'] <;> ring

end
