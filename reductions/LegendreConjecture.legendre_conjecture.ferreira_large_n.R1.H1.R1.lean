import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A reduction of eventual Andrica inequality (`LegendreConjecture.legendre_conjecture.ferreira_large_n.R1.H1`)
to a short-interval von Mangoldt lower bound, a counting bound on proper prime powers in
`(p, p + 2 * p.sqrt]`, and an asymptotic domination bound comparing `log_2 * log` against `sqrt(p) / 2`.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1

/-- Lower bound for the von Mangoldt mass on `(p_n, p_n + 2 * p_n.sqrt]` for all large `n`. -/
def H1 : Prop := ∀ᶠ n : ℕ in Filter.atTop,
  Real.sqrt (n.nth Nat.Prime) / 2 <
    ∑ k ∈ Finset.Ioc (n.nth Nat.Prime) (n.nth Nat.Prime + 2 * (n.nth Nat.Prime).sqrt),
      ArithmeticFunction.vonMangoldt k

/-- At most `Nat.log 2 (p + 2 * p.sqrt)` proper prime powers lie in `(p, p + 2 * p.sqrt]`. -/
def H2 : Prop := ∀ p : ℕ,
  ((Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)).card ≤
    Nat.log 2 (p + 2 * p.sqrt)

/-- For all large `p`, `Nat.log 2 (p + 2 * p.sqrt) * log (p + 2 * p.sqrt)` is at most `sqrt p / 2`. -/
def H3 : Prop := ∀ᶠ p : ℕ in Filter.atTop,
  (Nat.log 2 (p + 2 * p.sqrt) : ℝ) * Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) ≤
    Real.sqrt p / 2

theorem main : H1 → H2 → H3 →
    OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1.H1 := by
  classical
  intro h1 h2 h3
  have hp_tendsto : Filter.Tendsto (fun n : ℕ => n.nth Nat.Prime) Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have h3_prime : ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.log 2 (n.nth Nat.Prime + 2 * (n.nth Nat.Prime).sqrt) : ℝ) *
        Real.log ((n.nth Nat.Prime + 2 * (n.nth Nat.Prime).sqrt : ℕ) : ℝ) ≤
        Real.sqrt (n.nth Nat.Prime) / 2 :=
    hp_tendsto.eventually h3
  unfold OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1.H1
  filter_upwards [h1, h3_prime] with n hmass hasymp
  let p := n.nth Nat.Prime
  let S := Finset.Ioc p (p + 2 * p.sqrt)
  let P := S.filter (fun k => IsPrimePow k ∧ ¬ k.Prime)
  have hp_prime : p.Prime := Nat.prime_nth_prime n
  have hp_pos : 0 < p := hp_prime.pos
  have hlog_nonneg : 0 ≤ Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ p + 2 * p.sqrt by omega))
  obtain ⟨q, hqS, hqprime⟩ : ∃ q ∈ S, q.Prime := by
    by_contra hnone
    have htotal : (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) =
        ∑ k ∈ P, ArithmeticFunction.vonMangoldt k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hkS hkP
      apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      intro hpp
      apply hkP
      exact Finset.mem_filter.mpr ⟨hkS, hpp, fun hkp => hnone ⟨k, hkS, hkp⟩⟩
    have hsum_le : (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) ≤ Real.sqrt p / 2 := calc
      (∑ k ∈ S, ArithmeticFunction.vonMangoldt k)
          = ∑ k ∈ P, ArithmeticFunction.vonMangoldt k := htotal
      _ ≤ ∑ _k ∈ P, Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro k hk
            obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hhi))
      _ = (P.card : ℝ) * Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) := by simp
      _ ≤ (Nat.log 2 (p + 2 * p.sqrt) : ℝ) * Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h2 p) hlog_nonneg
      _ ≤ Real.sqrt p / 2 := hasymp
    exact (not_lt_of_ge hsum_le) hmass
  obtain ⟨hpq, hqle⟩ := Finset.mem_Ioc.mp hqS
  have hnext : (n + 1).nth Nat.Prime ≤ q :=
    le_of_not_gt fun h => hpq.not_ge (Nat.le_nth_of_lt_nth_succ h hqprime)
  have hgap : ((n + 1).nth Nat.Prime : ℝ) ≤ (p : ℝ) + 2 * (p.sqrt : ℝ) := by
    exact_mod_cast hnext.trans hqle
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.nat_sqrt_le_real_sqrt (a := p)]

end OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1
