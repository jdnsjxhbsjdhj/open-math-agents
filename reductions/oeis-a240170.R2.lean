import OMAStatements.S_oeis_a240170

/-!
A cube-root sieve for cousin primes in a decimal interval.
H1 counts surviving shifts. H2 bounds the balanced semiprime contribution,
including squares. Neither estimate requires recognising prime shifts.
For n = 2,...,7 the respective counts and separating threshold are
(11,7,5), (46,33,14), (266,187,104), (1671,1200,658),
(11525,8333,4597), (84148,61224,33670) (numerical motivation only).
-/

namespace OMA.R_oeis_a240170_R2
open OMA.S_oeis_a240170

def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  3 * 10^(n-1) / n^2 <
    ((Finset.Ico (10^(n-1)) (10^n - 4)).filter fun p : ℕ =>
      p.Prime ∧ p + 4 < (p + 4).minFac ^ 3).card

def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  ((Finset.Ico (10^(n-1)) (10^n - 4)).filter fun p : ℕ =>
    p.Prime ∧ (∃ r ∈ (p + 4).divisors, r.Prime ∧
      ( (p + 4) / r ).Prime ∧ r ≤ (p + 4) / r ∧ p + 4 < r^3)).card ≤
    3 * 10^(n-1) / n^2

theorem balanced {q : ℕ} (hq : 2 ≤ q) (rough : q < q.minFac ^ 3)
    (comp : ¬ q.Prime) :
    ∃ r ∈ q.divisors, r.Prime ∧ (q / r).Prime ∧ r ≤ q / r ∧ q < r^3 := by
  have hp := Nat.minFac_prime (by omega : q ≠ 1)
  have hd := Nat.minFac_dvd q
  have he := Nat.mul_div_cancel' hd
  have hl : q.minFac ≤ q / q.minFac := by
    apply (Nat.le_div_iff_mul_le hp.pos).2
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < q) comp
  refine ⟨_, Nat.mem_divisors.mpr ⟨hd, by omega⟩, hp, ?_, hl, rough⟩
  by_contra hn
  have ht := hp.two_le.trans hl
  have hm := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q / q.minFac ≠ 1)).two_le
    ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hd))
  have hs := (Nat.pow_le_pow_left hm 2).trans
    (Nat.minFac_sq_le_self (by omega : 0 < q / q.minFac) hn)
  exact rough.not_ge (by
    rw [pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ hs).trans_eq he)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240170.main := by
  intro lower upper n hn
  have hb : BddAbove (upperEndpoints n) := by
    refine ⟨10^n, ?_⟩
    rintro q ⟨p, _, _, _, _, hq⟩
    exact hq.le
  apply hb.exists_isGreatest_of_nonempty
  by_cases h : n = 1
  · subst n
    exact ⟨7, 3, by decide, by decide, rfl, by decide, by decide⟩
  have h2 : 2 ≤ n := by omega
  by_contra empty
  apply (lower n h2).not_ge
  refine le_trans (Finset.card_le_card ?_) (upper n h2)
  intro p hp
  obtain ⟨hi, prime, rough⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hi, prime, balanced (by omega) rough ?_⟩
  intro primeShift
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp hi
  exact empty ⟨p+4, p, prime, primeShift, rfl, a, by omega⟩

end OMA.R_oeis_a240170_R2
