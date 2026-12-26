import OMAStatements.S_oeis_a353004

/-!
Reduction `oeis-a353004.R1` of the infinitude of `k` such that `2 * k^2 + 29` is semiprime.

We prove:
1. For every `k : ℕ`, `2 * k^2 + 29` is odd and at least `29`, so any prime factorization
   `2 * k^2 + 29 = p * q` consists of odd primes and can be ordered `p ≤ q`.
2. Along the multiple family `k = 29 * m`, `2 * k^2 + 29 = 29 * (58 * m^2 + 1)`.
3. The concrete base witness `k = 29` gives `2 * 29^2 + 29 = 29 * 59`, discharging `M < 29`.

This splits the remaining conjecture into:
* `H1`: medium range `29 ≤ M < 100` in ordered odd-semiprime form `p ≤ q`;
* `H2`: large range `100 ≤ M < 1000` in ordered odd-semiprime form `p ≤ q`;
* `H3`: asymptotic regime `1000 ≤ M` in ordered odd-semiprime form `p ≤ q`.
-/

namespace OMA.R_oeis_a353004_R1

private lemma odd_factors_of_eq {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (heq : 2 * k ^ 2 + 29 = p * q) : Odd p ∧ Odd q := by
  have hodd : Odd (p * q) := ⟨k ^ 2 + 14, by omega⟩
  exact ⟨Nat.odd_iff.mpr (by
      have hne : p ≠ 2 := by
        intro h2; subst h2; rcases hodd with ⟨t, ht⟩; omega
      exact hp.eq_two_or_odd.resolve_left hne),
    Nat.odd_iff.mpr (by
      have hne : q ≠ 2 := by
        intro h2; subst h2; rcases hodd with ⟨t, ht⟩; omega
      exact hq.eq_two_or_odd.resolve_left hne)⟩

private lemma mult_29_factor (m : ℕ) :
    2 * (29 * m) ^ 2 + 29 = 29 * (58 * m ^ 2 + 1) := by ring

private lemma base_29 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 29 ^ 2 + 29 = p * q :=
  ⟨29, 59, by norm_num, by norm_num, by norm_num⟩

/-- Medium range `29 ≤ M < 100`, normalized with `p ≤ q` and `Odd p ∧ Odd q`. -/
def H1 : Prop :=
  ∀ M : ℕ, 29 ≤ M → M < 100 →
    ∃ k p q : ℕ, M < k ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≤ q ∧
      2 * k ^ 2 + 29 = p * q

/-- Large range `100 ≤ M < 1000`, normalized with `p ≤ q` and `Odd p ∧ Odd q`. -/
def H2 : Prop :=
  ∀ M : ℕ, 100 ≤ M → M < 1000 →
    ∃ k p q : ℕ, M < k ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≤ q ∧
      2 * k ^ 2 + 29 = p * q

/-- Asymptotic regime `1000 ≤ M`, normalized with `p ≤ q` and `Odd p ∧ Odd q`. -/
def H3 : Prop :=
  ∀ M : ℕ, 1000 ≤ M →
    ∃ k p q : ℕ, M < k ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≤ q ∧
      2 * k ^ 2 + 29 = p * q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a353004.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt29 : M < 29
  · exact ⟨29, base_29, hlt29⟩
  · by_cases hlt100 : M < 100
    · rcases h1 M (by omega) hlt100 with ⟨k, p, q, hMk, hp, hq, _, _, _, heq⟩
      exact ⟨k, ⟨p, q, hp, hq, heq⟩, hMk⟩
    · by_cases hlt1000 : M < 1000
      · rcases h2 M (by omega) hlt1000 with ⟨k, p, q, hMk, hp, hq, _, _, _, heq⟩
        exact ⟨k, ⟨p, q, hp, hq, heq⟩, hMk⟩
      · rcases h3 M (by omega) with ⟨k, p, q, hMk, hp, hq, _, _, _, heq⟩
        exact ⟨k, ⟨p, q, hp, hq, heq⟩, hMk⟩

end OMA.R_oeis_a353004_R1
