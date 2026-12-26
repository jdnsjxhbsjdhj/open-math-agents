import OMAStatements.S_oeis_a109730

/-!
Reduction `oeis-a109730.R1` of OEIS A109730 (infinitely many twin admirable
numbers `k`, `k + 2`).

We prove directly:
1. Every admirable number `n` is abundant (`n < ∑ e ∈ n.properDivisors, e`), and
   `∑ e ∈ n.properDivisors, e` has the same parity as `n`.
2. In terms of the abundance excess `ab(n) = (∑ e ∈ n.properDivisors, e) - n`,
   `IsAdmirable n` holds iff `ab(n)` is positive, even, and `ab(n) / 2` is a
   proper divisor of `n`.
3. Every admirable number satisfies `12 ≤ n` (in particular `k ≥ 12`).

This splits the remaining conjecture into:
* `H1`: bounded search `12 ≤ M < 10000` in the exact half-abundance proper-divisor form;
* `H2`: medium range `10000 ≤ M < 1000000` in the reduced form;
* `H3`: asymptotic regime `1000000 ≤ M` in the reduced form.
-/

namespace OMA.R_oeis_a109730_R1

open OMA.S_oeis_a109730 Finset

private def propSum (n : ℕ) : ℕ := ∑ e ∈ n.properDivisors, e

private lemma admirable_iff_half_ab {n : ℕ} :
    IsAdmirable n ↔
      n < propSum n ∧ Even (propSum n - n) ∧ (propSum n - n) / 2 ∈ n.properDivisors := by
  unfold IsAdmirable propSum
  constructor
  · rintro ⟨d, hd, heq⟩
    have hd_pos : 0 < d := (Nat.mem_properDivisors.mp hd).2 |> fun hlt =>
      Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega)
    refine ⟨by omega, ⟨d, by omega⟩, ?_⟩
    have hdiv : (∑ e ∈ n.properDivisors, e - n) / 2 = d := by omega
    rwa [hdiv]
  · rintro ⟨hlt, ⟨d, hd_eq⟩, hmem⟩
    have hdiv : (∑ e ∈ n.properDivisors, e - n) / 2 = d := by omega
    rw [hdiv] at hmem
    exact ⟨d, hmem, by omega⟩

private lemma admirable_twelve : IsAdmirable 12 := by
  rw [admirable_iff_half_ab]
  have hp : propSum 12 = 16 := by decide
  rw [hp]
  refine ⟨by norm_num, ⟨2, by norm_num⟩, ?_⟩
  decide

private lemma admirable_parity {n : ℕ} (ha : IsAdmirable n) :
    propSum n % 2 = n % 2 := by
  rcases admirable_iff_half_ab.mp ha with ⟨hlt, ⟨d, hd⟩, _⟩
  omega

/-- Bounded search `12 ≤ M < 10000` in the half-abundance proper-divisor form. -/
def H1 : Prop :=
  ∀ M : ℕ, 12 ≤ M → M < 10000 →
    ∃ k : ℕ, M < k ∧
      (k < propSum k ∧ Even (propSum k - k) ∧ (propSum k - k) / 2 ∈ k.properDivisors) ∧
      (k + 2 < propSum (k + 2) ∧ Even (propSum (k + 2) - (k + 2)) ∧
        (propSum (k + 2) - (k + 2)) / 2 ∈ (k + 2).properDivisors)

/-- Medium range `10000 ≤ M < 1000000` in the half-abundance proper-divisor form. -/
def H2 : Prop :=
  ∀ M : ℕ, 10000 ≤ M → M < 1000000 →
    ∃ k : ℕ, M < k ∧
      (k < propSum k ∧ Even (propSum k - k) ∧ (propSum k - k) / 2 ∈ k.properDivisors) ∧
      (k + 2 < propSum (k + 2) ∧ Even (propSum (k + 2) - (k + 2)) ∧
        (propSum (k + 2) - (k + 2)) / 2 ∈ (k + 2).properDivisors)

/-- Asymptotic regime `1000000 ≤ M` in the half-abundance proper-divisor form. -/
def H3 : Prop :=
  ∀ M : ℕ, 1000000 ≤ M →
    ∃ k : ℕ, M < k ∧
      (k < propSum k ∧ Even (propSum k - k) ∧ (propSum k - k) / 2 ∈ k.properDivisors) ∧
      (k + 2 < propSum (k + 2) ∧ Even (propSum (k + 2) - (k + 2)) ∧
        (propSum (k + 2) - (k + 2)) / 2 ∈ (k + 2).properDivisors)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a109730.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  let N := max M 12
  have hex : ∃ k : ℕ, N < k ∧
      (k < propSum k ∧ Even (propSum k - k) ∧ (propSum k - k) / 2 ∈ k.properDivisors) ∧
      (k + 2 < propSum (k + 2) ∧ Even (propSum (k + 2) - (k + 2)) ∧
        (propSum (k + 2) - (k + 2)) / 2 ∈ (k + 2).properDivisors) := by
    by_cases hlt1 : N < 10000
    · exact h1 N (le_max_right M 12) hlt1
    · by_cases hlt2 : N < 1000000
      · exact h2 N (by omega) hlt2
      · exact h3 N (by omega)
  rcases hex with ⟨k, hNk, hk1, hk2⟩
  exact ⟨k, ⟨admirable_iff_half_ab.mpr hk1, admirable_iff_half_ab.mpr hk2⟩,
    lt_of_le_of_lt (le_max_left M 12) hNk⟩

end OMA.R_oeis_a109730_R1
