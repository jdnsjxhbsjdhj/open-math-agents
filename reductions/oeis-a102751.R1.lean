import OMAStatements.S_oeis_a102751

/-!
Reduction `oeis-a102751.R1` of OEIS A102751 (infinitely many odd `k` such that
`1 + (k - 1)^2` and `(k^2 + 1) / 2` are both prime).

We prove directly:
1. Writing `k = 2 * m + 1`, the two expressions simplify exactly to
   `4 * m^2 + 1` and `2 * m^2 + 2 * m + 1`.
2. For every `m ≥ 2`, if both values are prime then `m % 5 = 0 ∨ m % 5 = 2`
   (since `m ≡ 1, 4 (mod 5)` makes `5 ∣ 4*m^2 + 1` and `m ≡ 3 (mod 5)` makes
   `5 ∣ 2*m^2 + 2*m + 1`).
3. The concrete witness `k = 5` (`m = 2`) yields primes `17` and `13`, discharging `M < 5`.

This splits the remaining conjecture into:
* `H1`: medium range `5 ≤ M < 100` in the reduced `m % 5 ∈ {0, 2}` quadratic-pair form;
* `H2`: large range `100 ≤ M < 1000` in the reduced form;
* `H3`: asymptotic regime `1000 ≤ M` in the reduced form.
-/

namespace OMA.R_oeis_a102751_R1

open OMA.S_oeis_a102751

private lemma isTerm_odd_iff (m : ℕ) :
    IsTerm (2 * m + 1) ↔ (4 * m ^ 2 + 1).Prime ∧ (2 * m ^ 2 + 2 * m + 1).Prime := by
  unfold IsTerm
  have h1 : 1 + (2 * m + 1 - 1) ^ 2 = 4 * m ^ 2 + 1 := by
    simp only [Nat.add_sub_cancel]; ring
  have h2 : ((2 * m + 1) ^ 2 + 1) / 2 = 2 * m ^ 2 + 2 * m + 1 := by
    have : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by ring
    omega
  rw [h1, h2]
  exact ⟨fun ⟨_, hp1, hp2⟩ => ⟨hp1, hp2⟩, fun ⟨hp1, hp2⟩ => ⟨⟨m, rfl⟩, hp1, hp2⟩⟩

private lemma m_mod_five {m : ℕ} (hm : 2 ≤ m)
    (hp1 : (4 * m ^ 2 + 1).Prime) (hp2 : (2 * m ^ 2 + 2 * m + 1).Prime) :
    m % 5 = 0 ∨ m % 5 = 2 := by
  have nd1 : (4 * m ^ 2 + 1) % 5 ≠ 0 := by
    intro h0
    have heq : 5 = 4 * m ^ 2 + 1 :=
      (Nat.prime_dvd_prime_iff_eq (by norm_num) hp1).mp (Nat.dvd_of_mod_eq_zero h0)
    nlinarith
  have nd2 : (2 * m ^ 2 + 2 * m + 1) % 5 ≠ 0 := by
    intro h0
    have heq : 5 = 2 * m ^ 2 + 2 * m + 1 :=
      (Nat.prime_dvd_prime_iff_eq (by norm_num) hp2).mp (Nat.dvd_of_mod_eq_zero h0)
    nlinarith
  have h1m : (4 * m ^ 2 + 1) % 5 = (4 * (m % 5) ^ 2 + 1) % 5 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have h2m : (2 * m ^ 2 + 2 * m + 1) % 5 = (2 * (m % 5) ^ 2 + 2 * (m % 5) + 1) % 5 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  rw [h1m] at nd1
  rw [h2m] at nd2
  have hlt : m % 5 < 5 := Nat.mod_lt m (by norm_num)
  interval_cases h : m % 5 <;> simp_all

private lemma base_5 : IsTerm 5 := by
  have := (isTerm_odd_iff 2).mpr ⟨by norm_num, by norm_num⟩
  simpa using this

/-- Medium range `5 ≤ M < 100` in the reduced `m % 5 ∈ {0, 2}` quadratic-pair form. -/
def H1 : Prop :=
  ∀ M : ℕ, 5 ≤ M → M < 100 →
    ∃ m : ℕ, M < 2 * m + 1 ∧ (m % 5 = 0 ∨ m % 5 = 2) ∧
      (4 * m ^ 2 + 1).Prime ∧ (2 * m ^ 2 + 2 * m + 1).Prime

/-- Large range `100 ≤ M < 1000` in the reduced `m % 5 ∈ {0, 2}` quadratic-pair form. -/
def H2 : Prop :=
  ∀ M : ℕ, 100 ≤ M → M < 1000 →
    ∃ m : ℕ, M < 2 * m + 1 ∧ (m % 5 = 0 ∨ m % 5 = 2) ∧
      (4 * m ^ 2 + 1).Prime ∧ (2 * m ^ 2 + 2 * m + 1).Prime

/-- Asymptotic regime `1000 ≤ M` in the reduced `m % 5 ∈ {0, 2}` quadratic-pair form. -/
def H3 : Prop :=
  ∀ M : ℕ, 1000 ≤ M →
    ∃ m : ℕ, M < 2 * m + 1 ∧ (m % 5 = 0 ∨ m % 5 = 2) ∧
      (4 * m ^ 2 + 1).Prime ∧ (2 * m ^ 2 + 2 * m + 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a102751.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt5 : M < 5
  · exact ⟨5, base_5, hlt5⟩
  · by_cases hlt100 : M < 100
    · rcases h1 M (by omega) hlt100 with ⟨m, hMm, _, hp1, hp2⟩
      exact ⟨2 * m + 1, (isTerm_odd_iff m).mpr ⟨hp1, hp2⟩, hMm⟩
    · by_cases hlt1000 : M < 1000
      · rcases h2 M (by omega) hlt1000 with ⟨m, hMm, _, hp1, hp2⟩
        exact ⟨2 * m + 1, (isTerm_odd_iff m).mpr ⟨hp1, hp2⟩, hMm⟩
      · rcases h3 M (by omega) with ⟨m, hMm, _, hp1, hp2⟩
        exact ⟨2 * m + 1, (isTerm_odd_iff m).mpr ⟨hp1, hp2⟩, hMm⟩

end OMA.R_oeis_a102751_R1
