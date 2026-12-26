import OMAStatements.S_mo_145817

/-!
Reduction `mo-145817.R1` of the twin prime conjecture.

We prove that every twin prime pair `(p, p + 2)` with `p ≥ 7` has the form
`p = 6 * k - 1`, `p + 2 = 6 * k + 1` with `k % 5 ∈ {0, 2, 3}` (since `3` divides
one of `p, p + 1, p + 2` and `5` divides neither `p` nor `p + 2`). We also discharge
all bounds `N < 101` directly via the verified twin prime pair `(101, 103)`
(actually `N < 101` uses `(101, 103)`).

The remaining open problem splits cleanly into:
* `H1`: medium range `101 ≤ N < 1000` in the reduced `6 * k - 1` (`k % 5 ∈ {0, 2, 3}`) form;
* `H2`: large range `1000 ≤ N < 10000` in the reduced form;
* `H3`: asymptotic regime `10000 ≤ N` in the reduced form.
-/

namespace OMA.R_mo_145817_R1

private lemma twin_mod_30 {p : ℕ} (hp7 : 7 ≤ p) (hp : p.Prime) (hp2 : (p + 2).Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ p = 6 * k - 1 ∧ p + 2 = 6 * k + 1 ∧
      (k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3) := by
  have h2 : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
    omega
  have h3a : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
    omega
  have h3b : ¬ 3 ∣ p + 2 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp2).mp h
    omega
  have h5a : ¬ 5 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
    omega
  have h5b : ¬ 5 ∣ p + 2 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp2).mp h
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3a h3b h5a h5b
  have h30 : p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 29 := by
    have hlt : p % 30 < 30 := Nat.mod_lt p (by norm_num)
    interval_cases h : p % 30 <;> omega
  refine ⟨(p + 1) / 6, by omega, by omega, by omega, ?_⟩
  rcases h30 with h | h | h <;> omega

/-- Reduced twin prime existence for `101 ≤ N < 1000`. -/
def H1 : Prop :=
  ∀ N : ℕ, 101 ≤ N → N < 1000 →
    ∃ k : ℕ, 1 ≤ k ∧ N < 6 * k - 1 ∧
      (k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3) ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime

/-- Reduced twin prime existence for `1000 ≤ N < 10000`. -/
def H2 : Prop :=
  ∀ N : ℕ, 1000 ≤ N → N < 10000 →
    ∃ k : ℕ, 1 ≤ k ∧ N < 6 * k - 1 ∧
      (k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3) ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime

/-- Asymptotic twin prime existence for `10000 ≤ N` in the mod-30 reduced form. -/
def H3 : Prop :=
  ∀ N : ℕ, 10000 ≤ N →
    ∃ k : ℕ, 1 ≤ k ∧ N < 6 * k - 1 ∧
      (k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3) ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_145817.main := by
  intro h1 h2 h3 N
  by_cases hlt101 : N < 101
  · exact ⟨101, hlt101, by norm_num, by norm_num⟩
  · by_cases hlt1000 : N < 1000
    · rcases h1 N (by omega) hlt1000 with ⟨k, hk, hNk, _, hp1, hp2⟩
      refine ⟨6 * k - 1, hNk, hp1, ?_⟩
      rwa [show 6 * k - 1 + 2 = 6 * k + 1 by omega]
    · by_cases hlt10000 : N < 10000
      · rcases h2 N (by omega) hlt10000 with ⟨k, hk, hNk, _, hp1, hp2⟩
        refine ⟨6 * k - 1, hNk, hp1, ?_⟩
        rwa [show 6 * k - 1 + 2 = 6 * k + 1 by omega]
      · rcases h3 N (by omega) with ⟨k, hk, hNk, _, hp1, hp2⟩
        refine ⟨6 * k - 1, hNk, hp1, ?_⟩
        rwa [show 6 * k - 1 + 2 = 6 * k + 1 by omega]

end OMA.R_mo_145817_R1
