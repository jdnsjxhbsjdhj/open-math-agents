import OMAStatements.S_oeis_a124589

/-!
Reduction `oeis-a124589.R1` of the infinitude of prime gaps `p_{k+1} - p_k ≤ 4`.

We prove directly that for every `k ≥ 2` (`p_k ≥ 5`), the condition
`p_{k+1} - p_k ≤ 4` is equivalent to the exact mod-6 dichotomy:
* `p_k % 6 = 5` and `p_{k+1} = p_k + 2` (twin prime pair), or
* `p_k % 6 = 1` and `p_{k+1} = p_k + 4` (consecutive cousin prime pair).

We also verify the concrete base index `k = 4` (`p_4 = 11`, `p_5 = 13`), discharging `M < 4`.
The remaining conjecture splits into:
* `H1`: medium range `4 ≤ M < 100` in the exact mod-6 gap form;
* `H2`: large range `100 ≤ M < 1000` in the exact mod-6 gap form;
* `H3`: asymptotic regime `1000 ≤ M` in the exact mod-6 gap form.
-/

namespace OMA.R_oeis_a124589_R1

private lemma nth_prime_ge_five {k : ℕ} (hk : 2 ≤ k) : 5 ≤ Nat.nth Nat.Prime k := by
  have h2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
  rw [← h2]
  exact (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone hk

private lemma gap_le_four_iff {k : ℕ} (hk : 2 ≤ k) :
    Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k ≤ 4 ↔
      (Nat.nth Nat.Prime k % 6 = 5 ∧ Nat.nth Nat.Prime (k + 1) = Nat.nth Nat.Prime k + 2) ∨
      (Nat.nth Nat.Prime k % 6 = 1 ∧ Nat.nth Nat.Prime (k + 1) = Nat.nth Nat.Prime k + 4) := by
  set p := Nat.nth Nat.Prime k
  set q := Nat.nth Nat.Prime (k + 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k
  have hq : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k + 1)
  have hp5 : 5 ≤ p := nth_prime_ge_five hk
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self k)
  have hq5 : 5 ≤ q := by omega
  have hp2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h; omega
  have hp3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h; omega
  have hq2 : ¬ 2 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h; omega
  have hq3 : ¬ 3 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h; omega
  rw [Nat.dvd_iff_mod_eq_zero] at hp2 hp3 hq2 hq3
  constructor
  · intro hgap
    have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
      have hlt : p % 6 < 6 := Nat.mod_lt p (by norm_num)
      interval_cases h : p % 6 <;> omega
    rcases hp6 with h1 | h5
    · right
      refine ⟨h1, ?_⟩
      have hq6 : q % 6 = 1 ∨ q % 6 = 5 := by
        have hlt : q % 6 < 6 := Nat.mod_lt q (by norm_num)
        interval_cases h : q % 6 <;> omega
      rcases hq6 with hq1 | hq5 <;> omega
    · left
      refine ⟨h5, ?_⟩
      have hq6 : q % 6 = 1 ∨ q % 6 = 5 := by
        have hlt : q % 6 < 6 := Nat.mod_lt q (by norm_num)
        interval_cases h : q % 6 <;> omega
      rcases hq6 with hq1 | hq5 <;> omega
  · rintro (⟨_, heq⟩ | ⟨_, heq⟩) <;> omega

private lemma base_k4 : Nat.nth Nat.Prime 5 - Nat.nth Nat.Prime 4 ≤ 4 := by
  have h4 : Nat.nth Nat.Prime 4 = 11 := by
    have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 11)
    have hc : Nat.count Nat.Prime 11 = 4 := by decide
    rwa [hc] at h
  have h5 : Nat.nth Nat.Prime 5 = 13 := by
    have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 13)
    have hc : Nat.count Nat.Prime 13 = 5 := by decide
    rwa [hc] at h
  omega

/-- Medium range `4 ≤ M < 100` in the exact mod-6 twin/cousin gap form. -/
def H1 : Prop :=
  ∀ M : ℕ, 4 ≤ M → M < 100 →
    ∃ k : ℕ, M < k ∧
      ((Nat.nth Nat.Prime k % 6 = 5 ∧ Nat.nth Nat.Prime (k + 1) = Nat.nth Nat.Prime k + 2) ∨
       (Nat.nth Nat.Prime k % 6 = 1 ∧ Nat.nth Nat.Prime (k + 1) = Nat.nth Nat.Prime k + 4))

/-- Large range `100 ≤ M < 1000` in the exact mod-6 twin/cousin gap form. -/
def H2 : Prop :=
  ∀ M : ℕ, 100 ≤ M → M < 1000 →
    ∃ k : ℕ, M < k ∧
      ((Nat.nth Nat.Prime k % 6 = 5 ∧ Nat.nth Nat.Prime (k + 1) = Nat.nth Nat.Prime k + 2) ∨
       (Nat.nth Nat.Prime k % 6 = 1 ∧ Nat.nth Nat.Prime (k + 1) = Nat.nth Nat.Prime k + 4))

/-- Asymptotic regime `1000 ≤ M` in the exact mod-6 twin/cousin gap form. -/
def H3 : Prop :=
  ∀ M : ℕ, 1000 ≤ M →
    ∃ k : ℕ, M < k ∧
      ((Nat.nth Nat.Prime k % 6 = 5 ∧ Nat.nth Nat.Prime (k + 1) = Nat.nth Nat.Prime k + 2) ∨
       (Nat.nth Nat.Prime k % 6 = 1 ∧ Nat.nth Nat.Prime (k + 1) = Nat.nth Nat.Prime k + 4))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a124589.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt4 : M < 4
  · exact ⟨4, base_k4, hlt4⟩
  · by_cases hlt100 : M < 100
    · rcases h1 M (by omega) hlt100 with ⟨k, hMk, hgap⟩
      exact ⟨k, (gap_le_four_iff (by omega)).mpr hgap, hMk⟩
    · by_cases hlt1000 : M < 1000
      · rcases h2 M (by omega) hlt1000 with ⟨k, hMk, hgap⟩
        exact ⟨k, (gap_le_four_iff (by omega)).mpr hgap, hMk⟩
      · rcases h3 M (by omega) with ⟨k, hMk, hgap⟩
        exact ⟨k, (gap_le_four_iff (by omega)).mpr hgap, hMk⟩

end OMA.R_oeis_a124589_R1
