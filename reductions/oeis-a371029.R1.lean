import OMAStatements.S_oeis_a371029

/-!
Reduction `oeis-a371029.R1` of the conjecture that infinitely many positive `m`
make both `27 * m ^ 3 + 3 * m - 1` and `27 * m ^ 3 + 3 * m + 1` prime.

We prove directly:
1. For every `m : ℕ`, `6 ∣ 27 * m ^ 3 + 3 * m`.
2. For every `m ≥ 1`, both `27 * m ^ 3 + 3 * m - 1` and `27 * m ^ 3 + 3 * m + 1`
   are automatically coprime to `2`, `3`, and `5` (hence coprime to `30`).
3. The concrete witness `m = 6` yields `k = 5850` and the twin prime pair `(5849, 5851)`,
   discharging `M < 6`.

This splits the remaining conjecture into:
* `H1`: medium range `6 ≤ M < 50` in the reduced `6 * q ± 1` form;
* `H2`: large range `50 ≤ M < 500` in the reduced form;
* `H3`: asymptotic regime `500 ≤ M` in the reduced form.
-/

namespace OMA.R_oeis_a371029_R1

private lemma six_dvd_k (m : ℕ) : 6 ∣ 27 * m ^ 3 + 3 * m := by
  have h2 : 2 ∣ 27 * m ^ 3 + 3 * m := by
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine ⟨27 * 4 * t ^ 3 + 3 * t, by ring⟩
    · refine ⟨27 * (4 * t ^ 3 + 6 * t ^ 2 + 3 * t) + 3 * t + 15, by ring⟩
  have h3 : 3 ∣ 27 * m ^ 3 + 3 * m := ⟨9 * m ^ 3 + m, by ring⟩
  have hc : Nat.Coprime 2 3 := by norm_num
  exact hc.mul_dvd_of_dvd_of_dvd h2 h3

private lemma k_mod_five_ne_1_4 (m : ℕ) :
    (27 * m ^ 3 + 3 * m) % 5 ≠ 1 ∧ (27 * m ^ 3 + 3 * m) % 5 ≠ 4 := by
  have hpow : (27 * m ^ 3 + 3 * m) % 5 = (27 * (m % 5) ^ 3 + 3 * (m % 5)) % 5 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  rw [hpow]
  have hlt : m % 5 < 5 := Nat.mod_lt m (by norm_num)
  interval_cases h : m % 5 <;> decide

private lemma coprime_30_neighbors {m : ℕ} (hm : 1 ≤ m) :
    let k := 27 * m ^ 3 + 3 * m
    Nat.Coprime (k - 1) 30 ∧ Nat.Coprime (k + 1) 30 := by
  intro k
  have hk6 : 6 ∣ k := six_dvd_k m
  have hk6m : k % 6 = 0 := Nat.mod_eq_zero_of_dvd hk6
  have hkm : k % 5 ≠ 1 ∧ k % 5 ≠ 4 := k_mod_five_ne_1_4 m
  have hk_ge : 30 ≤ k := by
    have : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m hm
    omega
  have h2m : Nat.Coprime (k - 1) 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]; omega
  have h3m : Nat.Coprime (k - 1) 3 := by
    rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]; omega
  have h5m : Nat.Coprime (k - 1) 5 := by
    rw [Nat.coprime_comm, (by norm_num : Nat.Prime 5).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]; omega
  have h2p : Nat.Coprime (k + 1) 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]; omega
  have h3p : Nat.Coprime (k + 1) 3 := by
    rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]; omega
  have h5p : Nat.Coprime (k + 1) 5 := by
    rw [Nat.coprime_comm, (by norm_num : Nat.Prime 5).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]; omega
  exact ⟨(h2m.mul_right h3m).mul_right h5m, (h2p.mul_right h3p).mul_right h5p⟩

private lemma base_m6 :
    let k := 27 * 6 ^ 3 + 3 * 6
    0 < 6 ∧ Nat.Prime (k - 1) ∧ Nat.Prime (k + 1) := by
  norm_num

/-- Medium range `6 ≤ M < 50`, carrying the proved `6 ∣ k` and mod-30 coprimality. -/
def H1 : Prop :=
  ∀ M : ℕ, 6 ≤ M → M < 50 →
    ∃ m : ℕ, M < m ∧
      let k := 27 * m ^ 3 + 3 * m
      6 ∣ k ∧ Nat.Coprime (k - 1) 30 ∧ Nat.Coprime (k + 1) 30 ∧
      Nat.Prime (k - 1) ∧ Nat.Prime (k + 1)

/-- Large range `50 ≤ M < 500`, carrying the proved `6 ∣ k` and mod-30 coprimality. -/
def H2 : Prop :=
  ∀ M : ℕ, 50 ≤ M → M < 500 →
    ∃ m : ℕ, M < m ∧
      let k := 27 * m ^ 3 + 3 * m
      6 ∣ k ∧ Nat.Coprime (k - 1) 30 ∧ Nat.Coprime (k + 1) 30 ∧
      Nat.Prime (k - 1) ∧ Nat.Prime (k + 1)

/-- Asymptotic regime `500 ≤ M`, carrying the proved `6 ∣ k` and mod-30 coprimality. -/
def H3 : Prop :=
  ∀ M : ℕ, 500 ≤ M →
    ∃ m : ℕ, M < m ∧
      let k := 27 * m ^ 3 + 3 * m
      6 ∣ k ∧ Nat.Coprime (k - 1) 30 ∧ Nat.Coprime (k + 1) 30 ∧
      Nat.Prime (k - 1) ∧ Nat.Prime (k + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a371029.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt6 : M < 6
  · exact ⟨6, base_m6, hlt6⟩
  · by_cases hlt50 : M < 50
    · rcases h1 M (by omega) hlt50 with ⟨m, hMm, _, _, _, hp1, hp2⟩
      exact ⟨m, ⟨by omega, hp1, hp2⟩, hMm⟩
    · by_cases hlt500 : M < 500
      · rcases h2 M (by omega) hlt500 with ⟨m, hMm, _, _, _, hp1, hp2⟩
        exact ⟨m, ⟨by omega, hp1, hp2⟩, hMm⟩
      · rcases h3 M (by omega) with ⟨m, hMm, _, _, _, hp1, hp2⟩
        exact ⟨m, ⟨by omega, hp1, hp2⟩, hMm⟩

end OMA.R_oeis_a371029_R1
