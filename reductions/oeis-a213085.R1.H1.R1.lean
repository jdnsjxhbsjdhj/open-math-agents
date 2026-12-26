import OMAReductions.R_oeis_a213085_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

-- Reduction oeis-a213085.R1.H1.R1 of step oeis-a213085.R1.H1
-- Credit: @albertpotter2300

namespace OMA.R_oeis_a213085_R1_H1_R1

open OMA.S_oeis_a213085

/-- Fermat-CRT prime lifting bridge: if `m ≥ 1`, `p` is prime with `Coprime m p`, `h < m * p`,
`2^(m*p + 2) ≡ h [MOD m]`, and `2^(m + 2) ≡ h [MOD p]`, then `b (m * p) = h`. -/
private lemma b_mul_prime_witness {m p h : ℕ} (_hm : 1 ≤ m) (hp : p.Prime)
    (hcop : Nat.Coprime m p) (hlt : h < m * p)
    (hm_mod : 2 ^ (m * p + 2) ≡ h [MOD m]) (hp_mod : 2 ^ (m + 2) ≡ h [MOD p]) :
    b (m * p) = h := by
  have : Fact p.Prime := ⟨hp⟩
  have hfermat : 2 ^ (m * p + 2) ≡ 2 ^ (m + 2) [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [pow_add, pow_add, pow_mul, ZMod.pow_card]
  have hp_full : 2 ^ (m * p + 2) ≡ h [MOD p] := hfermat.trans hp_mod
  have hmp : 2 ^ (m * p + 2) ≡ h [MOD m * p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm_mod, hp_full⟩
  exact Nat.mod_eq_of_modEq hmp hlt

/-- Lifting the Exponent (mod 3^k): `2 ^ (3 ^ k) + 1` is divisible by `3 ^ (k + 1)` for all `k`. -/
private lemma three_pow_dvd_two_pow_three_pow_add_one (k : ℕ) :
    3 ^ (k + 1) ∣ 2 ^ (3 ^ k) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    have hpow : 2 ^ (3 ^ (k + 1)) + 1 = (2 ^ (3 ^ k) + 1) * (2 ^ (3 ^ k) * 2 ^ (3 ^ k) - 2 ^ (3 ^ k) + 1) := by
      have h1 : 2 ^ (3 ^ (k + 1)) = (2 ^ (3 ^ k)) ^ 3 := by
        rw [← pow_mul, pow_succ]
      rw [h1]
      set x := 2 ^ (3 ^ k)
      have hx : x ≤ x * x := Nat.le_mul_self x
      zify [hx]
      ring
    rw [hpow, hq]
    have hmod3 : 3 ∣ 2 ^ (3 ^ k) * 2 ^ (3 ^ k) - 2 ^ (3 ^ k) + 1 := by
      have h3dvd : 3 ∣ 2 ^ (3 ^ k) + 1 := dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero k)) ⟨q, hq⟩
      rcases h3dvd with ⟨r, hr⟩
      have hx : 2 ^ (3 ^ k) ≤ 2 ^ (3 ^ k) * 2 ^ (3 ^ k) := Nat.le_mul_self _
      have hpos : 1 ≤ 3 * r := by
        have h2p : 1 ≤ 2 ^ (3 ^ k) := Nat.one_le_pow _ 2 (by decide)
        omega
      have hval : 2 ^ (3 ^ k) = 3 * r - 1 := by omega
      refine ⟨3 * r * r - 3 * r + 1, ?_⟩
      zify [hx, hpos, show 3 * r ≤ 3 * r * r from by nlinarith] at hval ⊢
      rw [hval]
      ring
    rcases hmod3 with ⟨s, hs⟩
    rw [hs]
    refine ⟨q * s, ?_⟩
    rw [pow_succ]
    ring

/-- Unconditional infinite family: for all `k ≥ 2`, `b (3 ^ k) = 3 ^ k - 4`. -/
private lemma b_three_pow {k : ℕ} (hk : 2 ≤ k) : b (3 ^ k) = 3 ^ k - 4 := by
  have h1 : 3 ^ k ∣ 2 ^ (3 ^ (k - 1)) + 1 := by
    have := three_pow_dvd_two_pow_three_pow_add_one (k - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have h3k_ge : 9 ≤ 3 ^ k := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hdvd_cube : 3 ^ k ∣ 2 ^ (3 ^ k) + 1 := by
    have hcub : 2 ^ (3 ^ k) + 1 = (2 ^ (3 ^ (k - 1)) + 1) *
        (2 ^ (3 ^ (k - 1)) * 2 ^ (3 ^ (k - 1)) - 2 ^ (3 ^ (k - 1)) + 1) := by
      have hpow : 2 ^ (3 ^ k) = (2 ^ (3 ^ (k - 1))) ^ 3 := by
        rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      set x := 2 ^ (3 ^ (k - 1))
      have hx : x ≤ x * x := Nat.le_mul_self x
      zify [hx]
      ring
    rw [hcub]
    exact dvd_mul_of_dvd_left h1 _
  have hdvd4 : 3 ^ k ∣ 2 ^ (3 ^ k + 2) + 4 := by
    have heq : 2 ^ (3 ^ k + 2) + 4 = 4 * (2 ^ (3 ^ k) + 1) := by
      rw [pow_add]
      ring
    rw [heq]
    exact dvd_mul_of_dvd_right hdvd_cube 4
  have hmod : 2 ^ (3 ^ k + 2) ≡ 3 ^ k - 4 [MOD 3 ^ k] := by
    rcases hdvd4 with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this
      simp at hq
    have hsub : 2 ^ (3 ^ k + 2) = 3 ^ k * (q - 1) + (3 ^ k - 4) := by
      have hmul : 3 ^ k * q = 3 ^ k * (q - 1) + 3 ^ k := by
        calc 3 ^ k * q = 3 ^ k * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq1]
          _ = 3 ^ k * (q - 1) + 3 ^ k := by ring
      omega
    rw [Nat.ModEq, hsub, Nat.mul_add_mod]
  exact Nat.mod_eq_of_modEq hmod (by omega)

/-- Remaining odd `h ≥ 9` with `h % 3 = 0` not admitting a Fermat-CRT witness `n = m * p`. -/
def H1 : Prop :=
  ∀ h : ℕ, Odd h → 9 ≤ h → h % 3 = 0 →
    (∀ v : ℕ, 0 < v → ∃ n : ℕ, 1 ≤ n ∧ b n = 2 ^ v * h) →
    (∀ m p : ℕ, 1 ≤ m → p.Prime → Nat.Coprime m p → h < m * p →
      2 ^ (m * p + 2) ≡ h [MOD m] → ¬ (2 ^ (m + 2) ≡ h [MOD p])) →
    ∃ n : ℕ, 1 ≤ n ∧ b n = h

/-- Remaining odd `h ≥ 9` with `h % 3 = 1` not admitting a Fermat-CRT witness `n = m * p`. -/
def H2 : Prop :=
  ∀ h : ℕ, Odd h → 9 ≤ h → h % 3 = 1 →
    (∀ v : ℕ, 0 < v → ∃ n : ℕ, 1 ≤ n ∧ b n = 2 ^ v * h) →
    (∀ m p : ℕ, 1 ≤ m → p.Prime → Nat.Coprime m p → h < m * p →
      2 ^ (m * p + 2) ≡ h [MOD m] → ¬ (2 ^ (m + 2) ≡ h [MOD p])) →
    ∃ n : ℕ, 1 ≤ n ∧ b n = h

/-- Remaining odd `h ≥ 9` with `h % 3 = 2`, not of the form `3 ^ k - 4` (`k ≥ 2`), and not
admitting a Fermat-CRT witness `n = m * p`. -/
def H3 : Prop :=
  ∀ h : ℕ, Odd h → 9 ≤ h → h % 3 = 2 →
    (∀ k : ℕ, 2 ≤ k → h ≠ 3 ^ k - 4) →
    (∀ v : ℕ, 0 < v → ∃ n : ℕ, 1 ≤ n ∧ b n = 2 ^ v * h) →
    (∀ m p : ℕ, 1 ≤ m → p.Prime → Nat.Coprime m p → h < m * p →
      2 ^ (m * p + 2) ≡ h [MOD m] → ¬ (2 ^ (m + 2) ≡ h [MOD p])) →
    ∃ n : ℕ, 1 ≤ n ∧ b n = h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a213085_R1.H1 := by
  intro h1 h2 h3 h hodd hdyad
  by_cases hsmall : h < 9
  · have hcases : h = 1 ∨ h = 3 ∨ h = 5 ∨ h = 7 := by
      rcases hodd with ⟨k, rfl⟩
      omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨9, by decide, by decide⟩
    · exact ⟨55, by decide, by decide⟩
  · have hge9 : 9 ≤ h := by omega
    by_cases hmp : ∃ m p : ℕ, 1 ≤ m ∧ p.Prime ∧ Nat.Coprime m p ∧ h < m * p ∧
        2 ^ (m * p + 2) ≡ h [MOD m] ∧ 2 ^ (m + 2) ≡ h [MOD p]
    · rcases hmp with ⟨m, p, hm, hp, hcop, hlt, hm_mod, hp_mod⟩
      refine ⟨m * p, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hp.ne_zero),
        b_mul_prime_witness hm hp hcop hlt hm_mod hp_mod⟩
    · push Not at hmp
      have hmod3 : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
      rcases hmod3 with hm0 | hm1 | hm2
      · exact h1 h hodd hge9 hm0 hdyad hmp
      · exact h2 h hodd hge9 hm1 hdyad hmp
      · by_cases h3k : ∃ k : ℕ, 2 ≤ k ∧ h = 3 ^ k - 4
        · rcases h3k with ⟨k, hk, rfl⟩
          exact ⟨3 ^ k, Nat.one_le_pow k 3 (by decide), b_three_pow hk⟩
        · push Not at h3k
          exact h3 h hodd hge9 hm2 h3k hdyad hmp

end OMA.R_oeis_a213085_R1_H1_R1
