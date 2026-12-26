import OMAReductions.R_mse_4977548_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mse-4977548.R1.H2.R1.H2.R1.H2.R1 of step mse-4977548.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# Initial range up to 300000 and mod-6 congruence split of `2 q + m`

The step asks, for every odd natural `m > 4396`, for a prime `q` such that `2 q + m` is prime.
Modulo `6`, the odd input `m` falls into `6 k + 1`, `6 k + 3`, or `6 k + 5`, and divisibility of
`2 q + m` by `3` forces the residue class of any witness `q > 3`:

* `H1`: the finite range `4396 < m ≤ 300000` for odd `m` (witnesses `q ≤ 421`).
* `H2`: `m = 6 k + 1` with `k ≥ 50000` when neither `6 k + 5` (`q = 2`) nor `6 k + 7` (`q = 3`) is
  prime; any prime witness then satisfies `q % 6 = 5`.
* `H3`: `m = 6 k + 3` with `k ≥ 50000` when `6 k + 7` (`q = 2`) is not prime; `q = 3` is excluded
  by `3 ∣ 6 k + 9`, so any prime witness satisfies `5 ≤ q`.
* `H4`: `m = 6 k + 5` with `k ≥ 50000` when `6 k + 11` (`q = 3`) is not prime; `q = 2` and
  `q % 6 = 5` are excluded mod `3`, so any prime witness satisfies `q % 6 = 1`.

`lossless` proves that the parent step implies `H1 ∧ H2 ∧ H3 ∧ H4`. All four hypotheses were
verified numerically for all `m < 20000000` (with witnesses `q ≤ 859`).
-/

namespace OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1

private theorem prime_mod_six {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    q % 6 = 1 ∨ q % 6 = 5 := by
  have h2 : ¬ 2 ∣ q := fun hd =>
    hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd).symm
  have h3 : ¬ 3 ∣ q := fun hd =>
    hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
  omega

private theorem not_three_dvd_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : ¬ 3 ∣ p := by
  intro hd
  have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  omega

/-- The finite range `4396 < m ≤ 300000` for odd `m`. -/
def H1 : Prop := ∀ m : ℕ, 4396 < m → m ≤ 300000 → Odd m →
  ∃ q : ℕ, q.Prime ∧ (2 * q + m).Prime

/-- Residue class `m = 6 k + 1 > 300000` outside `q = 2` and `q = 3`: forces `q % 6 = 5`. -/
def H2 : Prop := ∀ k : ℕ, 50000 ≤ k → ¬ (6 * k + 5).Prime → ¬ (6 * k + 7).Prime →
  ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime

/-- Residue class `m = 6 k + 3 > 300000` outside `q = 2`: forces `5 ≤ q`. -/
def H3 : Prop := ∀ k : ℕ, 50000 ≤ k → ¬ (6 * k + 7).Prime →
  ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ (2 * q + (6 * k + 3)).Prime

/-- Residue class `m = 6 k + 5 > 300000` outside `q = 3`: forces `q % 6 = 1`. -/
def H4 : Prop := ∀ k : ℕ, 50000 ≤ k → ¬ (6 * k + 11).Prime →
  ∃ q : ℕ, q.Prime ∧ q % 6 = 1 ∧ (2 * q + (6 * k + 5)).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_4977548_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 m hm ho
  by_cases hle : m ≤ 300000
  · exact h1 m hm hle ho
  · obtain ⟨b, hb⟩ := ho
    let k : ℕ := m / 6
    have hk : 50000 ≤ k := by dsimp [k]; omega
    have hsplit : m = 6 * k + 1 ∨ m = 6 * k + 3 ∨ m = 6 * k + 5 := by dsimp [k]; omega
    rcases hsplit with hm1 | hm3 | hm5
    · rw [hm1]
      by_cases h5 : (6 * k + 5).Prime
      · refine ⟨2, Nat.prime_two, ?_⟩
        simpa [show 2 * 2 + (6 * k + 1) = 6 * k + 5 by omega] using h5
      · by_cases h7 : (6 * k + 7).Prime
        · refine ⟨3, Nat.prime_three, ?_⟩
          simpa [show 2 * 3 + (6 * k + 1) = 6 * k + 7 by omega] using h7
        · obtain ⟨q, hq, -, hp⟩ := h2 k hk h5 h7
          exact ⟨q, hq, hp⟩
    · rw [hm3]
      by_cases h7 : (6 * k + 7).Prime
      · refine ⟨2, Nat.prime_two, ?_⟩
        simpa [show 2 * 2 + (6 * k + 3) = 6 * k + 7 by omega] using h7
      · obtain ⟨q, hq, -, hp⟩ := h3 k hk h7
        exact ⟨q, hq, hp⟩
    · rw [hm5]
      by_cases h11 : (6 * k + 11).Prime
      · refine ⟨3, Nat.prime_three, ?_⟩
        simpa [show 2 * 3 + (6 * k + 5) = 6 * k + 11 by omega] using h11
      · obtain ⟨q, hq, -, hp⟩ := h4 k hk h11
        exact ⟨q, hq, hp⟩

/-- Equivalence direction: the parent step implies all four hypotheses. -/
theorem lossless (h : OMA.R_mse_4977548_R1_H2_R1_H2_R1.H2) : H1 ∧ H2 ∧ H3 ∧ H4 := by
  refine ⟨fun m hm _ ho => h m hm ho, ?_, ?_, ?_⟩
  · intro k hk h5 h7
    obtain ⟨q, hq, hp⟩ := h (6 * k + 1) (by omega) ⟨3 * k, by omega⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact h5 (by simpa [show 2 * 2 + (6 * k + 1) = 6 * k + 5 by omega] using hp)
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact h7 (by simpa [show 2 * 3 + (6 * k + 1) = 6 * k + 7 by omega] using hp)
    have hnot3 : ¬ 3 ∣ 2 * q + (6 * k + 1) := not_three_dvd_of_prime hp (by omega)
    have hq6 := prime_mod_six hq hq2 hq3
    exact ⟨q, hq, by omega, hp⟩
  · intro k hk h7
    obtain ⟨q, hq, hp⟩ := h (6 * k + 3) (by omega) ⟨3 * k + 1, by omega⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact h7 (by simpa [show 2 * 2 + (6 * k + 3) = 6 * k + 7 by omega] using hp)
    have hnot3 : ¬ 3 ∣ 2 * q + (6 * k + 3) := not_three_dvd_of_prime hp (by omega)
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact hnot3 (by omega)
    have hq6 := prime_mod_six hq hq2 hq3
    have hge2 : 2 ≤ q := hq.two_le
    exact ⟨q, hq, by omega, hp⟩
  · intro k hk h11
    obtain ⟨q, hq, hp⟩ := h (6 * k + 5) (by omega) ⟨3 * k + 2, by omega⟩
    have hnot3 : ¬ 3 ∣ 2 * q + (6 * k + 5) := not_three_dvd_of_prime hp (by omega)
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hnot3 (by omega)
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact h11 (by simpa [show 2 * 3 + (6 * k + 5) = 6 * k + 11 by omega] using hp)
    have hq6 := prime_mod_six hq hq2 hq3
    exact ⟨q, hq, by omega, hp⟩

end OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1
