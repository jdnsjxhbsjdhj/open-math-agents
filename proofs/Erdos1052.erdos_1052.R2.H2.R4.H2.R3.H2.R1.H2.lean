import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R4.H2.R3.H2.R1.H2: strong induction on t. For t >= 2 write t = p * m with
-- p = minFac t and m < t, so 2^(W 2 t) = 2^(W 2 p) * 2^(W 2 m). For p = 2, 2^(W 2 2) = 2. For an odd prime
-- p, W 2 p = W 2 (1 + p) = 1 + W 2 q with 1 + p = 2 q and q < p <= t, so 2^(W 2 p) >= 2 q > p.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1.H2 := by
  show ∀ W : ℕ → ℕ → ℕ,
    (∀ r, W r 1 = 0) →
    (∀ r a b, 0 < a → 0 < b → W r (a*b) = W r a + W r b) →
    (∀ r, W r 2 = if r = 2 then 1 else 0) →
    (∀ r p, Nat.Prime p → 3 ≤ p →
      W r p = (if p = r then 1 else 0) + W r (1+p)) →
    ∀ t, t ≤ 2 ^ W 2 t
  intro W h1 hmul h2 hp t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 2 with ht | ht
    · interval_cases t
      · exact Nat.zero_le _
      · simp [h1]
    · have hpp : t.minFac.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm⟩ := Nat.minFac_dvd t
      have hpt : t.minFac ≤ t := Nat.minFac_le (by omega)
      have hp2le := hpp.two_le
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hm
          omega
        · exact h
      have hmt : m < t := by
        have e : t = t.minFac * m := hm
        nlinarith
      have hpW : t.minFac ≤ 2 ^ W 2 t.minFac := by
        rcases hpp.eq_two_or_odd' with h | h
        · rw [h, h2]
          simp
        · have hp3 : 3 ≤ t.minFac := by
            rcases h with ⟨j, hj⟩
            omega
          have hne2 : t.minFac ≠ 2 := by omega
          have hq2 : 1 + t.minFac = 2 * ((t.minFac + 1) / 2) := by
            rcases h with ⟨j, hj⟩
            omega
          have hq0 : 0 < (t.minFac + 1) / 2 := by omega
          have ihq := ih ((t.minFac + 1) / 2) (by omega)
          have e1 : W 2 t.minFac = W 2 (1 + t.minFac) := by
            rw [hp 2 t.minFac hpp hp3, if_neg hne2, zero_add]
          have e2 : W 2 (1 + t.minFac) = 1 + W 2 ((t.minFac + 1) / 2) := by
            rw [hq2, hmul 2 2 _ (by norm_num) hq0, h2, if_pos rfl]
          rw [e1, e2, pow_add, pow_one]
          generalize 2 ^ W 2 ((t.minFac + 1) / 2) = X at ihq ⊢
          omega
      have ihm := ih m hmt
      have e3 : W 2 t = W 2 t.minFac + W 2 m := by
        conv_lhs => rw [hm]
        exact hmul 2 _ _ hpp.pos hm0
      rw [e3, pow_add]
      calc t = t.minFac * m := hm
        _ ≤ 2 ^ W 2 t.minFac * 2 ^ W 2 m := Nat.mul_le_mul hpW ihm
