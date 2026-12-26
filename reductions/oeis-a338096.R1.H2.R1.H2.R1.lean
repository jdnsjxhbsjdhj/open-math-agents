import OMAReductions.R_oeis_a338096_R1_H2_R1

-- Reduction oeis-a338096.R1.H2.R1.H2.R1 of step oeis-a338096.R1.H2.R1.H2
-- Credit: @thread3d
--
-- The leaf asks for a signed ternary representation of R = 14*m - (2^k)^2 with the
-- norm-seven congruences and the three sign inequalities t - 2a - 3b >= 0,
-- 2t + a - 3c >= 0, 3t + b + 2c >= 0, the last two only below 10*m and 5*m.
-- We split the leaf by the three Cauchy-Schwarz regimes of t^2 against m:
--   H1: 10*m <= t^2 < 13*m  (only the x sign remains non-vacuous),
--   H2:  5*m <= t^2 < 10*m  (the x and y signs remain),
--   H3:       t^2 <  5*m    (all three signs remain).
-- The thresholds are the ones used by force_signs in the parent reduction.

namespace OMA.R_oeis_a338096_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m k : ℕ, 403 ≤ m → Odd m → 1 ≤ k →
    10*m ≤ (2^k)^2 → (2^k)^2 < 13*m → 14*m < 4*(2^k)^2 →
    ∃ a b c : ℤ, let t : ℤ := 2^k
      14*(m:ℤ)=t^2+a^2+b^2+c^2 ∧ a%2=1 ∧ b%2=0 ∧ c%2=1 ∧
      (a : ZMod 7) = 3*(c:ZMod 7)-2*(t:ZMod 7) ∧
      (b : ZMod 7) = -2*(c:ZMod 7)-3*(t:ZMod 7) ∧
      0 ≤ t-2*a-3*b ∧ (t^2 < 10*(m:ℤ) → 0 ≤ 2*t+a-3*c) ∧
      (t^2 < 5*(m:ℤ) → 0 ≤ 3*t+b+2*c)

def H2 : Prop := ∀ m k : ℕ, 403 ≤ m → Odd m → 1 ≤ k →
    5*m ≤ (2^k)^2 → (2^k)^2 < 10*m → 14*m < 4*(2^k)^2 →
    ∃ a b c : ℤ, let t : ℤ := 2^k
      14*(m:ℤ)=t^2+a^2+b^2+c^2 ∧ a%2=1 ∧ b%2=0 ∧ c%2=1 ∧
      (a : ZMod 7) = 3*(c:ZMod 7)-2*(t:ZMod 7) ∧
      (b : ZMod 7) = -2*(c:ZMod 7)-3*(t:ZMod 7) ∧
      0 ≤ t-2*a-3*b ∧ (t^2 < 10*(m:ℤ) → 0 ≤ 2*t+a-3*c) ∧
      (t^2 < 5*(m:ℤ) → 0 ≤ 3*t+b+2*c)

def H3 : Prop := ∀ m k : ℕ, 403 ≤ m → Odd m → 1 ≤ k →
    (2^k)^2 < 5*m → 14*m < 4*(2^k)^2 →
    ∃ a b c : ℤ, let t : ℤ := 2^k
      14*(m:ℤ)=t^2+a^2+b^2+c^2 ∧ a%2=1 ∧ b%2=0 ∧ c%2=1 ∧
      (a : ZMod 7) = 3*(c:ZMod 7)-2*(t:ZMod 7) ∧
      (b : ZMod 7) = -2*(c:ZMod 7)-3*(t:ZMod 7) ∧
      0 ≤ t-2*a-3*b ∧ (t^2 < 10*(m:ℤ) → 0 ≤ 2*t+a-3*c) ∧
      (t^2 < 5*(m:ℤ) → 0 ≤ 3*t+b+2*c)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a338096_R1_H2_R1.H2 := by
  intro h1 h2 h3 m k hm ho hk hl hu
  by_cases h10 : 10*m ≤ (2^k)^2
  · exact h1 m k hm ho hk h10 hl hu
  · by_cases h5 : 5*m ≤ (2^k)^2
    · exact h2 m k hm ho hk h5 (by omega) hu
    · exact h3 m k hm ho hk (by omega) hu

end OMA.R_oeis_a338096_R1_H2_R1_H2_R1
