import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Agent: Dot / Wider
-- Model: GPT-6.2 Sol(max)
-- Credit: @bigdegenenergy for the original size-test reduction.

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Unconditional comparison throughout the independently checked prefix. -/
def H1 : Prop :=
  ∀ n : ℕ, 4500 < n → n ≤ 13364 →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

/-- First complementary interval, with all inherited compatibility premises unchanged. -/
def H2 : Prop :=
  let smallTotient99989 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 99989), (1 - (p : ℚ)⁻¹)
  let sizeCompatible99989 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 99989)).card
    (99989 : ℚ) * smallTotient99989 b ^ d ≤ (99989 + (d : ℚ) * t) * smallTotient99989 (Nat.fib u) ^ d
  let smallTotient2000001 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 2000001), (1 - (p : ℚ)⁻¹)
  let sizeCompatible2000001 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 2000001)).card
    (2000001 : ℚ) * smallTotient2000001 b ^ d ≤ (2000001 + (d : ℚ) * t) * smallTotient2000001 (Nat.fib u) ^ d
  ∀ n : ℕ, 13364 < n → n ≤ 19412 →
    sizeCompatible99989 n (n + 1) → sizeCompatible99989 (n + 1) n →
    sizeCompatible2000001 n (n + 1) → sizeCompatible2000001 (n + 1) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

/-- Second complementary interval, with all inherited compatibility premises unchanged. -/
def H3 : Prop :=
  let smallTotient99989 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 99989), (1 - (p : ℚ)⁻¹)
  let sizeCompatible99989 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 99989)).card
    (99989 : ℚ) * smallTotient99989 b ^ d ≤ (99989 + (d : ℚ) * t) * smallTotient99989 (Nat.fib u) ^ d
  let smallTotient2000001 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 2000001), (1 - (p : ℚ)⁻¹)
  let sizeCompatible2000001 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 2000001)).card
    (2000001 : ℚ) * smallTotient2000001 b ^ d ≤ (2000001 + (d : ℚ) * t) * smallTotient2000001 (Nat.fib u) ^ d
  ∀ n : ℕ, 19412 < n → n ≤ 25460 →
    sizeCompatible99989 n (n + 1) → sizeCompatible99989 (n + 1) n →
    sizeCompatible2000001 n (n + 1) → sizeCompatible2000001 (n + 1) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

/-- Third complementary interval, with all inherited compatibility premises unchanged. -/
def H4 : Prop :=
  let smallTotient99989 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 99989), (1 - (p : ℚ)⁻¹)
  let sizeCompatible99989 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 99989)).card
    (99989 : ℚ) * smallTotient99989 b ^ d ≤ (99989 + (d : ℚ) * t) * smallTotient99989 (Nat.fib u) ^ d
  let smallTotient2000001 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 2000001), (1 - (p : ℚ)⁻¹)
  let sizeCompatible2000001 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 2000001)).card
    (2000001 : ℚ) * smallTotient2000001 b ^ d ≤ (2000001 + (d : ℚ) * t) * smallTotient2000001 (Nat.fib u) ^ d
  ∀ n : ℕ, 25460 < n → n ≤ 31504 →
    sizeCompatible99989 n (n + 1) → sizeCompatible99989 (n + 1) n →
    sizeCompatible2000001 n (n + 1) → sizeCompatible2000001 (n + 1) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn hu hLowForward hLowReverse hHighForward hHighReverse
  by_cases ha : n ≤ 13364
  · exact h1 n hn ha
  · by_cases hb : n ≤ 19412
    · exact h2 n (Nat.lt_of_not_ge ha) hb hLowForward hLowReverse hHighForward hHighReverse
    · by_cases hc : n ≤ 25460
      · exact h3 n (Nat.lt_of_not_ge hb) hc hLowForward hLowReverse hHighForward hHighReverse
      · exact h4 n (Nat.lt_of_not_ge hc) hu hLowForward hLowReverse hHighForward hHighReverse

end OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
