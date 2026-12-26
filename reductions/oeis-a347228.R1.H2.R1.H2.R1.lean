import OMAReductions.R_oeis_a347228_R1_H2_R1

namespace OMA.R_oeis_a347228_R1_H2_R1_H2_R1

open OMA.S_oeis_a347228

/-- Below `900 = 2^2 * 3^2 * 5^2`, no positive powerful integer has three or more distinct prime factors. -/
def H1 : Prop :=
  let m : ℕ → ZMod 2 := fun n => if ∃ s ∈ Finset.range (n + 1),
    s % 2 = 1 ∧ (∀ p ∈ s.primeFactors, ¬ p ^ 2 ∣ s) ∧ (n = s ^ 2 ∨ n = 2 * s ^ 2) then 1 else 0
  let v : ℕ → ℕ → ℤ := Nat.rec (fun d => if d = 1 then 1 else 0)
    (fun _ prev d => if d = 1 then 1 else
      -(∑ b ∈ d.properDivisors, (a344695 (d / b) : ℤ) * prev b))
  ∀ n : ℕ, 1 ≤ n → n < 900 → 3 ≤ n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) → m n = 0 →
    v (Nat.log 2 n) n ≠ 0

/-- Remaining powerful three-prime range `900 ≤ n`. -/
def H2 : Prop :=
  let m : ℕ → ZMod 2 := fun n => if ∃ s ∈ Finset.range (n + 1),
    s % 2 = 1 ∧ (∀ p ∈ s.primeFactors, ¬ p ^ 2 ∣ s) ∧ (n = s ^ 2 ∨ n = 2 * s ^ 2) then 1 else 0
  let v : ℕ → ℕ → ℤ := Nat.rec (fun d => if d = 1 then 1 else 0)
    (fun _ prev d => if d = 1 then 1 else
      -(∑ b ∈ d.properDivisors, (a344695 (d / b) : ℤ) * prev b))
  ∀ n : ℕ, 900 ≤ n → 3 ≤ n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) → m n = 0 →
    v (Nat.log 2 n) n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a347228_R1_H2_R1.H2 := by
  intro h1 h2 n hn1 hcard hpow hm
  by_cases hlt : n < 900
  · exact h1 n hn1 hlt hcard hpow hm
  · exact h2 n (by omega) hcard hpow hm

end OMA.R_oeis_a347228_R1_H2_R1_H2_R1
