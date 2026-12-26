import OMAReductions.R_OeisA228828_conjecture_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

-- Reduction OeisA228828.conjecture.R1.H2.R2 of step OeisA228828.conjecture.R1.H2
-- Credit: @Handfulhappiness
-- Source: https://oeis.org/A228828

/-!
A sparse von Mangoldt sum and the cost of proper powers.

For X ≤ n < X³ the sampled integer lies strictly between n² and (n+1)²
and hence below X⁶. Each sample is distinct. Unless there is a prime
sample, only prime powers of exponent at least three can contribute.
Their bases are at most X². A fixed prime p costs at most log(X⁶) in
total, since each exponent contributes log p.

H1 is the open analytic input. It asks only for a weighted sum exceeding
this budget at arbitrarily large scales, not for an asymptotic formula.
H2 is a general estimate independent of the sequence.
-/

namespace OMA.R_OeisA228828_conjecture_R1_H2_R2

open scoped ArithmeticFunction
open Finset

private lemma between_squares (n : ℕ) (hn : 2 ≤ n) :
    n ^ 2 < n ^ 2 + Nat.primeCounting n ∧
    n ^ 2 + Nat.primeCounting n < (n + 1) ^ 2 := by
  have hpos : Nat.primeCounting n ≠ 0 :=
    mt Nat.primeCounting_eq_zero_iff.mp (by omega)
  have hle : Nat.primeCounting n ≤ n + 1 := Nat.count_le Nat.Prime
  constructor
  · omega
  · nlinarith

private lemma not_square_between {n m : ℕ} (h : n ^ 2 < m) (h' : m < (n + 1) ^ 2) :
    ¬IsSquare m := by
  rintro ⟨a, ha⟩
  rw [← pow_two] at ha
  rcases le_or_gt a n with hle | hgt
  · exact h.not_ge (ha.le.trans (Nat.pow_le_pow_left hle 2))
  · exact h'.not_ge ((Nat.pow_le_pow_left hgt 2).trans ha.ge)

/-- A lower bound along a subsequence of scales. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    (Nat.primeCounting (X ^ 2) : ℝ) * Real.log (↑((X ^ 2) ^ 3) : ℝ) <
      ∑ n ∈ Ico X (X ^ 3), Λ (n ^ 2 + Nat.primeCounting n)

/-- A uniform budget for the nonprime, nonsquare terms of any sample below Y³. -/
def H2 : Prop :=
  ∀ (Y : ℕ) (S : Finset ℕ), 2 ≤ Y →
    (∀ m ∈ S, m < Y ^ 3 ∧ ¬m.Prime ∧ ¬IsSquare m) →
    ∑ m ∈ S, Λ m ≤ (Nat.primeCounting Y : ℝ) * Real.log (↑(Y ^ 3) : ℝ)

theorem main : H1 → H2 → OMA.R_OeisA228828_conjecture_R1.H2 := by
  classical
  intro hlower hbudget M hM
  obtain ⟨X, hX, hmass⟩ := hlower M
  let f : ℕ → ℕ := fun n => n ^ 2 + Nat.primeCounting n
  let I := Ico X (X ^ 3)
  have hmono : StrictMono f := by
    intro a b hab
    exact Nat.add_lt_add_of_lt_of_le (Nat.pow_lt_pow_left hab (by decide : 2 ≠ 0))
      (Nat.monotone_primeCounting hab.le)
  by_contra hnone
  have hbound := hbudget (X ^ 2) (I.image f) (by nlinarith : 2 ≤ X ^ 2)
  have hgood : ∀ m ∈ I.image f, m < (X ^ 2) ^ 3 ∧ ¬m.Prime ∧ ¬IsSquare m := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    obtain ⟨hlo, hhi⟩ := between_squares n (by omega)
    refine ⟨?_, ?_, not_square_between hlo hhi⟩
    · calc
        f n < (n + 1) ^ 2 := hhi
        _ ≤ (X ^ 3) ^ 2 := Nat.pow_le_pow_left hu 2
        _ = (X ^ 2) ^ 3 := by ring
    · intro hp
      obtain ⟨j, hj⟩ := (Nat.subset_range_nth (p := fun k => (f k).Prime)) hp
      apply hnone
      refine ⟨j, ?_⟩
      change OeisA228828.a j = n at hj
      omega
  specialize hbound hgood
  rw [sum_image hmono.injective.injOn] at hbound
  exact hmass.not_ge hbound

end OMA.R_OeisA228828_conjecture_R1_H2_R2
