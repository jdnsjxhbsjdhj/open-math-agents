import OMAReductions.R_oeis_a205321_R1_H2_R1

-- Reduction oeis-a205321.R1.H2.R1.H2.R1 of step oeis-a205321.R1.H2.R1.H2
-- Credit: @MonMothma1ABY
-- Source: https://oeis.org/A205321

/-!
Separate the number of twin primes from their distribution modulo powers of two.
For fixed q = 2^m and T twin centers below X, it suffices that each nonzero
frequency has real Fourier coefficient at least -(T + C)/q, where C may
depend on q but not X. No upper bound on any coefficient is required.

Indeed if all centers miss the zero residue, summing the coefficients over
the q - 1 nonzero frequencies gives exactly -T. Their lower bounds then
imply T ≤ (q - 1) C. At q = 2^(2n), a positive center divisible by q is
automatically large enough to produce the required nonnegative k.

Both hypotheses are open. The second alone allows any finite set of centers.
-/

namespace OMA.R_oeis_a205321_R1_H2_R1_H2_R1

open Finset

/-- The ordinary twin prime conjecture in counting form. -/
def H1 : Prop := ∀ B : ℕ, ∃ X : ℕ,
  B < ((range X).filter fun c => (c - 1).Prime ∧ (c + 1).Prime).card

/-- A one-sided bound for each nonzero dyadic frequency, with a fixed additive loss. -/
def H2 : Prop := ∀ m : ℕ, ∃ C : ℕ, ∀ X : ℕ, ∀ a : ZMod (2 ^ m), a ≠ 0 →
    let S := (range X).filter fun c => (c - 1).Prime ∧ (c + 1).Prime;
    -((S.card : ℝ) + C) ≤ ((2 ^ m : ℕ) : ℝ) *
      ∑ c ∈ S, (ZMod.stdAddChar (a * (c : ZMod (2 ^ m)))).re

/-- A missing zero residue forces a specific Fourier sum, for any nonzero modulus. -/
lemma missing {q : ℕ} [NeZero q] {c : ℕ} (hc : ¬ q ∣ c) :
    ∑ a ∈ (univ : Finset (ZMod q)).erase 0,
      (ZMod.stdAddChar (a * (c : ZMod q))).re = -1 := by
  have h : (c : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff c q).mp hc
  rw [sum_erase_eq_sub (mem_univ _), ← Complex.re_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), if_neg h]
  simp [AddChar.map_zero_eq_one]

/-- A finite threshold for hitting the zero residue. -/
lemma hit {q C : ℕ} [NeZero q] (S : Finset ℕ) (hsize : (q - 1) * C < S.card)
    (h : ∀ a : ZMod q, a ≠ 0 →
      -((S.card : ℝ) + C) ≤ (q : ℝ) * ∑ c ∈ S, (ZMod.stdAddChar (a * (c : ZMod q))).re) :
    ∃ c ∈ S, q ∣ c := by
  by_contra! hmiss
  let A := (univ : Finset (ZMod q)).erase 0
  have hsum := sum_le_sum (s := A) (fun a ha => h a (mem_erase.mp ha).1)
  have hcard : (A.card : ℝ) = (q : ℝ) - 1 := by
    dsimp [A]
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      Nat.cast_sub (show 1 ≤ q from Nat.pos_of_ne_zero (NeZero.ne q)), Nat.cast_one]
  have hs : ((q : ℝ) - 1) * C < S.card := by
    rw [← hcard]
    have ha : A.card = q - 1 := by
      dsimp [A]
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    rw [ha]
    exact_mod_cast hsize
  have htotal : (∑ c ∈ S, ∑ a ∈ A, (ZMod.stdAddChar (a * (c : ZMod q))).re) =
      -(S.card : ℝ) := by
    calc
      _ = ∑ _c ∈ S, (-1 : ℝ) := sum_congr rfl (fun c hc => missing (hmiss c hc))
      _ = _ := by simp
  rw [sum_const, nsmul_eq_mul, hcard, ← mul_sum, sum_comm, htotal] at hsum
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a205321_R1_H2_R1.H2 := by
  intro h₁ h₂ n _ _
  obtain ⟨C, hC⟩ := h₂ (n + n)
  obtain ⟨X, hX⟩ := h₁ ((2 ^ (n + n) - 1) * C)
  obtain ⟨c, hc, hd⟩ := hit (q := 2 ^ (n + n)) (C := C) _ hX (hC X)
  obtain ⟨_, hp, hp'⟩ := mem_filter.mp hc
  have hpos : 0 < c := by have := hp.two_le; omega
  have hbig := Nat.le_of_dvd hpos hd
  rw [pow_add] at hbig
  have hdiv : 2 ^ n ∣ c := (pow_dvd_pow 2 (Nat.le_add_right n n)).trans hd
  have hle := (Nat.le_div_iff_mul_le (by positivity : 0 < (2 : ℕ) ^ n)).mpr hbig
  refine ⟨c / 2 ^ n - 2 ^ n, ?_⟩
  rw [Nat.add_sub_of_le hle, Nat.div_mul_cancel hdiv]
  exact ⟨hp, hp'⟩

end OMA.R_oeis_a205321_R1_H2_R1_H2_R1
