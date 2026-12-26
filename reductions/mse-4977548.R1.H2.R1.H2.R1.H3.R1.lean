import OMAReductions.R_mse_4977548_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mse-4977548.R1.H2.R1.H2.R1.H3.R1 of step mse-4977548.R1.H2.R1.H2.R1.H3
-- Credit: @MonMothma1ABY

/-!
# A Fourier criterion for the negative even shifts

Write m = 2k. Record an odd semiprime as 2a+1 and an odd prime as 2b+1.
The equation is now a+k=b. The two windows below put both a+k and b
strictly below the modulus X+1. Thus the Fourier test is exact, with no
cyclic wraparound. Working in these coordinates also absorbs parity.

Split the nonzero frequencies t into those with a small multiple near
zero and the rest. In other words, t/(X+1) is on a major arc if it is
within B/(d*(X+1)) of some fraction with denominator d at most B.
Here B is the integer base-two logarithm of X+1. The zero mode pays
for the two possible deficits, each at most half its mass, one strict.

These are sufficient estimates, not asserted asymptotics. The major arc
bound is needed along arbitrarily large cutoffs. The one-sided minor
arc bound is needed eventually, with a threshold depending on k.
-/

namespace OMA.R_mse_4977548_R1_H2_R1_H2_R1_H3_R1

open Finset
open scoped Classical

/-- Turning a nonzero correlation into an equality of natural numbers. -/
lemma recover {N : ℕ} [NeZero N] (k : ℕ) (A P : Finset ℕ)
    (ha : ∀ a ∈ A, a + k < N) (hb : ∀ b ∈ P, b < N)
    (F : ZMod N → ℂ)
    (hf : ∀ t, F t =
      (∑ a ∈ A, ZMod.stdAddChar (t * (↑(a+k) : ZMod N))) *
      (∑ b ∈ P, ZMod.stdAddChar (t * (-(b : ZMod N)))))
    (h : (∑ t, F t) ≠ 0) :
    ∃ a ∈ A, ∃ b ∈ P, a + k = b := by
  by_contra! hmiss
  apply h
  simp only [hf, sum_mul]
  simp only [mul_sum, ← AddChar.map_add_eq_mul, ← mul_add, ← sub_eq_add_neg]
  rw [sum_comm]
  apply sum_eq_zero
  intro a hA
  rw [sum_comm]
  apply sum_eq_zero
  intro b hP
  have hne : (↑(a+k) : ZMod N) - ↑b ≠ 0 := by
    rw [Ne, sub_eq_zero, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (ha a hA), Nat.mod_eq_of_lt (hb b hP)]
    exact hmiss a hA b hP
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), if_neg hne, Nat.cast_zero]

/-- Reassemble the two estimates, including the exact zero frequency. -/
lemma positive {N : ℕ} [NeZero N] (F : ZMod N → ℂ) (M : Finset (ZMod N))
    (hM : M ⊆ univ.erase 0) (mass : ℝ) (h0 : (F 0).re = mass)
    (hmaj : -mass < 2 * (∑ t ∈ M, F t).re)
    (hmin : -mass ≤ 2 * (∑ t ∈ (univ.erase 0) \ M, F t).re) :
    (∑ t, F t) ≠ 0 := by
  intro h
  rw [← sum_erase_add _ F (mem_univ 0), ← sum_sdiff hM] at h
  have he := congrArg Complex.re h
  rw [Complex.add_re, Complex.add_re, Complex.zero_re, h0] at he
  linarith

/-- The nonzero major arcs, along a sequence of growing windows. -/
def H1 : Prop :=
  ∀ k : ℕ, 2198 < k → ∀ L : ℕ, ∃ X : ℕ, L ≤ X ∧
    let A := (range (X+1-k)).filter fun a => (2*a+1).IsSemiprime
    let P := (range (X+1)).filter fun b => (2*b+1).Prime
    let F := fun t : ZMod (X+1) =>
      (∑ a ∈ A, ZMod.stdAddChar (t * (↑(a+k) : ZMod (X+1)))) *
      (∑ b ∈ P, ZMod.stdAddChar (t * (-(b : ZMod (X+1)))))
    let B := Nat.log 2 (X+1)
    let M := (univ.erase (0 : ZMod (X+1))).filter fun t =>
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ B ∧
        (((d : ZMod (X+1)) * t).val ≤ B ∨ (-((d : ZMod (X+1)) * t)).val ≤ B)
    (-((A.card : ℝ) * P.card)) < 2 * (∑ t ∈ M, F t).re

/-- A one-sided bound on the remaining frequencies for all large windows. -/
def H2 : Prop :=
  ∀ k : ℕ, 2198 < k → ∃ L : ℕ, ∀ X : ℕ, L ≤ X →
    let A := (range (X+1-k)).filter fun a => (2*a+1).IsSemiprime
    let P := (range (X+1)).filter fun b => (2*b+1).Prime
    let F := fun t : ZMod (X+1) =>
      (∑ a ∈ A, ZMod.stdAddChar (t * (↑(a+k) : ZMod (X+1)))) *
      (∑ b ∈ P, ZMod.stdAddChar (t * (-(b : ZMod (X+1)))))
    let B := Nat.log 2 (X+1)
    let M := (univ.erase (0 : ZMod (X+1))).filter fun t =>
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ B ∧
        (((d : ZMod (X+1)) * t).val ≤ B ∨ (-((d : ZMod (X+1)) * t)).val ≤ B)
    (-((A.card : ℝ) * P.card)) ≤ 2 * (∑ t ∈ (univ.erase 0) \ M, F t).re

theorem main : H1 → H2 → OMA.R_mse_4977548_R1_H2_R1_H2_R1.H3 := by
  rintro h1 h2 m hm ⟨k, rfl⟩
  have hk : 2198 < k := by omega
  obtain ⟨L, hL⟩ := h2 k hk
  obtain ⟨X, hX, hmaj⟩ := h1 k hk L
  have hmin := hL X hX
  let A := (range (X+1-k)).filter fun a => (2*a+1).IsSemiprime
  let P := (range (X+1)).filter fun b => (2*b+1).Prime
  let F := fun t : ZMod (X+1) =>
    (∑ a ∈ A, ZMod.stdAddChar (t * (↑(a+k) : ZMod (X+1)))) *
    (∑ b ∈ P, ZMod.stdAddChar (t * (-(b : ZMod (X+1)))))
  let B := Nat.log 2 (X+1)
  let M := (univ.erase (0 : ZMod (X+1))).filter fun t =>
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ B ∧
      (((d : ZMod (X+1)) * t).val ≤ B ∨ (-((d : ZMod (X+1)) * t)).val ≤ B)
  have hM : M ⊆ univ.erase 0 := filter_subset _ _
  have h0 : (F 0).re = (A.card : ℝ) * P.card := by
    simp [F, AddChar.map_zero_eq_one]
  have hn := positive F M hM _ h0 hmaj hmin
  obtain ⟨a, ha, b, hb, he⟩ := recover k A P
    (fun a ha => by
      have := mem_range.mp (mem_filter.mp ha).1
      omega)
    (fun b hb => mem_range.mp (mem_filter.mp hb).1) F (fun _ => rfl) hn
  refine ⟨2*b+1, (mem_filter.mp hb).2, ?_⟩
  rw [show 2*b+1 - (k+k) = 2*a+1 by omega]
  exact (mem_filter.mp ha).2

end OMA.R_mse_4977548_R1_H2_R1_H2_R1_H3_R1
