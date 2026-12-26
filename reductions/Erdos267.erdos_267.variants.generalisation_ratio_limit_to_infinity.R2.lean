import FormalConjectures.ErdosProblems.«267»

-- Reduction Erdos267.erdos_267.variants.generalisation_ratio_limit_to_infinity.R2 of Erdős Problem 267 — generalisation ratio limit to infinity
-- Credit: @Ethant35

/-!
# An integer recurrence criterion for sparse Fibonacci subsums

Author: Ethan

Rationality would produce a single integer sequence satisfying all the finite
tests below. The analytic truncation bounds and the carry argument are proved
here. The signed expansion and the finite obstruction remain as hypotheses.
-/

namespace OMA.R_Erdos267_erdos_267_variants_generalisation_ratio_limit_to_infinity_R2

open Finset Filter
open scoped goldenRatio

/-- Signed divisor expansion from Binet's formula. The contribution from a positive
index a has exponents (2j+1)a and signs (-1)^(aj). See C. M. Hong, Proof of
Erdős 267, hexagon:2612.05041v1, §2. Index zero contributes nothing. -/
def H1 : Prop :=
  ∀ n : ℕ → ℕ, StrictMono n →
    let c : ℕ → ℤ := fun i => ∑ k ∈ range (i + 1),
      if 0 < n k ∧ n k ∣ i ∧ (i / n k) % 2 = 1 then
        (-1 : ℤ) ^ (n k * (i / n k / 2)) else 0
    HasSum (fun i => (c i : ℝ) * (-ψ) ^ i)
      ((∑' k, 1 / (Nat.fib (n k) : ℝ)) * Real.sqrt 5 / 5)

/-- A finite integer obstruction. At each scale q, a single prefix must exclude
every initial carry. All tests for a given M use only n(0), ..., n(M).
The inequality at m = 0 leaves at most 24q + 1 initial values to check. -/
def H2 : Prop :=
  ∀ n : ℕ → ℕ, StrictMono n →
    (∀ A : ℕ, ∃ N : ℕ, ∀ k ≥ N, A * (k + 1) ≤ n (k + 1)) →
    let c : ℕ → ℤ := fun i => ∑ k ∈ range (i + 1),
      if 0 < n k ∧ n k ∣ i ∧ (i / n k) % 2 = 1 then
        (-1 : ℤ) ^ (n k * (i / n k / 2)) else 0
    ∀ q : ℕ, 0 < q → ∃ M : ℕ, ∀ b : ℕ → ℤ,
      b 1 = 3 * b 0 + (q : ℤ) * c 1 →
      (∀ i, i + 2 ≤ M → b (i + 2) = b (i + 1) + b i + (q : ℤ) * c (i + 2)) →
      ∃ m ≤ M, (q : ℤ) * (6 * (m : ℤ) + 12) < |b m|

/-- A linear envelope for all truncation errors, including the full sum at m = 0. -/
lemma series_tail {c : ℕ → ℤ} {x s : ℝ}
    (hx : 0 < x) (hx' : x ≤ 2 / 3)
    (hc : ∀ i, |(c i : ℝ)| ≤ (i : ℝ) + 1)
    (hs : HasSum (fun i => (c i : ℝ) * x ^ i) s) (m : ℕ) :
    |(∑ i ∈ range m, (c i : ℝ) * x ^ i) - s| ≤ (3 * (m : ℝ) + 9) * x ^ m := by
  let P (r : ℕ) := ∑ i ∈ range r, (c i : ℝ) * x ^ i
  have h : ∀ k r : ℕ, |P r - P (k + r)| ≤ (3 * (r : ℝ) + 9) * x ^ r := by
    intro k
    induction k with
    | zero =>
      intro r
      rw [zero_add, sub_self, abs_zero]
      positivity
    | succ k ih =>
      intro r
      rw [Nat.succ_add, ← Nat.add_succ]
      have hp : |P r - P (r + 1)| ≤ ((r : ℝ) + 1) * x ^ r := by
        dsimp [P]
        rw [sum_range_succ, sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos (pow_pos hx r)]
        exact mul_le_mul_of_nonneg_right (hc r) (pow_pos hx r).le
      refine (abs_sub_le _ (P (r + 1)) _).trans ((add_le_add hp (ih (r + 1))).trans ?_)
      rw [Nat.cast_add_one, pow_succ]
      have he := mul_le_mul_of_nonneg_left hx'
        (show 0 ≤ (3 * ((r : ℝ) + 1) + 9) * x ^ r by positivity)
      linarith
  have ht : Tendsto (fun k => P (k + m)) atTop (nhds s) :=
    hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat m)
  exact le_of_tendsto' ((tendsto_const_nhds (x := P m)).sub ht).abs (fun k => h k m)

/-- The golden ratio relation cancels the two preceding integer terms. -/
lemma project_carries {c b : ℕ → ℤ} {q : ℕ} {x : ℝ}
    (hx : x ^ 2 + x = 1) (hc : c 0 = 0)
    (hb : b 1 = 3 * b 0 + (q : ℤ) * c 1)
    (hr : ∀ i, b (i + 2) = b (i + 1) + b i + (q : ℤ) * c (i + 2))
    (m : ℕ) :
    ((b (m + 1) : ℝ) + x * b m) * x ^ (m + 1) =
      (q : ℝ) * (∑ i ∈ range (m + 2), (c i : ℝ) * x ^ i) +
        (b 0 : ℝ) * (1 + 2 * x) := by
  induction m with
  | zero =>
    simp only [zero_add, hb, sum_range_succ, sum_range_zero, hc, Int.cast_zero,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, pow_one, pow_zero]
    linear_combination (b 0 : ℝ) * hx
  | succ m ih =>
    rw [show m + 1 + 2 = m + 2 + 1 from rfl, sum_range_succ _ (m + 2)]
    rw [mul_add, add_right_comm ((q : ℝ) * _), ← ih, hr m]
    push_cast
    rw [pow_succ x (m + 1)]
    linear_combination ((b (m + 1) : ℝ) * x ^ (m + 1)) * hx

/-- Each projected carry has a linear bound. The remaining term is multiplied by
x at every step, so the same holds for the unprojected integer carries. -/
lemma carry_bound {c b : ℕ → ℤ} {q : ℕ} {x s : ℝ}
    (hx : 0 < x) (hx' : x ≤ 2 / 3) (hx2 : x ^ 2 + x = 1)
    (hc : ∀ i, |(c i : ℝ)| ≤ (i : ℝ) + 1) (hc0 : c 0 = 0)
    (hs : HasSum (fun i => (c i : ℝ) * x ^ i) s)
    (hz : (q : ℝ) * s + (b 0 : ℝ) * (1 + 2 * x) = 0)
    (hb : b 1 = 3 * b 0 + (q : ℤ) * c 1)
    (hr : ∀ i, b (i + 2) = b (i + 1) + b i + (q : ℤ) * c (i + 2))
    (m : ℕ) : |b m| ≤ (q : ℤ) * (6 * (m : ℤ) + 12) := by
  have hq : 0 ≤ (q : ℝ) := by positivity
  suffices |(b m : ℝ)| ≤ (q : ℝ) * (6 * (m : ℝ) + 12) by exact_mod_cast this
  induction m with
  | zero =>
    have hs0 := series_tail hx hx' hc hs 0
    simp only [sum_range_zero, zero_sub, abs_neg, Nat.cast_zero, mul_zero, zero_add, pow_zero,
      mul_one] at hs0
    have h0 : (b 0 : ℝ) * (1 + 2 * x) = -((q : ℝ) * s) := by linarith
    have h := congrArg abs h0
    rw [abs_mul, abs_of_pos (show 0 < 1 + 2 * x by positivity), abs_neg,
      abs_mul, abs_of_nonneg hq] at h
    rw [Nat.cast_zero]
    nlinarith [mul_le_mul_of_nonneg_left hs0 hq, mul_nonneg (abs_nonneg (b 0 : ℝ)) hx.le]
  | succ m ih =>
    have hp := project_carries hx2 hc0 hb hr m
    have he : ((b (m + 1) : ℝ) + x * b m) * x ^ (m + 1) =
        (q : ℝ) * ((∑ i ∈ range (m + 2), (c i : ℝ) * x ^ i) - s) := by
      rw [hp, mul_sub]
      linarith
    have ht := mul_le_mul_of_nonneg_left (series_tail hx hx' hc hs (m + 2)) hq
    rw [← abs_of_nonneg hq, ← abs_mul, ← he, abs_mul, abs_of_pos (pow_pos hx (m + 1)),
      abs_of_nonneg hq, pow_succ x (m + 1)] at ht
    have ha : |(b (m + 1) : ℝ) + x * b m| ≤ (q : ℝ) * (2 * (m : ℝ) + 10) := by
      apply (mul_le_mul_iff_left₀ (pow_pos hx (m + 1))).mp
      refine ht.trans ?_
      push_cast
      have hi := mul_le_mul_of_nonneg_left hx'
        (show 0 ≤ (q : ℝ) * (3 * ((m : ℝ) + 2) + 9) * x ^ (m + 1) by positivity)
      linarith
    have hb' := abs_sub ((b (m + 1) : ℝ) + x * b m) (x * b m)
    rw [add_sub_cancel_right, abs_mul, abs_of_pos hx] at hb'
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right hx' (abs_nonneg (b m : ℝ))]

theorem main : H1 → H2 → type_of% @Erdos267.erdos_267.variants.generalisation_ratio_limit_to_infinity := by
  intro hseries hescape n hn hg
  have hsp : ∀ A : ℕ, ∃ N : ℕ, ∀ k ≥ N, A * (k + 1) ≤ n (k + 1) := by
    intro A
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hg (A : ℝ))
    refine ⟨N, fun k hk => ?_⟩
    have ht := (le_div_iff₀ (show 0 < (k.succ : ℝ) by positivity)).1 (hN k hk)
    exact_mod_cast ht
  let c : ℕ → ℤ := fun i => ∑ k ∈ range (i + 1),
      if 0 < n k ∧ n k ∣ i ∧ (i / n k) % 2 = 1 then
        (-1 : ℤ) ^ (n k * (i / n k / 2)) else 0
  have hc0 : c 0 = 0 := by simp [c]
  have hc : ∀ i, |(c i : ℝ)| ≤ (i : ℝ) + 1 := by
    intro i
    have hci : |c i| ≤ (i : ℤ) + 1 := by
      unfold c
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _k ∈ range (i + 1), (1 : ℤ) := by
          apply sum_le_sum
          intro k _
          split <;> simp [abs_pow]
        _ = (i : ℤ) + 1 := by simp
    exact_mod_cast hci
  rintro ⟨r, hr⟩
  let q := 5 * r.den
  have hq : 0 < q := Nat.mul_pos (by decide) r.den_pos
  let z : ℕ → ℤ × ℤ := Nat.rec
    (-r.num, 3 * (-r.num) + (q : ℤ) * c 1)
    (fun i w => (w.2, w.2 + w.1 + (q : ℤ) * c (i + 2)))
  let b (m : ℕ) := (z m).1
  have hb : b 1 = 3 * b 0 + (q : ℤ) * c 1 := rfl
  have hrec : ∀ i, b (i + 2) = b (i + 1) + b i + (q : ℤ) * c (i + 2) :=
    fun _ => rfl
  let s := (∑' k, 1 / (Nat.fib (n k) : ℝ)) * Real.sqrt 5 / 5
  have hs : HasSum (fun i => (c i : ℝ) * (-ψ) ^ i) s := hseries n hn
  have hz : (q : ℝ) * s + (b 0 : ℝ) * (1 + 2 * -ψ) = 0 := by
    have hb0 : b 0 = -r.num := rfl
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    unfold s q
    rw [← hr, Rat.cast_def, hb0, Real.goldenConj]
    push_cast
    field_simp
    ring
  have hx : 0 < -ψ := neg_pos.2 Real.goldenConj_neg
  have hx2 : (-ψ) ^ 2 + -ψ = 1 := by rw [neg_sq, Real.goldenConj_sq]; ring
  have hx' : -ψ ≤ 2 / 3 := by nlinarith
  obtain ⟨M, hM⟩ := hescape n hn hsp q hq
  obtain ⟨m, _, hm⟩ := hM b hb (fun i _ => hrec i)
  exact (not_lt_of_ge (carry_bound hx hx' hx2 hc hc0 hs hz hb hrec m)) hm

end OMA.R_Erdos267_erdos_267_variants_generalisation_ratio_limit_to_infinity_R2
