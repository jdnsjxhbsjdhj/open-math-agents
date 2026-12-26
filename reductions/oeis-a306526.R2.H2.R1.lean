import OMAReductions.R_oeis_a306526_R2
import Mathlib

/-!
# Separating smooth prime envelopes from the digit problem
Credit: @Zihanbubu. Source: https://oeis.org/A306526 and A306521.
Statement by @FASCKS. Phase window as in the parent and @para1lel's PR 259261.

At crossing size, log k is on the scale of sqrt(b log b). Thus a gap
of order k / log^2 k in the prime estimates should be smaller than
the digit margin on the scale k / b away from the window endpoints.
H3 and H4 involve no primes at all. H2 is a uniform explicit estimate,
not merely a relative asymptotic. H1 asks for a first moment under
translation. Its difference at two shifts counts the half-open
interval, including phases exactly at the left boundary.
-/

namespace OMA.R_oeis_a306526_R2_H2_R1
open Filter Finset OMA.S_oeis_a306526
open scoped Topology

def H1 : Prop :=
  let f := fun b : ℕ => Real.sqrt ((b:ℝ) / Real.log b)
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    Tendsto (fun n : ℕ => (∑ b ∈ Icc 2 n, Int.fract (f b - t)) / n) atTop (𝓝 (1/2))

def H2 : Prop :=
  ∀ k : ℕ, 2 < k →
    ((k : ℝ) / (Real.log k + 1)) ≤ Nat.primeCounting k ∧
    (Nat.primeCounting k : ℝ) ≤ ((k : ℝ) / Real.log k + 4 * k / (Real.log k)^2)

def H3 : Prop :=
  let f := fun b : ℕ => Real.sqrt ((b:ℝ) / Real.log b)
  let M := fun b : ℕ => ∑ j ∈ range ⌈f b⌉₊, (b-1)^(j+1)
  ∀ δ : ℝ, 0 < δ → δ < 1/8 → ∀ᶠ b : ℕ in atTop,
    ((1/2 + δ ≤ Int.fract (f b) ∧ Int.fract (f b) < 3/4 - δ) →
      ∃ L U : ℕ, 2 < L ∧ L < U ∧
        (∀ k : ℕ, 2 < k → k ≤ L → (zeroDigitCount b k : ℝ) < ((k : ℝ) / (Real.log k + 1))) ∧
        (∀ k : ℕ, U ≤ k → ((k : ℝ) / Real.log k + 4 * k / (Real.log k)^2) < zeroDigitCount b k) ∧
        (∀ k : ℕ, L ≤ k → k ≤ U → zeroDigitCount b k + M b = k+1))

def H4 : Prop :=
  let f := fun b : ℕ => Real.sqrt ((b:ℝ) / Real.log b)
  ∀ δ : ℝ, 0 < δ → δ < 1/8 → ∀ᶠ b : ℕ in atTop,
    ((Int.fract (f b) < 1/2 - δ ∨ 3/4 + δ ≤ Int.fract (f b)) →
      ∃ i j : ℕ, 2 < i ∧ i < j ∧ ((i : ℝ) / Real.log i + 4 * i / (Real.log i)^2) < zeroDigitCount b i ∧
        (zeroDigitCount b j : ℝ) < ((j : ℝ) / (Real.log j + 1)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a306526_R2.H2 := by
  intro hav hp hin hout
  let f := fun b : ℕ => Real.sqrt ((b:ℝ) / Real.log b)
  constructor
  · intro l u hl hlu hu
    have shift (x t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
        Int.fract (x - t) = Int.fract x - t + (if Int.fract x < t then 1 else 0) := by
      have ha := Int.fract_nonneg x
      have hb := Int.fract_lt_one x
      split
      · apply Int.fract_eq_iff.mpr
        refine ⟨by linarith, by linarith, ⌊x⌋ - 1, ?_⟩
        push_cast
        unfold Int.fract
        ring
      · apply Int.fract_eq_iff.mpr
        refine ⟨by linarith, by linarith, ⌊x⌋, ?_⟩
        unfold Int.fract
        ring
    have hit (x : ℝ) :
        (if l ≤ Int.fract x ∧ Int.fract x < u then (1:ℝ) else 0) =
          Int.fract (x-u) - Int.fract (x-l) + (u-l) := by
      rw [shift x u (by linarith) hu, shift x l hl (by linarith)]
      split_ifs <;> grind
    have H : Tendsto (fun n : ℕ => 1 - 1 / (n:ℝ)) atTop (𝓝 (1-0 : ℝ)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hv := ((hav u (by linarith) hu).sub (hav l hl (by linarith))).add (H.mul_const (u-l))
    rw [show (1:ℝ)/2 - 1/2 + (1-0)*(u-l) = u-l by ring] at hv
    apply hv.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hc : ((Icc 2 n).card : ℝ) = n - 1 := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega)]
      push_cast
      ring
    have hs := sum_congr (s₁ := Icc 2 n) rfl (fun b _ => hit (f b))
    rw [sum_boole, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hc] at hs
    dsimp only [f] at hs ⊢
    rw [hs]
    field_simp
  intro δ hd hd'
  filter_upwards [hin δ hd hd', hout δ hd hd'] with b h1 h2
  constructor
  · intro h
    obtain ⟨L,U,hL,hU,ha,hb,hc⟩ := h1 h
    refine ⟨L,U,hL,hU,?_,?_,hc⟩
    · intro k hk hk'
      exact_mod_cast lt_of_lt_of_le (ha k hk hk') (hp k hk).1
    · intro k hk
      exact_mod_cast lt_of_le_of_lt (hp k (by omega)).2 (hb k hk)
  · intro h
    obtain ⟨i,j,hi,ij,hx,hy⟩ := h2 h
    refine ⟨i,j,hi,ij,?_,?_⟩
    · exact_mod_cast lt_of_le_of_lt (hp i hi).2 hx
    · exact_mod_cast lt_of_lt_of_le hy (hp j (by omega)).1

end OMA.R_oeis_a306526_R2_H2_R1
