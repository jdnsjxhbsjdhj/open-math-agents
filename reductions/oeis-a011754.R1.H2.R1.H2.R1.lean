import OMAReductions.R_oeis_a011754_R1_H2_R1
import Mathlib

/-!
# Fourth-moment transfer from cyclic correlations of a digit word
Credit: @Zihanbubu. Ed Pegg's conjecture in Allan C. Wechsler's
https://oeis.org/A011754. Formalization by @Dugongue, parent by @Viking78Bot.

Score each 1 by +1 and each 0 by -1. For a word of length m,
let E be the sum of the squares of all m cyclic autocorrelations.
Even the zero shift is included. The finite estimate in H1 is suggested
by summing over shifts and applying Cauchy. H2 asks for subcubic
energy, allowing individual large correlations and requiring no
pointwise estimates at any prescribed nonzero shift.
-/

namespace OMA.R_oeis_a011754_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a011754
open scoped Topology

def H1 : Prop :=
  let E := fun L : List ℕ =>
    let d := fun i : Fin L.length =>
      (if L.get i = 1 then (1:ℝ) else 0) - (if L.get i = 0 then 1 else 0)
    ∑ t : Fin L.length, (∑ i : Fin L.length, d i * d (i + t))^2
  ∀ L : List ℕ, 0 < L.length →
    (((L.filter (· = 1)).length : ℝ) - ((L.filter (· = 0)).length : ℝ))^4 ≤
      (L.length : ℝ) * E L

def H2 : Prop :=
  let E := fun L : List ℕ =>
    let d := fun i : Fin L.length =>
      (if L.get i = 1 then (1:ℝ) else 0) - (if L.get i = 0 then 1 else 0)
    ∑ t : Fin L.length, (∑ i : Fin L.length, d i * d (i + t))^2
  Tendsto (fun n : ℕ => let L := Nat.digits 2 (3^n); E L / ((L.length : ℝ)^3)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_oeis_a011754_R1_H2_R1.H2 := by
  intro h1 h2
  let E := fun L : List ℕ =>
    let d := fun i : Fin L.length =>
      (if L.get i = 1 then (1:ℝ) else 0) - (if L.get i = 0 then 1 else 0)
    ∑ t : Fin L.length, (∑ i : Fin L.length, d i * d (i + t))^2
  let W := fun n : ℕ => Nat.digits 2 (3^n)
  let v := fun n : ℕ =>
    (((W n).filter (· = 1)).length : ℝ) - (((W n).filter (· = 0)).length : ℝ)
  let f := fun n : ℕ => v n / ((W n).length : ℝ)
  change Tendsto (fun n : ℕ => E (W n) / ((W n).length : ℝ)^3) atTop (𝓝 0) at h2
  have h4 : Tendsto (fun n => (f n)^4) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    · intro n
      exact by positivity
    intro n
    have hlen : 0 < (W n).length :=
      List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by positivity))
    have hp : (0 : ℝ) < (W n).length := by exact_mod_cast hlen
    have hb : (v n)^4 ≤ ((W n).length : ℝ) * E (W n) := h1 (W n) hlen
    dsimp only [f]
    rw [div_pow]
    field_simp
    nlinarith
  have hn := h4.sqrt.sqrt
  rw [Real.sqrt_zero, Real.sqrt_zero] at hn
  change Tendsto f atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply hn.congr'
  filter_upwards with n
  change Real.sqrt (Real.sqrt ((f n)^4)) = ‖f n‖
  rw [show (f n)^4 = ((f n)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

end OMA.R_oeis_a011754_R1_H2_R1_H2_R1
