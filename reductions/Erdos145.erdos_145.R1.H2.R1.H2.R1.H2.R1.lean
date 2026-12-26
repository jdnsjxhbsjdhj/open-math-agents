import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1
import Mathlib

/-! Runs of non-squarefree numbers. Every real exponent r at or beyond 11/3
is dominated by the natural exponent ceil r, and the finitely many short
run lengths below a cutoff K are absorbed by the trivial count of starts. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1
open Finset Filter
open scoped Topology

/-- Trivial count: there are at most 7x possible starting points. -/
def H1 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ x : ℝ, 1 ≤ x → ∀ k : ℕ, ((bad x k).card : ℝ) ≤ 7 * x

/-- Open core: natural exponents n at least 4, long runs only (k at least K). -/
def H2 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ n : ℕ, 4 ≤ n → ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, K ≤ k →
    ((2:ℝ)^n)^k * ((bad x k).card : ℝ) ≤ C*x

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1.H2 := by
  intro triv core r hr
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨K, C, hC, hb⟩ := core ⌈r⌉₊ (by
    have h3 : (3:ℝ) < ⌈r⌉₊ := lt_of_lt_of_le (by linarith) (Nat.le_ceil r)
    exact_mod_cast h3)
  set n := ⌈r⌉₊ with hn
  have base : (2:ℝ)^r ≤ (2:ℝ)^n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil r)
  have b1 : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have rp : (0:ℝ) ≤ (2:ℝ)^r := by positivity
  refine ⟨C + 7 * ((2:ℝ)^n)^K, by positivity, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1:ℝ)] with x hx x1
  intro k
  have hx0 : (0:ℝ) ≤ x := by linarith
  have tk := triv x x1 k
  have cpos : (0:ℝ) ≤ ((((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)).card : ℕ) : ℝ) := Nat.cast_nonneg _
  have pw : ((2:ℝ)^r)^k ≤ ((2:ℝ)^n)^k := pow_le_pow_left₀ rp base k
  by_cases hk : K ≤ k
  · have h := hx k hk
    have h2 := mul_le_mul_of_nonneg_right pw cpos
    have h3 : 0 ≤ 7 * ((2:ℝ)^n)^K * x := by positivity
    simp only at h tk ⊢
    nlinarith
  · have hkK : k ≤ K := by omega
    have pK : ((2:ℝ)^n)^k ≤ ((2:ℝ)^n)^K := pow_le_pow_right₀ b1 hkK
    have h2 := mul_le_mul_of_nonneg_right (pw.trans pK) cpos
    have h4 := mul_le_mul_of_nonneg_left tk (show (0:ℝ) ≤ ((2:ℝ)^n)^K by positivity)
    have h5 : 0 ≤ C * x := by positivity
    simp only at tk ⊢
    nlinarith
end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1
