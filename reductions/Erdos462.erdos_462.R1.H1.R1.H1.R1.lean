import OMAReductions.R_Erdos462_erdos_462_R1_H1_R1
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness

namespace OMA.R_Erdos462_erdos_462_R1_H1_R1_H1_R1

open Filter Topology

-- Square-root cancellation up to an arbitrary power loss.
def H1 : Prop :=
  ∀ σ : ℝ, 1 / 2 < σ → ∃ C : ℝ, ∀ N : ℕ,
    ‖∑ n ∈ Finset.range N, (ArithmeticFunction.moebius n : ℂ)‖ ≤ C * (N : ℝ) ^ σ

-- Abel summation for bounded coefficients. Only require agreement with
-- the unordered LSeries in the half-plane of absolute convergence.
def H2 : Prop :=
  ∀ a : ℕ → ℂ, (∀ n : ℕ, ‖a n‖ ≤ 1) →
    (∀ σ : ℝ, 1 / 2 < σ → ∃ C : ℝ, ∀ N : ℕ,
      ‖∑ n ∈ Finset.range N, a n‖ ≤ C * (N : ℝ) ^ σ) →
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s : ℂ | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = LSeries a s

-- Remove the simple pole before applying analytic uniqueness.
def H3 : Prop :=
  ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re} ∧
    ∀ s : ℂ, s ≠ 1 → G s = (s - 1) * riemannZeta s

theorem main : H1 → H2 → H3 → OMA.R_Erdos462_erdos_462_R1_H1_R1.H1 := by
  intro hM hAbel hPole z hz hlt hzero
  obtain ⟨F, hF, hSeries⟩ := hAbel (fun n => (ArithmeticFunction.moebius n : ℂ))
    (by
      intro n
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)) hM
  obtain ⟨G, hG, hReg⟩ := hPole
  have hEq : (fun s => G s * F s) =ᶠ[𝓝 (2 : ℂ)] (fun s => s - 1) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with s hs
    change 1 < s.re at hs
    have hn : s ≠ 1 := by rintro rfl; simp at hs
    rw [hReg s hn, hSeries s hs, mul_assoc, ← LSeries_one_eq_riemannZeta hs,
      LSeries_one_mul_Lseries_moebius hs, mul_one]
  have hId : AnalyticOnNhd ℂ (fun s : ℂ => s - 1) {s : ℂ | 1 / 2 < s.re} :=
    analyticOnNhd_id.sub analyticOnNhd_const
  have he := (hG.mul hF).eqOn_of_preconnected_of_eventuallyEq hId
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected
    (show (2 : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} by norm_num) hEq hz
  have hn : z ≠ 1 := by rintro rfl; simp at hlt
  change G z * F z = z - 1 at he
  rw [hReg z hn, hzero, mul_zero, zero_mul] at he
  exact hn (sub_eq_zero.mp he.symm)

end OMA.R_Erdos462_erdos_462_R1_H1_R1_H1_R1
