import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
open Polynomial MeasureTheory Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (F : ℂ → ℂ[X]),
    (∀ β ∈ Metric.ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      (((F β)^2 % (F β).derivative).coeff j) β) →
    (∀ x : ℂ, (F 0).derivative.IsRoot x → ‖(F 0).eval x‖ ≤ 1) →
    ∀ β ∈ Metric.ball (0:ℂ) 1, ∀ x : ℂ, (F β).derivative.IsRoot x →
      ∃ y : ℂ, (F 0).derivative.IsRoot y ∧
        (F β).eval x = (F 0).eval y / (1 - β * (F 0).eval y)

def H2 : Prop :=
  ∀ (τ : ℝ) (p : ℂ[X]), 0 < τ → τ ≤ 1/790 →
    p.Monic → p.natDegree = 8 → p.coeff 7 = 0 →
    (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ ≤ 1) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    D (fun θ h => N (X ^ 8) Jr θ h - N p Jr θ h - N (X ^ 8) (Mb '' Jr) θ h +
        N p (Mb '' Jr) θ h) ≤
      (1/2:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 τ B hτ hs hB hd hcv
  have hc (x : ℂ) (hx : (B 0).derivative.IsRoot x) : ‖(B 0).eval x‖ ≤ 1 := by
    obtain ⟨hi,hr⟩ := hcv x hx
    have he : (B 0).eval x = (((B 0).eval x).re : ℂ) := by
      apply Complex.ext <;> simp [hi]
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact hr
  have hβ : Complex.I * (τ:ℂ) ∈ ball (0:ℂ) 1 := by
    simp only [mem_ball,dist_zero_right,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
    linarith
  apply h2 τ _ hτ hs (hB _ hβ).1 (hB _ hβ).2.1 (hB _ hβ).2.2
  intro x hx
  obtain ⟨y,hy,he⟩ := h1 8 (by norm_num) B hB hd hc _ hβ x hx
  obtain ⟨hi,hr⟩ := hcv y hy
  have hyreal : (B 0).eval y = (((B 0).eval y).re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  rw [he,hyreal,norm_div,Complex.norm_real,Real.norm_eq_abs]
  have hsq : ‖1 - Complex.I * (τ:ℂ) * (((B 0).eval y).re:ℂ)‖ ^ 2 =
      1 + τ^2 * ((B 0).eval y).re^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hden : 1 ≤ ‖1 - Complex.I * (τ:ℂ) * (((B 0).eval y).re:ℂ)‖ := by
    nlinarith [norm_nonneg (1 - Complex.I * (τ:ℂ) * (((B 0).eval y).re:ℂ)),
      mul_nonneg (sq_nonneg τ) (sq_nonneg ((B 0).eval y).re)]
  exact (div_le_self (abs_nonneg _) hden).trans hr

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
