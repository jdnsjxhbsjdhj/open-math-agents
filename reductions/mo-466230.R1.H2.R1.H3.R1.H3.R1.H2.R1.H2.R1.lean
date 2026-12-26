import OMAReductions.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Separate the finite sinc bound from the comparison with the Dirichlet kernel.

namespace OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

open Finset
open scoped Classical ComplexConjugate
noncomputable section

private def e (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private def cutoff (N : ℕ) : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊

private def localFactor (M : ℤ) (p : ℕ) : ℝ :=
  if p = 2 then (if (2 : ℤ) ∣ M then 1 else -1)
  else if p = 3 then (if (3 : ℤ) ∣ M - 1 then 2 else -1)
  else if (p : ℤ) ∣ M + 2 then (2 : ℝ) / ((p : ℝ) - 2)
  else if (p : ℤ) ∣ M ∨ (p : ℤ) ∣ M + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
  else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2

private def seriesTerm (M : ℤ) (q : ℕ) : ℝ :=
  if Squarefree q then ∏ p ∈ q.primeFactors, localFactor M p else 0

private def approximation (N : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 (cutoff N),
    ((200 * (q : ℝ)) / (987 * (cutoff N : ℝ))) *
      ((1 / 2 : ℝ) * seriesTerm (N : ℤ) q - (1 / 4 : ℝ) * seriesTerm (-1 : ℤ) q -
        (1 / 4 : ℝ) * seriesTerm (2 * (N : ℤ) + 1) q)

private def reducedResidues (q : ℕ) : Finset ℕ :=
  (range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q)

private def coefficient (N q b : ℕ) : ℝ :=
  (((∑ r ∈ reducedResidues q,
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (q : ℂ))) /
        ((reducedResidues q).card : ℂ)) ^ 2 *
    Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (q : ℂ))).re

private def band (M Q q b : ℕ) : Finset ℕ :=
  (range M).filter (fun a : ℕ => |(a * q : ℤ) - (b * M : ℤ)| ≤ (Q : ℤ))

private def angle (M q b a : ℕ) : ℝ :=
  Real.pi * ((a : ℝ) - b * M / q)

private def offMass (M Q q b : ℕ) : ℝ :=
  (∑ a ∈ (range M).filter (fun a : ℕ => ¬ |(a * q : ℤ) - (b * M : ℤ)| ≤ (Q : ℤ)),
    Complex.normSq (∑ n ∈ range M,
      Complex.exp (2 * Real.pi * Complex.I *
        ((a : ℂ) / (M : ℂ) - (b : ℂ) / (q : ℂ)) * (n : ℂ)))) / (M : ℝ)^2

private def proxyMass (M Q q b : ℕ) : ℝ :=
  1 - ∑ a ∈ band M Q q b, Real.sinc (angle M q b a)^2

private def proxyTail (N : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 (cutoff N), ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
    coefficient N q b * proxyMass (N+1) (cutoff N) q b

/-- Finite bound using squared sinc values on the short frequency bands. -/
def H1 : Prop :=
  ∀ N : ℕ, 30004 ≤ N → N < 200000 → N % 6 = 4 →
    proxyTail N ≤ approximation N + (15 / 1000 : ℝ)

/-- Uniform one-sided comparison between the off-band mass and its sinc proxy. -/
def H2 : Prop :=
  ∀ M Q q b : ℕ, 30005 ≤ M → Q ≤ 150 → 2 ≤ q → b < q →
    0 ≤ proxyMass M Q q b - offMass M Q q b ∧
    proxyMass M Q q b - offMass M Q q b ≤ ((2 * Q + 1 : ℕ) : ℝ) / (M : ℝ)^2
lemma cutoff_bound (N : ℕ) (hN : N < 200000) :
    ⌊(Real.log (N : ℝ)) ^ 2⌋₊ ≤ 150 := by
  by_cases h0 : N = 0
  · simp [h0]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN' : (N : ℝ) < 200000 := by exact_mod_cast hN
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hexp : (200000 : ℝ) < Real.exp (49 / 4) := by
    rw [show (49 : ℝ) / 4 = ((12 : ℕ) : ℝ) * 1 + 1 / 4 by norm_num, Real.exp_add, Real.exp_nat_mul]
    have h1 : (2718 / 1000 : ℝ) ^ 12 < Real.exp 1 ^ 12 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    have h2 : (5 / 4 : ℝ) < Real.exp (1 / 4) := by
      have h := Real.add_one_lt_exp (show (1 / 4 : ℝ) ≠ 0 by norm_num)
      linarith
    calc
      (200000 : ℝ) < (2718 / 1000 : ℝ) ^ 12 * (5 / 4 : ℝ) := by norm_num
      _ < Real.exp 1 ^ 12 * Real.exp (1 / 4) := by gcongr
  have hlog : Real.log (N : ℝ) < 49 / 4 :=
    (Real.log_lt_iff_lt_exp (by linarith)).mpr (hN'.trans hexp)
  have hs : (Real.log (N : ℝ)) ^ 2 < 151 := by
    nlinarith [mul_pos (sub_pos.mpr hlog) (show 0 < 49 / 4 + Real.log (N : ℝ) by linarith)]
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt (sq_nonneg _)).mpr (by exact_mod_cast hs))

private lemma unit_phase (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

private lemma phase_form (x y z : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ) / (z : ℂ)) =
      e (2 * Real.pi * x * y / z) := by
  simp only [e, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  ring

private lemma phase_form_neg (x y z : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ) / (z : ℂ)) =
      e (-2 * Real.pi * x * y / z) := by
  simp only [e, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_neg]
  ring

private lemma coefficient_abs (N q b : ℕ) : |coefficient N q b| ≤ 1 := by
  unfold coefficient
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, norm_div, phase_form_neg, unit_phase, mul_one]
  have hsum :
      ‖∑ r ∈ reducedResidues q,
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (q : ℂ))‖ ≤
        ((reducedResidues q).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [phase_form, unit_phase]
    simp
  rw [Complex.norm_natCast]
  have hr : ‖∑ r ∈ reducedResidues q,
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (q : ℂ))‖ /
        ((reducedResidues q).card : ℝ) ≤ 1 := by
    by_cases hc : (reducedResidues q).card = 0
    · simp [hc]
    · have hp : (0 : ℝ) < ((reducedResidues q).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
      exact (div_le_one hp).mpr hsum
  have hn : (0 : ℝ) ≤ ‖∑ r ∈ reducedResidues q,
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (q : ℂ))‖ /
        ((reducedResidues q).card : ℝ) := by positivity
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hr)]

theorem main : H1 → H2 → OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 N hN hmax h6
  let M := N+1
  let Q := cutoff N
  have hM : 30005 ≤ M := by omega
  have hQ : Q ≤ 150 := cutoff_bound N hmax
  let bound : ℝ := ((2 * Q + 1 : ℕ) : ℝ) / (M : ℝ)^2
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  have hinner (q : ℕ) (hq : q ∈ Icc 2 Q) :
      (∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
        coefficient N q b * offMass M Q q b) ≤
      (∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
        coefficient N q b * proxyMass M Q q b) + (Q : ℝ) * bound := by
    have hq' := mem_Icc.mp hq
    have hterm (b : ℕ) (hb : b ∈ (range q).filter (fun b => Nat.Coprime b q)) :
        coefficient N q b * offMass M Q q b ≤
          coefficient N q b * proxyMass M Q q b + bound := by
      have hd := h2 M Q q b hM hQ hq'.1 (mem_range.mp (mem_filter.mp hb).1)
      have hc := (neg_le_abs (coefficient N q b)).trans (coefficient_abs N q b)
      have hm := mul_le_mul_of_nonneg_right (show -coefficient N q b ≤ 1 by linarith)
        hd.1
      linarith [hd.2, hm]
    have ht := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at ht
    have hcard : ((range q).filter (fun b => Nat.Coprime b q)).card ≤ Q :=
      (Finset.card_filter_le _ _).trans (by simpa using hq'.2)
    exact ht.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (show (((range q).filter (fun b => Nat.Coprime b q)).card : ℝ) ≤ (Q : ℝ) by exact_mod_cast hcard) hbound) _)
  have ht := Finset.sum_le_sum hinner
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at ht
  have hc : (Icc 2 Q).card ≤ Q := by simp
  have hh : ((Icc 2 Q).card : ℝ) * ((Q : ℝ) * bound) ≤ (8 / 1000 : ℝ) := by
    calc
      _ ≤ (150 : ℝ) * (150 * bound) := by
        gcongr
        · exact_mod_cast hc.trans hQ
        · exact_mod_cast hQ
      _ ≤ 8 / 1000 := by
        have hMr : (30005 : ℝ) ≤ M := by exact_mod_cast hM
        have hp : (0 : ℝ) < (M : ℝ)^2 := by positivity
        dsimp [bound]
        have hr : ((2 * Q + 1 : ℕ) : ℝ) ≤ 301 := by exact_mod_cast (show 2*Q+1 ≤ 301 by omega)
        calc
          _ ≤ (150 : ℝ) * (150 * (301 / (M : ℝ)^2)) := by gcongr
          _ ≤ 8 / 1000 := by
            rw [show (150 : ℝ) * (150 * (301 / (M : ℝ)^2)) = (150*150*301) / (M : ℝ)^2 by ring]
            rw [div_le_iff₀ hp]
            have hm2 : (30005 : ℝ)^2 ≤ (M : ℝ)^2 := pow_le_pow_left₀ (by norm_num) hMr _
            norm_num at hm2 ⊢
            linarith only [hm2]
  change (∑ q ∈ Icc 2 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
    coefficient N q b * offMass M Q q b) ≤ approximation N + (23 / 1000 : ℝ)
  have hp := h1 N hN hmax h6
  change (∑ q ∈ Icc 2 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
    coefficient N q b * proxyMass M Q q b) ≤ approximation N + (15 / 1000 : ℝ) at hp
  linarith

end
end OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
