import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The functional equation reflects a left-half zero to the inverse character.
Conjugation reflects a lower-half zero to the inverse character.
Nonvanishing on the line of real part one and to its right then leaves
the real segment and the upper quadrant of the right half of the critical strip.
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open Complex Filter
open scoped ComplexConjugate Topology

private theorem primitive_ne_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro heq
  have hc := DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
  have hp : χ.conductor = d := hχ
  omega

private theorem primitive_inv {d : ℕ} {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  show χ⁻¹.conductor = d
  rw [DirichletCharacter.conductor_inv]
  exact hχ

private theorem even_inv {d : ℕ} {χ : DirichletCharacter ℂ d}
    (hχ : χ.Even) : χ⁻¹.Even := by
  change χ⁻¹ (-1) = 1
  rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from hχ, inv_one]

private def conjSL : ℂ →SL[starRingEnd ℂ] ℂ where
  toFun := star
  map_add' := map_add (starRingEnd ℂ)
  map_smul' := map_mul (starRingEnd ℂ)
  cont := Complex.continuous_conj

private theorem lFunction_inv_conj {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) (s : ℂ) :
    χ⁻¹.LFunction (conj s) = conj (χ.LFunction s) := by
  have hinv : χ⁻¹ ≠ 1 := by simpa using hχ
  have ha : AnalyticOnNhd ℂ (fun z => conj (χ⁻¹.LFunction (conj z))) Set.univ := by
    apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
    intro z
    exact (DirichletCharacter.differentiable_LFunction hinv (conj z)).comp_semilinear₂
      conjSL conjSL
  have hb : AnalyticOnNhd ℂ χ.LFunction Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hOpen : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  have hEq : (fun z => conj (χ⁻¹.LFunction (conj z))) =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
    filter_upwards [hOpen] with z hz
    change 1 < z.re at hz
    have hzc : 1 < (conj z).re := by simpa using hz
    suffices hh : χ⁻¹.LFunction (conj z) = conj (χ.LFunction z) by simp [hh]
    rw [DirichletCharacter.LFunction_eq_LSeries _ hzc,
      DirichletCharacter.LFunction_eq_LSeries _ hz, LSeries, LSeries, Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · have harg : (n : ℂ).arg ≠ Real.pi := by
        rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]
        exact Real.pi_ne_zero.symm
      simp only [LSeries.term_def, hn, if_false, map_div₀]
      rw [Complex.cpow_conj _ _ harg, map_natCast (conj : ℂ →+* ℂ) n]
      congr 1
      exact (MulChar.star_apply' χ (n : ZMod d)).symm
  have hz := congrFun (ha.eq_of_eventuallyEq hb hEq) s
  simpa using congrArg conj hz

private theorem completed_ne_zero_of_one_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 ≤ s.re) :
    χ.completedLFunction s ≠ 0 := by
  intro hz
  have h := χ.LFunction_ne_zero_of_one_le_re (Or.inl (primitive_ne_one hd hχ)) hs
  apply h
  rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inr (by omega)), hz, zero_div]

/-- The real segment in the right half of the critical strip. -/
def H1 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → d % 4 ≠ 2 →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ.Even →
      ∀ x : ℝ, 1 / 2 < x → x < 1 → χ.LFunction (x : ℂ) ≠ 0

/-- The upper quadrant of the right half of the critical strip. -/
def H2 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → d % 4 ≠ 2 →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ.Even →
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → χ.LFunction s ≠ 0

theorem main : H1 → H2 →
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 d _ hd hdm χ hχ he ρ hz
  have right_nonvanishing (ψ : DirichletCharacter ℂ d) (hψ : ψ.IsPrimitive)
      (heψ : ψ.Even) (s : ℂ) (hs : 1 / 2 < s.re) : ψ.completedLFunction s ≠ 0 := by
    by_cases hOne : 1 ≤ s.re
    · exact completed_ne_zero_of_one_le hd hψ hOne
    have hlt : s.re < 1 := lt_of_not_ge hOne
    intro hz
    have hLz : ψ.LFunction s = 0 := by
      rw [ψ.LFunction_eq_completed_div_gammaFactor s (Or.inr (by omega)), hz, zero_div]
    rcases lt_trichotomy s.im 0 with hneg | hzero | hpos
    · apply h2 d hd hdm ψ⁻¹ (primitive_inv hψ) (even_inv heψ) (conj s)
        (by simpa using hs) (by simpa using hlt) (by simpa using neg_pos.mpr hneg)
      rw [lFunction_inv_conj (primitive_ne_one hd hψ), hLz, map_zero]
    · have heq : (s.re : ℂ) = s := Complex.ext (by simp) (by simp [hzero])
      exact h1 d hd hdm ψ hψ heψ s.re hs hlt (by simpa only [heq] using hLz)
    · exact h2 d hd hdm ψ hψ heψ s hs hlt hpos hLz
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hRight : 1 / 2 < (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hInv := primitive_inv hχ
    have hReflected : χ⁻¹.completedLFunction (1 - ρ) = 0 := by
      rw [hInv.completedLFunction_one_sub, inv_inv, hz, mul_zero]
    exact right_nonvanishing χ⁻¹ hInv (even_inv he) (1 - ρ) hRight hReflected
  · exact heq
  · exact (right_nonvanishing χ hχ he ρ hgt hz).elim

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
