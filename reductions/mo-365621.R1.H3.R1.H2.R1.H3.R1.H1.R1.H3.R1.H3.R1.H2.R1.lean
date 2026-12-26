import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1

open Complex Filter
open scoped ComplexConjugate Topology

private theorem primitive_ne_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro heq
  have hc : χ.conductor = 1 :=
    DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
  have hp : χ.conductor = d := hχ
  omega

private theorem lseries_conj {d : ℕ} (χ : DirichletCharacter ℂ d) (s : ℂ) :
    LSeries (fun n : ℕ => χ⁻¹ n) s = conj (LSeries (fun n : ℕ => χ n) (conj s)) := by
  simp only [LSeries, Complex.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀]
  rw [← MulChar.star_apply']
  have hpow : (n : ℂ) ^ s = conj ((n : ℂ) ^ conj s) := by
    simpa using Complex.conj_cpow (n : ℂ) s (by simpa only [natCast_arg] using Ne.symm Real.pi_ne_zero)
  rw [hpow]
  rfl

/-- Conjugation extends from the absolutely convergent series to the entire L-function. -/
private theorem lfunction_conj {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction χ⁻¹ (conj s) =
      conj (DirichletCharacter.LFunction χ s) := by
  have hχinv : χ⁻¹ ≠ 1 := by simpa using hχ
  have hdiff : Differentiable ℂ (conj ∘ DirichletCharacter.LFunction χ ∘ conj) := by
    intro z
    exact differentiableAt_conj_conj_iff.mpr (DirichletCharacter.differentiable_LFunction hχ (conj z))
  have hnear : DirichletCharacter.LFunction χ⁻¹ =ᶠ[𝓝 (2 : ℂ)]
      (conj ∘ DirichletCharacter.LFunction χ ∘ conj) := by
    have hn : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn] with z hz
    have hz' : 1 < (conj z).re := by simpa using hz
    change DirichletCharacter.LFunction χ⁻¹ z = conj (DirichletCharacter.LFunction χ (conj z))
    rw [DirichletCharacter.LFunction_eq_LSeries _ hz, DirichletCharacter.LFunction_eq_LSeries _ hz']
    exact lseries_conj χ z
  have hleft : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ⁻¹) Set.univ :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχinv).analyticAt z
  have hright : AnalyticOnNhd ℂ (conj ∘ DirichletCharacter.LFunction χ ∘ conj) Set.univ :=
    fun z _ => hdiff.analyticAt z
  have heq := hleft.eq_of_eventuallyEq hright hnear
  simpa [Function.comp_def] using congrFun heq (conj s)

private theorem inverse_primitive {d : ℕ} {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  change (χ⁻¹).conductor = d
  rw [DirichletCharacter.conductor_inv]
  exact hχ

private theorem upper_strip_suffices
    (hmod : ∀ (d : ℕ) [NeZero d], ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → d % 4 ≠ 2)
    (hupper : ∀ (d : ℕ) [NeZero d], 2 ≤ d → d % 4 ≠ 2 →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 → 0 ≤ s.im → χ.LFunction s ≠ 0)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (χ : DirichletCharacter ℂ d) (hχ : χ.IsPrimitive) (s : ℂ)
    (hleft : (1 : ℝ) / 2 < s.re) (hright : s.re < 1) : χ.LFunction s ≠ 0 := by
  have hdmod := hmod d χ hχ
  by_cases him : 0 ≤ s.im
  · exact hupper d hd hdmod χ hχ s hleft hright him
  intro hzero
  have hc := hupper d hd hdmod χ⁻¹ (inverse_primitive hχ) (conj s)
    (by simpa using hleft) (by simpa using hright)
    (by simpa using le_of_lt (lt_of_not_ge him))
  apply hc
  rw [lfunction_conj χ (primitive_ne_one hd hχ), hzero, map_zero]

/-- Nonvanishing for even characters in the upper right of the critical strip. -/
def H1 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → d % 4 ≠ 2 →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ.Even →
      ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 → 0 ≤ s.im → χ.LFunction s ≠ 0

/-- Nonvanishing for odd characters in the upper right of the critical strip. -/
def H2 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → d % 4 ≠ 2 →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ.Odd →
      ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 → 0 ≤ s.im → χ.LFunction s ≠ 0

/-- Nonvanishing on and to the right of the boundary of the critical strip. -/
def H3 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      ∀ s : ℂ, 1 ≤ s.re → χ.LFunction s ≠ 0

/-- A primitive conductor cannot be congruent to two modulo four. -/
def H4 : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → d % 4 ≠ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro heven hodd hright hmod d _ hd χ hχ s hs
  by_cases h1 : 1 ≤ s.re
  · exact hright d hd χ hχ s h1
  refine upper_strip_suffices hmod ?_ hd χ hχ s hs (lt_of_not_ge h1)
  intro q _ hq hqmod ψ hψ z hlo hhi him
  rcases ψ.even_or_odd with he | ho
  · exact heven q hq hqmod ψ hψ he z hlo hhi him
  · exact hodd q hq hqmod ψ hψ ho z hlo hhi him

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
