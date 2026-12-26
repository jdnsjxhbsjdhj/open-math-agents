import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# From differences to Taylor coefficients

Apply induction to the difference of an entire function and its
translate. The one-sided limit of the difference quotient gives the
next derivative with the required sign. Taylor expansion then bounds
the value at the origin from below by the value at two.
-/

namespace Ray

open Filter NumberField
open scoped Classical Topology nonZeroDivisors
noncomputable section

open scoped ComplexOrder


private lemma land_alternating (n : ℕ) (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hd : ∀ l : List ℝ, (∀ t ∈ l, 0 < t) → ∀ x : ℝ, 1 < x →
      0 ≤ (l.foldr (fun h (g : ℝ → ℂ) => fun y => g y - g (y+h)) (fun y => B y)) x)
    (x : ℝ) (hx : 1 < x) :
    0 ≤ (-1 : ℂ)^n * iteratedDeriv n B (x : ℂ) := by
  induction n generalizing B with
  | zero =>
    simpa only [pow_zero, one_mul, iteratedDeriv_zero, List.foldr_nil] using
      hd [] (by simp) x hx
  | succ n ih =>
    have hg : Differentiable ℂ (iteratedDeriv n B) :=
      ContDiff.differentiable_iteratedDeriv' n hB.contDiff
    have ht := (hg (x : ℂ)).hasDerivAt.comp_ofReal.tendsto_slope_zero_right
    rw [iteratedDeriv_succ]
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (ht.const_mul ((-1 : ℂ)^(n+1))) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    have hc : Differentiable ℂ (fun z : ℂ => B (z + (h : ℂ))) :=
      hB.fun_comp (show Differentiable ℂ (fun z : ℂ => z + (h : ℂ)) by fun_prop)
    have hs := ih (B - (fun z : ℂ => B (z + (h : ℂ)))) (hB.sub hc) (by
      intro l hl y hy
      have hlh : ∀ t ∈ l ++ [h], 0 < t := by
        intro t ht'
        rcases List.mem_append.mp ht' with ht' | ht'
        · exact hl t ht'
        · obtain rfl := List.mem_singleton.mp ht'
          exact hh
      simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil, Pi.sub_apply,
        Complex.ofReal_add] using hd (l ++ [h]) hlh y hy)
    have h₁ : ContDiffAt ℂ n B (x : ℂ) := hB.contDiff.contDiffAt
    have h₂ : ContDiffAt ℂ n (fun z : ℂ => B (z + (h : ℂ))) (x : ℂ) := hc.contDiff.contDiffAt
    rw [iteratedDeriv_sub h₁ h₂, iteratedDeriv_comp_add_const] at hs
    change 0 ≤ (-1 : ℂ)^(n+1) * (h⁻¹ •
      (iteratedDeriv n B ((x + h : ℝ) : ℂ) - iteratedDeriv n B (x : ℂ)))
    rw [Complex.real_smul, Complex.ofReal_add, pow_succ]
    have hp : 0 ≤ ((h⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hh.le)
    convert! mul_nonneg hp hs using 1
    ring

private lemma land_taylor (B : ℂ → ℂ) (hB : Differentiable ℂ B) (hpos : 1 ≤ B 2)
    (hd : ∀ l : List ℝ, (∀ t ∈ l, 0 < t) → ∀ x : ℝ, 1 < x →
      0 ≤ (l.foldr (fun h (g : ℝ → ℂ) => fun y => g y - g (y+h)) (fun y => B y)) x) :
    B 0 ≠ 0 := by
  have halt (n : ℕ) (_hn : n ≠ 0) : 0 ≤ (-1 : ℂ)^n * iteratedDeriv n B 2 := by
    simpa only [Complex.ofReal_ofNat] using land_alternating n B hB hd 2 (by norm_num)
  have hle : B 2 ≤ B 0 :=
    hB.apply_le_of_iteratedDeriv_alternating halt (by norm_num [Complex.le_def])
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hpos.trans hle))

theorem land_positive : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := land_taylor

end

end Ray

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := Ray.land_positive
