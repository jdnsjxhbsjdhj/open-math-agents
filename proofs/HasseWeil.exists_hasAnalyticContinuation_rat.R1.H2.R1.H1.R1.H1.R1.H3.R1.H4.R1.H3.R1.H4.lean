import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Tangent directions at a node

The equation and its two first partials express the singular abscissa
times the fourth invariant in terms of the standard b-invariants.
After substitution the splitting polynomial is a nonzero constant
times the polynomial for the tangent slopes. No division by two or
three is needed.
-/

namespace NodalTangent

open scoped Classical
noncomputable section

open WeierstrassCurve Polynomial

private lemma sg_node {F : Type} [Field F] (E : WeierstrassCurve F) (x y : F)
    (he : E.toAffine.Equation x y)
    (hx : E.a₁*y = 3*x^2+2*E.a₂*x+E.a₄) (hy : 2*y+E.a₁*x+E.a₃ = 0) :
    18*E.b₆-E.b₂*E.b₄ = E.c₄*x := by
  have e : y^2+E.a₁*x*y+E.a₃*y = x^3+E.a₂*x^2+E.a₄*x+E.a₆ :=
    (Affine.equation_iff ..).mp he
  have h₄ : E.b₄ = -6*x^2-E.b₂*x := by
    unfold b₄ b₂
    linear_combination -2*hx + E.a₁*hy
  have h₆ : E.b₆ = 8*x^3+E.b₂*x^2 := by
    unfold b₆ b₂
    linear_combination -4*e + 4*x*hx + (E.a₃+2*y-E.a₁*x)*hy
  rw [c₄,h₄,h₆]
  ring

theorem sg_tangent : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro F _ E x y hc he hx hy
  have hs : 54*E.b₆-3*E.b₂*E.b₄+E.a₂*E.c₄ = (3*x+E.a₂)*E.c₄ := by
    linear_combination 3 * sg_node E x y he hx hy
  rw [hs]
  constructor
  · intro h
    obtain ⟨m,hm⟩ := h.exists_eval_eq_zero (by
      have hd : (C E.c₄ * X^2 + C (E.a₁*E.c₄) * X - C ((3*x+E.a₂)*E.c₄)).degree = 2 := by
        compute_degree <;> simp [hc]
      rw [hd]; decide)
    simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C] at hm
    refine ⟨m,mul_left_cancel₀ hc ?_⟩
    linear_combination hm
  · rintro ⟨m,hm⟩
    have h : C E.c₄ * X^2 + C (E.a₁*E.c₄) * X - C ((3*x+E.a₂)*E.c₄) =
        C E.c₄ * ((X-C m)*(X+C (E.a₁+m))) := by
      rw [← hm]
      simp only [map_mul,map_add,map_pow]
      ring
    rw [h]
    exact ((Splits.X_sub_C m).mul (Splits.X_add_C _)).C_mul _

end

end NodalTangent

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := NodalTangent.sg_tangent
