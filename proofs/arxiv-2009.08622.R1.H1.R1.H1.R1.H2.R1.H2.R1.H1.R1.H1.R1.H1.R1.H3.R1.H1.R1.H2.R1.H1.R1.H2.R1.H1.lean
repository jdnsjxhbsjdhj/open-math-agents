import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Structure of `L = K[θ]/((θ - r) q)`: the lifts `κ : L → K` (`θ ↦ r`) and
`ψ : L → M = K[X]/(q)` (`θ ↦ root q`) are jointly injective (CRT, `q` irreducible of
degree 2).  The image of an idempotent in a field is `0` or `1`; if `ψ ε = 0` then
`x ε = κ(x) ε` for all `x`, against the hypothesis.  So `ψ ε = 1`. -/

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1

open Polynomial
open OMA.S_arxiv_2009_08622

lemma idem_field {F : Type*} [Field F] (x : F) (hx : x * x = x) : x = 0 ∨ x = 1 := by
  have h : x * (x - 1) = 0 := by linear_combination hx
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

theorem structure_thm :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro P hP g hcard r hroot q ε hε hε0 hε1 hk
  have hroot' : r ^ 3 + (genericCurve P).a₄ * r + (genericCurve P).a₆ = 0 := by
    have h := hroot
    simp only [g, IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h
    exact h
  have hfac : g = (X - C r) * q := by
    have hB : (genericCurve P).a₆ = -(r ^ 3 + (genericCurve P).a₄ * r) := by
      linear_combination hroot'
    simp only [g, q, hB, map_add, map_neg, map_pow, map_mul]
    ring
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.roots_zero] at hcard
    simp at hcard
  have hqmon : q.Monic := by
    show (X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄) : (RatFunc ℚ)[X]).Monic
    monicity!
  have hqdeg : q.natDegree = 2 := by
    show (X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄) : (RatFunc ℚ)[X]).natDegree = 2
    compute_degree!
  have hqroots : q.roots = 0 := by
    have h := hcard
    rw [hfac, Polynomial.roots_mul (hfac ▸ hg0), Polynomial.roots_X_sub_C,
      Multiset.card_add, Multiset.card_singleton] at h
    exact Multiset.card_eq_zero.mp (by omega)
  have hirr : Irreducible q := by
    rw [hqmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hqdeg])
      (by rw [hqdeg]; norm_num)]
    exact hqroots
  haveI := Fact.mk hirr
  have hψdef : (g.eval₂ (AdjoinRoot.of q) (AdjoinRoot.root q)) = 0 := by
    rw [hfac, eval₂_mul, AdjoinRoot.eval₂_root, mul_zero]
  let ψ : AdjoinRoot g →+* AdjoinRoot q := AdjoinRoot.lift (AdjoinRoot.of q) (AdjoinRoot.root q) hψdef
  have hκdef : g.eval₂ (RingHom.id (RatFunc ℚ)) r = 0 := hroot
  let κ : AdjoinRoot g →+* RatFunc ℚ := AdjoinRoot.lift (RingHom.id (RatFunc ℚ)) r hκdef
  have hψof : ∀ a : RatFunc ℚ, ψ (AdjoinRoot.of g a) = AdjoinRoot.of q a := fun a =>
    AdjoinRoot.lift_of hψdef
  have hκof : ∀ a : RatFunc ℚ, κ (AdjoinRoot.of g a) = a := fun a =>
    AdjoinRoot.lift_of hκdef
  have hmkq : ∀ f : (RatFunc ℚ)[X], f.eval₂ (AdjoinRoot.of q) (AdjoinRoot.root q) =
      AdjoinRoot.mk q f := by
    intro f
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
  -- joint injectivity
  have hinj : ∀ z : AdjoinRoot g, κ z = 0 → ψ z = 0 → z = 0 := by
    intro z
    induction z using AdjoinRoot.induction_on with
    | ih f =>
      intro h1 h2
      have h1' : f.IsRoot r := by
        have := h1
        simp only [κ, AdjoinRoot.lift_mk] at this
        exact this
      have h2' : AdjoinRoot.mk q f = 0 := by
        have := h2
        simp only [ψ, AdjoinRoot.lift_mk] at this
        rw [hmkq] at this
        exact this
      have hf := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr h1'
      set f₁ := f /ₘ (X - C r)
      rw [← hf, map_mul] at h2'
      rcases mul_eq_zero.mp h2' with h | h
      · exfalso
        rw [AdjoinRoot.mk_eq_zero] at h
        have hle := Polynomial.natDegree_le_of_dvd h (X_sub_C_ne_zero r)
        rw [hqdeg, natDegree_X_sub_C] at hle
        omega
      · rw [AdjoinRoot.mk_eq_zero] at h
        rw [AdjoinRoot.mk_eq_zero, ← hf, hfac]
        exact mul_dvd_mul_left _ h
  refine ⟨ψ, hψof, ?_⟩
  rcases idem_field (ψ ε) (by rw [← map_mul, hε]) with h0 | h1
  · exfalso
    apply hk
    intro x
    refine ⟨κ x, ?_⟩
    rw [AdjoinRoot.algebraMap_eq]
    have hz := hinj (x * ε - AdjoinRoot.of g (κ x) * ε)
      (by rw [map_sub, map_mul, map_mul, hκof]; ring)
      (by rw [map_sub, map_mul, map_mul, h0]; ring)
    exact sub_eq_zero.mp hz
  · exact h1

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1.structure_thm
