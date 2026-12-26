import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

open WeierstrassCurve
open scoped WithZero

/-- The three translated coordinates depend affinely on the first factor.
Weighted averaging therefore commutes with translation. -/
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
  classical
  intro F K _ _ _ _ _ v hinv α hα ht C Y u h
  let G := K ≃ₐ[F] K
  let a : G → K := fun σ => σ α
  let av : (G → K) → K := fun f => ∑ σ : G, a σ * f σ
  let t : K → F := fun x => Algebra.trace F K (α * x)
  have sum : (∑ σ : G, a σ) = 1 := by
    change (∑ σ : K ≃ₐ[F] K, σ α) = 1
    rw [← trace_eq_sum_automorphisms, ht, map_one]
  have av_const (b : K) : av (fun _ => b) = b := by
    unfold av
    rw [← Finset.sum_mul, sum, one_mul]
  have av_trace (x : K) : av (fun σ => σ x) = algebraMap F K (t x) := by
    unfold t
    rw [trace_eq_sum_automorphisms]
    simp only [map_mul, av, a, G]
  have av_add (f g : G → K) : av (fun σ => f σ + g σ) = av f + av g := by
    simp only [av, mul_add, Finset.sum_add_distrib]
  have av_mul (f : G → K) (b : K) : av (fun σ => f σ * b) = av f * b := by
    simp only [av, ← mul_assoc, Finset.sum_mul]
  have av_mul' (b : K) (f : G → K) : av (fun σ => b * f σ) = b * av f := by
    rw [show (fun σ => b * f σ) = (fun σ => f σ * b) from funext fun _ => mul_comm _ _,
      av_mul, mul_comm]
  have bound (f : G → K) (hf : ∀ σ, v (f σ) ≤ 1) : v (av f) ≤ 1 := by
    apply v.map_sum_le
    intro σ _
    rw [v.map_mul, show a σ = σ α from rfl, hinv]
    exact mul_le_one₀ hα zero_le (hf σ)
  let D : VariableChange F := ⟨u, t C.r, t C.s, t C.t⟩
  let Z : G → VariableChange K := fun σ => C.map σ.toAlgHom.toRingHom * Y
  refine ⟨D, rfl, ?_, ?_, ?_⟩
  · have hr := bound (fun σ => (Z σ).r) (fun σ => (h σ).1)
    change v (av (fun σ => σ C.r * Y.u.val^2 + Y.r)) ≤ 1 at hr
    rw [av_add, av_mul, av_trace, av_const] at hr
    exact hr
  · have hs := bound (fun σ => (Z σ).s) (fun σ => (h σ).2.1)
    change v (av (fun σ => Y.u.val * σ C.s + Y.s)) ≤ 1 at hs
    rw [av_add, av_mul', av_trace, av_const] at hs
    exact hs
  · have hz := bound (fun σ => (Z σ).t) (fun σ => (h σ).2.2)
    change v (av (fun σ => σ C.t * Y.u.val^3 + σ C.r * Y.s * Y.u.val^2 + Y.t)) ≤ 1 at hz
    rw [av_add, av_add, av_mul, av_mul, av_mul, av_trace, av_trace, av_const] at hz
    exact hz
