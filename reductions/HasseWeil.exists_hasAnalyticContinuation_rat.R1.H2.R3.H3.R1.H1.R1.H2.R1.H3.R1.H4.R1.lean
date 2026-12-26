import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_threeFiveAuxiliaryCurveExists.lean
-- Adapted from Fermat's Last Theorem in Lean 4, copyright 2026 Anthropic, PBC.
-- Apache-2.0. Uses an integral family and a resultant for the local conditions.

/-!
# Switching the residual prime by specialisation

The nonzero resultant of the invariants preserves semistability on one
arithmetic progression through the original model. The short family has
a smooth leading form and no polynomial 3-division root. Specialising
on the progression rules out a rational root, which we transport back
using the integral model's b₂. The last input compares Frobenius traces
on isomorphic 5-torsion.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1

open Polynomial WeierstrassCurve
open scoped Classical

private lemma short_eval (E : WeierstrassCurve ℚ) (x : ℚ) :
    (⟨0, 0, 0, -27 * E.c₄, -54 * E.c₆⟩ : WeierstrassCurve ℚ).Ψ₃.eval
      (36 * x + 3 * E.b₂) = 36 ^ 4 * E.Ψ₃.eval x := by
  have hs (A B y : ℚ) :
      (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).Ψ₃.eval y =
        3 * y ^ 4 + 6 * A * y ^ 2 + 12 * B * y - A ^ 2 := by
    simp [WeierstrassCurve.Ψ₃, b₂, b₄, b₆, b₈]
    ring
  rw [hs]
  simp only [WeierstrassCurve.Ψ₃, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_ofNat, c₄, c₆]
  linear_combination -419904 * E.b_relation

/-- An integral Rubin–Silverberg family with a smooth leading short model and
an equivariant identification on geometric 5-torsion. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    ∃ (F : WeierstrassCurve ℤ[X]) (a b : ℚ[X]),
      F.map (evalRingHom 0) = W ∧ F.Δ.natDegree ≠ 0 ∧
      F.c₄.resultant F.Δ ≠ 0 ∧
      a.natDegree ≤ 20 ∧ b.natDegree ≤ 30 ∧
      4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 ∧
      (∀ g : ℚ[X], (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃.eval g ≠ 0) ∧
      ∀ t : ℤ,
        let V := F.map (evalRingHom t)
        a.eval (t : ℚ) = -27 * (V.baseChange ℚ).c₄ ∧
        b.eval (t : ℚ) = -54 * (V.baseChange ℚ).c₆ ∧
        (V.Δ ≠ 0 →
          let K := AlgebraicClosure ℚ
          let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
          ∃ e : T W ≃+ T V, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T W),
            Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
            Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val)

/-- A progression on which the discriminant stays nonzero and the two invariants
remain coprime. The assertion works for arbitrary integral polynomials. -/
def H2 : Prop :=
  ∀ f g : ℤ[X], g.natDegree ≠ 0 → f.resultant g ≠ 0 →
    g.eval 0 ≠ 0 → IsCoprime (f.eval 0) (g.eval 0) →
    ∃ M : ℕ, M ≠ 0 ∧ ∀ t : ℤ, (M : ℤ) ∣ t →
      g.eval t ≠ 0 ∧ IsCoprime (f.eval t) (g.eval t)

/-- Weighted Hilbert irreducibility for the quartic of a short model. -/
def H3 : Prop :=
  ∀ a b : ℚ[X], a.natDegree ≤ 20 → b.natDegree ≤ 30 →
    4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 →
    (∀ g : ℚ[X], (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃.eval g ≠ 0) →
    ∀ M : ℕ, M ≠ 0 → ∀ m₀ : ℕ, ∃ m : ℕ, m₀ ≤ m ∧ ∀ x : ℚ,
      ¬ (⟨0, 0, 0, a.eval ((M : ℚ) * m), b.eval ((M : ℚ) * m)⟩ :
        WeierstrassCurve ℚ).Ψ₃.IsRoot x

/-- Compare the point counts at primes of common good reduction away from five. -/
def H4 : Prop :=
  ∀ W V : WeierstrassCurve ℤ, W.Δ ≠ 0 → V.Δ ≠ 0 →
    (let K := AlgebraicClosure ℚ
     let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
     ∃ e : T W ≃+ T V, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T W),
       Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
       Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val) →
    ∀ p : ℕ, p.Prime → p ≠ 5 → ¬ ((p : ℤ) ∣ W.Δ) → ¬ ((p : ℤ) ∣ V.Δ) →
      (Nat.card (V.map (Int.castRingHom (ZMod p))).toAffine.Point : ZMod 5) =
      (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ZMod 5)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro family localGood avoid compare W hΔ hcop hroot
  obtain ⟨F, a, b, hzero, hd, hr, ha, hb, hinf, hgen, fibres⟩ := family W hΔ hcop hroot
  have hc : F.c₄.eval 0 = W.c₄ := by rw [← hzero, map_c₄] <;> rfl
  have hg : F.Δ.eval 0 = W.Δ := by rw [← hzero, map_Δ] <;> rfl
  obtain ⟨M, hM, good⟩ := localGood F.c₄ F.Δ hd hr (by rwa [hg]) (by rwa [hc, hg])
  obtain ⟨m, _, hn⟩ := avoid a b ha hb hinf hgen M hM 0
  let t : ℤ := M * (m : ℤ)
  let V := F.map (evalRingHom t)
  have ht : (t : ℚ) = (M : ℚ) * m := by simp [t]
  have hgV : V.Δ ≠ 0 ∧ IsCoprime V.c₄ V.Δ := by
    unfold V
    rw [map_Δ, map_c₄]
    exact good t (dvd_mul_right _ _)
  obtain ⟨hA, hB, he⟩ := fibres t
  refine ⟨V, hgV.1, hgV.2, ?_, ?_⟩
  · intro x hx
    apply hn (36 * x + 3 * (V.baseChange ℚ).b₂)
    rw [← ht, hA, hB]
    exact (short_eval (V.baseChange ℚ) x).trans (by rw [hx, mul_zero])
  · intro p hp hp5 hW hV
    have eq := compare W V hΔ hgV.1 (he hgV.1) p hp hp5 hW hV
    push_cast
    rw [eq]

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
