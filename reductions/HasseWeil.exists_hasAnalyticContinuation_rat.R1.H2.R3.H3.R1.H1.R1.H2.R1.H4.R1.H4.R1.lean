import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Module_free_of_isWeaklyRegular_of_isRegular_ofList_eq_maximalIdeal.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Algebra_PatchingLevel_free_and_ker_eq_span.lean
-- Adapted patching criterion from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
The arithmetic input at 5 is a regular local patch B with finite module U.
Its parameters xs generate the maximal ideal. The auxiliary sequence s acts
regularly on U and cuts it down to finite length. The augmentation ideal J
kills the elliptic character ω, while the kernel of the finite family q of
Hecke characters kills U/JU. The two characters need not be identified in advance.

Ideal descent on U puts ker(q) inside ker(ω). A product argument selects one
component valid at every prime simultaneously. Its integral eigenvalues are
then forced to equal the integer point counts. The arithmetic input still
requires the Hecke family at the exact conductor, including the prime 5
whenever it is good.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open IsLocalRing Polynomial RingTheory.Sequence
open scoped Classical

private lemma common_component {B : Type} [CommRing B] {r : ℕ}
    (q : B →+* (Fin r → ℂ)) (ω : B →+* ℂ) (hk : RingHom.ker q ≤ RingHom.ker ω) :
    ∃ i : Fin r, ∀ b : B, q b i = 0 → ω b = 0 := by
  by_contra! h
  choose b hb hω using h
  have hq : (∏ i, b i) ∈ RingHom.ker q := by
    rw [RingHom.mem_ker, map_prod]
    funext i
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hb i)
  have hz : ω (∏ i, b i) = 0 := RingHom.mem_ker.mp (hk hq)
  rw [map_prod] at hz
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hω i)) hz

private lemma agree_at_integer {B : Type} [CommRing B] (χ ω : B →+* ℂ)
    (hk : ∀ b : B, χ b = 0 → ω b = 0) {x : B} {a : ℤ}
    (hint : IsIntegral ℤ (χ x)) (hω : ω x = (a : ℂ)) : χ x = (a : ℂ) := by
  by_contra h
  have hi : IsIntegral ℤ (χ x - (a : ℂ)) := hint.sub (isIntegral_intCast a)
  obtain ⟨P, hP, hz⟩ := hi.isAlgebraic.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr h))
  have he (φ : B →+* ℂ) :
      φ (aeval (x - (a : B)) P) = aeval (φ x - (a : ℂ)) P := by
    simpa only [RingHom.toIntAlgHom_apply, map_sub, map_intCast] using
      (aeval_algHom_apply φ.toIntAlgHom (x - (a : B)) P).symm
  have hvan := hk _ ((he χ).trans hz)
  rw [he, hω, sub_self, ← coeff_zero_eq_aeval_zero'] at hvan
  exact hP (Int.cast_injective (α := ℂ) (hvan.trans Int.cast_zero.symm))

/-- Arithmetic construction of the patch and the two specialisations. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    let N := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let a := fun p : ℕ => (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
    (∃ M S : ℕ, 0 < M ∧ 0 < S ∧ 5 * M * N ∣ S ∧
      ∃ (g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (c : ℕ → ℂ) (R : Subring ℂ) (I : Ideal R),
        g ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ τ : ℍ,
          (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) + (p : ℂ)⁻¹ *
            ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) = c p * g τ) ∧
        I.IsMaximal ∧ (5 : R) ∈ I ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ S → ∃ h : c p ∈ R, (⟨c p, h⟩ - (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R)) ∈ I) →
    ∃ (B U : Type) (_ : CommRing B) (_ : IsNoetherianRing B) (_ : IsLocalRing B)
      (_ : AddCommGroup U) (_ : Module B U) (_ : Module.Finite B U) (_ : Nontrivial U)
      (xs s : List B) (J : Ideal B) (r : ℕ) (t : ℕ → B) (ω : B →+* ℂ) (q : B →+* (Fin r → ℂ)),
      RingTheory.Sequence.IsRegular B xs ∧ Ideal.ofList xs = maximalIdeal B ∧
      s.length = xs.length ∧ (∀ x ∈ s, x ∈ maximalIdeal B) ∧ IsWeaklyRegular U s ∧
      IsFiniteLength B (U ⧸ (Ideal.ofList s • ⊤ : Submodule B U)) ∧
      J ≤ RingHom.ker ω ∧ RingHom.ker q • (⊤ : Submodule B U) ≤ J • ⊤ ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N → ω (t p) = (a p : ℂ)) ∧
      ∀ i, ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → IsIntegral ℤ (q (t p) i) ∧ ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) + (p : ℂ)⁻¹ *
            ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) = q (t p) i * f τ

/-- Descent of ideal containment through a full-depth patched module. -/
def H2 : Prop :=
  ∀ (B U : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [AddCommGroup U]
    [Module B U] [Module.Finite B U] [Nontrivial U] (xs s : List B),
    RingTheory.Sequence.IsRegular B xs → Ideal.ofList xs = maximalIdeal B →
    s.length = xs.length → (∀ x ∈ s, x ∈ maximalIdeal B) → IsWeaklyRegular U s →
    IsFiniteLength B (U ⧸ (Ideal.ofList s • ⊤ : Submodule B U)) →
    ∀ K J : Ideal B, K • (⊤ : Submodule B U) ≤ J • ⊤ → K ≤ J

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro arithmetic descend W hΔ hcop hroot N hres
  obtain ⟨B, U, bR, bN, bL, uA, uM, uF, uN, xs, s, J, r, t, ω, q, hxs, hspan, hlen, hs,
    hreg, hfl, hJ, hker, hω, hforms⟩ := arithmetic W hΔ hcop hroot hres
  have hk : RingHom.ker q ≤ RingHom.ker ω :=
    (descend B U xs s hxs hspan hlen hs hreg hfl (RingHom.ker q) J hker).trans hJ
  obtain ⟨i, hi⟩ := common_component q ω hk
  obtain ⟨f, hf, he⟩ := hforms i
  refine ⟨f, hf, fun p hp hn τ => ?_⟩
  obtain ⟨hint, hT⟩ := he p hp hn
  let χ : B →+* ℂ := (Pi.evalRingHom (fun _ : Fin r => ℂ) i).comp q
  have eq := agree_at_integer χ ω hi (x := t p) hint (hω p hp hn)
  have hfinal := (hT τ).trans (congrArg (fun z : ℂ => z * f τ) eq)
  simpa only [Int.cast_add, Int.cast_one, Int.cast_sub] using hfinal

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
