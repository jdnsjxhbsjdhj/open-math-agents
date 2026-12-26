import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# Finite Taylor–Wiles actions at 5

Use a fixed regular local presentation B and a diamond ring A. The data at
each precision are separate matrix actions. Neither transition maps between
the actions nor a choice of compatible scalar lifts is required. Entries of
the kernel of the Hecke specialisation must lift as scalars killed by the
elliptic specialisation. This is the augmentation condition on the finite
modules. The exact level and good-prime specifications remain arithmetic.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open IsLocalRing RingTheory.Sequence
open scoped Classical

/-- The finite level arithmetic input, with two fixed specialisations. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    let N := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let a := fun p : ℕ => (p : ℤ)+1-(Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
    let T := fun (p : ℕ) (f : ℍ → ℂ) (z : ℂ) => ∀ τ : ℍ,
      (p : ℂ)*f (ofComplex (p*(τ : ℂ))) + (p : ℂ)⁻¹*
        ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ)+j)/p)) = z*f τ
    (∃ M S : ℕ, 0 < M ∧ 0 < S ∧ 5*M*N ∣ S ∧
      ∃ (g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (c : ℕ → ℂ) (R : Subring ℂ) (I : Ideal R),
        g ≠ 0 ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ M → T p g (c p)) ∧
        I.IsMaximal ∧ (5 : R) ∈ I ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ S →
        ∃ h : c p ∈ R, (⟨c p,h⟩ - (((p : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R)) ∈ I) →
    ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B)
      (_ : IsNoetherianRing A) (_ : IsNoetherianRing B) (_ : IsLocalRing A) (_ : IsLocalRing B)
      (_ : Finite (ResidueField A)) (_ : Finite (ResidueField B))
      (_ : IsAdicComplete (maximalIdeal A) A) (_ : IsAdicComplete (maximalIdeal B) B)
      (y : List A) (x : List B) (d r : ℕ) (t : ℕ → B) (ω : B →+* ℂ) (q : B →+* (Fin r → ℂ)),
      RingTheory.Sequence.IsRegular A y ∧ Ideal.ofList y = maximalIdeal A ∧
      RingTheory.Sequence.IsRegular B x ∧ Ideal.ofList x = maximalIdeal B ∧
      y.length = x.length ∧ 0 < d ∧
      (∀ n : ℕ, let D := A ⧸ maximalIdeal A ^ n
        ∃ ρ : B →+* Matrix (Fin d) (Fin d) D,
          (∀ a : D, ∃ b, ρ b = Matrix.scalar (Fin d) a) ∧
          ∀ b ∈ RingHom.ker q, ∀ i j, ∃ z ∈ RingHom.ker ω, ρ z = Matrix.scalar (Fin d) (ρ b i j)) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N → ω (t p) = (a p : ℂ)) ∧
      ∀ i, ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → IsIntegral ℤ (q (t p) i) ∧ T p f (q (t p) i)

/-- Compactness of matrix actions with scalar and ideal witnesses. -/
def H2 : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B] [Finite (ResidueField A)] [Finite (ResidueField B)]
    [IsAdicComplete (maximalIdeal A) A] [IsAdicComplete (maximalIdeal B) B]
    (d : ℕ) (K J : Ideal B),
    (∀ n : ℕ, let D := A ⧸ maximalIdeal A ^ n
      ∃ ρ : B →+* Matrix (Fin d) (Fin d) D,
        (∀ a : D, ∃ b, ρ b = Matrix.scalar (Fin d) a) ∧
        ∀ b ∈ K, ∀ i j, ∃ z ∈ J, ρ z = Matrix.scalar (Fin d) (ρ b i j)) →
    ∃ ρ : B →+* Matrix (Fin d) (Fin d) A,
      (∀ a : A, ∃ b, ρ b = Matrix.scalar (Fin d) a) ∧
      ∀ b ∈ K, ∀ i j, ∃ z ∈ J, ρ z = Matrix.scalar (Fin d) (ρ b i j)

/-- Scalar lifts transfer a regular sequence to the finite module. -/
def H3 : Prop :=
  ∀ (A B : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Finite (ResidueField A)]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (d : ℕ), 0 < d →
    ∀ ys : List A, RingTheory.Sequence.IsRegular A ys → Ideal.ofList ys = maximalIdeal A →
    ∀ (K J : Ideal B) (ρ : B →+* Matrix (Fin d) (Fin d) A),
    (∀ a : A, ∃ b : B, ρ b = Matrix.scalar (Fin d) a) →
    (∀ b ∈ K, ∀ i j, ∃ z ∈ J, ρ z = Matrix.scalar (Fin d) (ρ b i j)) →
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module B U) (_ : Module.Finite B U)
      (_ : Nontrivial U) (s : List B), s.length = ys.length ∧
      (∀ x ∈ s, x ∈ maximalIdeal B) ∧ IsWeaklyRegular U s ∧
      IsFiniteLength B (U ⧸ (Ideal.ofList s • ⊤ : Submodule B U)) ∧
      K • (⊤ : Submodule B U) ≤ J • ⊤

theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro arithmetic patch construct W hΔ hcop hroot N a hres
  obtain ⟨A, B, aR, bR, aN, bN, aL, bL, aF, bF, aC, bC, y, x, d, r, t, ω, q,
    hy, hya, hx, hxb, hlen, hd, finite, hw, forms⟩ := arithmetic W hΔ hcop hroot hres
  obtain ⟨ρ, hs, hk⟩ := patch A B d (RingHom.ker q) (RingHom.ker ω) finite
  obtain ⟨U, uA, uM, uF, uN, s, sl, sm, sr, sf, sj⟩ :=
    construct A B d hd y hy hya (RingHom.ker q) (RingHom.ker ω) ρ hs hk
  exact ⟨B, U, bR, bN, bL, uA, uM, uF, uN, x, s, RingHom.ker ω, r, t, ω, q,
    hx, hxb, sl.trans hlen, sm, sr, sf, le_rfl, sj, hw, forms⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
