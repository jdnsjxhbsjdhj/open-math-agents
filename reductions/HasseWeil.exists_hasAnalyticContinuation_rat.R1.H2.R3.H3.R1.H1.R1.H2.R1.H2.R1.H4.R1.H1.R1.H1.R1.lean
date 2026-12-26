import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Finite diamond modules

The auxiliary modules may vary independently with the precision.
A lower bound on their size and an upper bound on the dimension of the
closed fibre force freeness. It suffices to lift algebra generators to
scalars, with an analogous condition for generators of the augmentation
ideal. We then pass from the natural group rings to the chosen quotients.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open IsLocalRing
open scoped Classical

def H1 : Prop :=
  ∀ W:WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
  (∀ x:ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
  let N := ∏ p ∈ W.Δ.natAbs.primeFactors, p
  let a := fun p:ℕ => (p:ℤ)+1-(Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point:ℤ)
  let T := fun (p:ℕ) (f:ℍ → ℂ) (z:ℂ) => ∀ τ:ℍ,
    (p:ℂ)*f (ofComplex (p*(τ:ℂ))) + (p:ℂ)⁻¹*
    ∑ j ∈ Finset.range p, f (ofComplex (((τ:ℂ)+j)/p)) = z*f τ
  (∃ M S:ℕ, 0 < M ∧ 0 < S ∧ 3*M*N ∣ S ∧
    ∃ (g:CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (c:ℕ → ℂ) (R:Subring ℂ) (I:Ideal R),
    g ≠ 0 ∧ (∀ p, Nat.Prime p → ¬ p ∣ M → T p g (c p)) ∧ I.IsMaximal ∧ (3:R) ∈ I ∧
    ∀ p, Nat.Prime p → ¬ p ∣ S → ∃ h:c p ∈ R, (⟨c p,h⟩ - (a p:R)) ∈ I) →
  ∃ (A B:Type) (_ : CommRing A) (_ : CommRing B)
    (_ : IsNoetherianRing A) (_ : IsNoetherianRing B) (_ : IsLocalRing A) (_ : IsLocalRing B)
    (_ : Finite (ResidueField A)) (_ : Finite (ResidueField B))
    (_ : IsAdicComplete (maximalIdeal A) A) (_ : IsAdicComplete (maximalIdeal B) B)
    (y:List A) (x:List B) (d r:ℕ) (t:ℕ → B) (ω:B →+* ℂ) (q:B →+* (Fin r → ℂ)),
    RingTheory.Sequence.IsRegular A y ∧ Ideal.ofList y = maximalIdeal A ∧
    RingTheory.Sequence.IsRegular B x ∧ Ideal.ofList x = maximalIdeal B ∧ y.length = x.length ∧ 0 < d ∧
    (∀ n:ℕ, ∃ (S L:Type) (_ : CommRing S) (_ : IsLocalRing S) (_ : Finite S)
      (_ : AddCommGroup L) (_ : Module S L) (_ : Finite L) (X Y:Set S)
      (φ:S →+* A ⧸ maximalIdeal A ^ n) (ρ:B →+* Module.End S L),
      Function.Surjective φ ∧ Nat.card S ^ d ≤ Nat.card L ∧
      Nat.card (L ⧸ (maximalIdeal S • ⊤:Submodule S L)) ≤ Nat.card (ResidueField S) ^ d ∧
      Subring.closure X = ⊤ ∧ (∀ a ∈ X, ∃ b, ρ b = a • 1) ∧
      (∀ a ∈ Y, ∃ b ∈ RingHom.ker ω, ρ b = a • 1) ∧
      ∀ b ∈ RingHom.ker q, ∀ m, ρ b m ∈ Ideal.span Y • (⊤:Submodule S L)) ∧
    (∀ p, Nat.Prime p → ¬ p ∣ N → ω (t p) = (a p:ℂ)) ∧
    ∀ i, ∃ f:CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 ∧
      ∀ p, Nat.Prime p → ¬ p ∣ N → IsIntegral ℤ (q (t p) i) ∧ T p f (q (t p) i)

def H2 : Prop :=
  ∀ (S M : Type) [CommRing S] [IsLocalRing S] [Finite S]
    [AddCommGroup M] [Module S M] [Finite M] (d : ℕ),
    Nat.card S ^ d ≤ Nat.card M →
    Nat.card (M ⧸ (maximalIdeal S • ⊤ : Submodule S M)) ≤ Nat.card (ResidueField S) ^ d →
    Nonempty (Module.Basis (Fin d) S M)

def H3 : Prop :=
  ∀ (B S M : Type) [CommRing B] [CommRing S] [AddCommGroup M] [Module S M]
    (J : Ideal B) (X Y : Set S) (ρ : B →+* Module.End S M),
    Subring.closure X = ⊤ →
    (∀ a ∈ X, ∃ b, ρ b = a • 1) →
    (∀ a ∈ Y, ∃ b ∈ J, ρ b = a • 1) →
    ∀ a : S, ∃ b, ρ b = a • 1 ∧ (a ∈ Ideal.span Y → b ∈ J)

def H4 : Prop :=
  ∀ (B D S M : Type) [CommRing B] [CommRing D] [CommRing S]
    [AddCommGroup M] [Module S M] (d : ℕ) (K J : Ideal B) (I : Ideal S)
    (φ : S →+* D) (ρ : B →+* Module.End S M),
    Function.Surjective φ →
    Nonempty (Module.Basis (Fin d) S M) →
    (∀ a : S, ∃ b, ρ b = a • 1 ∧ (a ∈ I → b ∈ J)) →
    (∀ b ∈ K, ∀ m, ρ b m ∈ (I • ⊤ : Submodule S M)) →
    ∃ σ : B →+* Matrix (Fin d) (Fin d) D,
      (∀ a : D, ∃ b, σ b = Matrix.scalar (Fin d) a) ∧
      ∀ b ∈ K, ∀ i j, ∃ z ∈ J, σ z = Matrix.scalar (Fin d) (σ b i j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro arithmetic free lifts matrix W hΔ hcop hroot N a T hres
  obtain ⟨A, B, aR, bR, aN, bN, aL, bL, aF, bF, aC, bC, y, x, d, r, t, ω, q,
    hy, hya, hx, hxb, hlen, hd, levels, hw, forms⟩ := arithmetic W hΔ hcop hroot (by
      simpa only [Int.cast_sub, Int.cast_add, Int.cast_one, N, T] using hres)
  refine ⟨A, B, aR, bR, aN, bN, aL, bL, aF, bF, aC, bC, y, x, d, r, t, ω, q,
    hy, hya, hx, hxb, hlen, hd, ?_, hw, forms⟩
  intro n
  obtain ⟨S, L, sR, sLoc, sF, lA, lM, lF, X, Y, φ, ρ, hφ, hlo, hup, hg, hs, hj, hk⟩ := levels n
  exact matrix B (A ⧸ maximalIdeal A ^ n) S L d (RingHom.ker q) (RingHom.ker ω)
    (Ideal.span Y) φ ρ hφ (free S L d hlo hup)
    (lifts B S L (RingHom.ker ω) X Y ρ hg hs hj) hk

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
