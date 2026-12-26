import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c67a9a3ec65e4167a764b3caa3026d78371b3bed/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H4.R1.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgHom_bijective_and_exists_presentation_of_length_cotangent_le.lean
-- Adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# From a numerical bound to a simultaneous Hecke eigenvector

The deformation algebra has two characters. The numerical bound is
at a modular point. Injectivity of the map to the local Hecke algebra
then transports the elliptic character, which need not be that point.
A characteristic-zero character of a finite integral Hecke algebra
with integer values at the required primes recovers a complex eigenform.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup IsLocalRing
open scoped Classical

def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    let N := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let a (p : ℕ) := (p:ℤ)+1-(Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point:ℤ)
    let V (M : ℕ) := CuspForm ((Gamma0 M).map (mapGL ℝ)) 2
    let L (p:ℕ) (f:ℍ→ℂ) (z:ℍ) := (p:ℂ)*f (ofComplex (p*(z:ℂ)))+
      (p:ℂ)⁻¹*∑ j ∈ Finset.range p, f (ofComplex (((z:ℂ)+j)/p))
    (∃ M:ℕ, 0<M ∧ M∣N ∧ ∃ (g:V M) (c:ℕ→ℂ) (S:Subring ℂ) (I:Ideal S),
      g≠0 ∧ (∀ p,Nat.Prime p → ¬p∣M → ∀ z,L p g z=c p*g z) ∧
      I.IsMaximal ∧ (5:S)∈I ∧
      ∀ p,Nat.Prime p → ¬p∣5*N → ∃ h:c p∈S,(⟨c p,h⟩-((p:S)+1-(Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point:S)))∈I) →
    ∃ (𝒪 R T A:Type) (_:CommRing 𝒪) (_:IsDomain 𝒪) (_:CharZero 𝒪) (_:IsDiscreteValuationRing 𝒪)
      (_:CommRing R) (_:IsLocalRing R) (_:IsNoetherianRing R) (_:Algebra 𝒪 R)
      (_:CommRing T) (_:IsLocalRing T) (_:Algebra 𝒪 T) (_:Module.Finite 𝒪 T) (_:Module.Free 𝒪 T)
      (_:IsReduced T) (_:CommRing A) (_:Module.Finite ℤ A) (φ:R →ₐ[𝒪] T) (π:T →ₐ[𝒪] 𝒪)
      (ε:R →ₐ[𝒪] 𝒪) (q:A →+* T) (ρ:A →+* Module.End ℂ (V N)) (t:ℕ→A) (u:ℕ→R),
      (5:𝒪) ∈ maximalIdeal 𝒪 ∧ Function.Surjective φ ∧ Function.Injective ρ ∧
      Module.length 𝒪 (RingHom.ker (π.comp φ)).Cotangent ≤
        Module.length 𝒪 (𝒪 ⧸ (RingHom.ker π).annihilator.map π) ∧
      ∀ p,Nat.Prime p → ¬p∣N → φ (u p)=q (t p) ∧ ε (u p)=(a p:𝒪) ∧
        ∀ (f:V N) (z:ℍ), L p f z=(ρ (t p) f) z

def H2 : Prop :=
  ∀ (𝒪 R T : Type) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra 𝒪 R]
    [CommRing T] [IsLocalRing T] [Algebra 𝒪 T] [Module.Finite 𝒪 T] [Module.Free 𝒪 T]
    (φ : R →ₐ[𝒪] T), Function.Surjective φ → ∀ (πR : R →ₐ[𝒪] 𝒪) (πT : T →ₐ[𝒪] 𝒪),
    πT.comp φ = πR → (RingHom.ker πT).annihilator.map πT ≠ ⊥ →
    Module.length 𝒪 (RingHom.ker πR).Cotangent ≤
      Module.length 𝒪 (𝒪 ⧸ (RingHom.ker πT).annihilator.map πT) →
    Function.Injective φ

def H3 : Prop :=
  ∀ (𝒪 A V : Type) [CommRing 𝒪] [IsDomain 𝒪] [CharZero 𝒪]
    [CommRing A] [Module.Finite ℤ A] [AddCommGroup V] [Module ℂ V]
    (ρ : A →+* Module.End ℂ V), Function.Injective ρ → ∀ χ : A →+* 𝒪,
    ∃ v : V, v ≠ 0 ∧ ∀ (t : A) (a : ℤ), χ t = (a : 𝒪) → ρ t v = (a : ℂ) • v

def H4 : Prop :=
  ∀ (𝒪 T : Type) [CommRing 𝒪] [IsDomain 𝒪] [CommRing T] [Algebra 𝒪 T]
    [Module.Finite 𝒪 T] [IsNoetherianRing T] [IsReduced T] (π : T →ₐ[𝒪] 𝒪),
    (RingHom.ker π).annihilator.map π ≠ ⊥

set_option maxHeartbeats 1250000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro arithmetic criterion eig detect W hΔ hc hr N res
  let V := CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
  let a := fun p : ℕ => (p:ℤ)+1-(Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point:ℤ)
  obtain ⟨𝒪,R,T,A,oR,oD,oZ,oV,rR,rL,rN,rA,tR,tL,tA,tF,tB,tD,aR,aF,φ,π,ε,q,ρ,t,u,
    _,onto,faithful,bound,good⟩ := arithmetic W hΔ hc hr res
  haveI : IsNoetherianRing T := IsNoetherianRing.of_finite 𝒪 T
  have inj := criterion 𝒪 R T φ onto (π.comp φ) π rfl (detect 𝒪 T π) bound
  let e := AlgEquiv.ofBijective φ ⟨inj,onto⟩
  let χ : A →+* 𝒪 := ε.toRingHom.comp (e.symm.toAlgHom.toRingHom.comp q)
  obtain ⟨v,hv,he⟩ := eig 𝒪 A V ρ faithful χ
  refine ⟨v,hv,?_⟩
  intro p hp hn z
  obtain ⟨hq,hu,hf⟩ := good p hp hn
  have hx : χ (t p) = (a p : 𝒪) := by
    change ε (e.symm (q (t p))) = _
    rw [← hq, show e.symm (φ (u p)) = u p from e.symm_apply_apply _]
    exact hu
  have eq := hf v z
  rw [he _ _ hx] at eq
  change _ = (a p : ℂ) * v z at eq
  simpa only [a, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one] using eq

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
