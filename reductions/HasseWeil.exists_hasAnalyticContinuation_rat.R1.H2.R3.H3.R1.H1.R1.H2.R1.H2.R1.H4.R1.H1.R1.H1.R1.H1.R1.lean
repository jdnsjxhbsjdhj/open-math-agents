import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# The auxiliary diamond rings

Use power series rings in the same number of variables and a product of
cyclic groups of prime power order. The augmentation differences generate
the finite group algebra over its prime subring. The auxiliary Galois
and Hecke actions still have to be constructed at each precision.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open IsLocalRing
open scoped Classical Padic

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
  ∃ g : ℕ, let p : ℕ := 3
  letI : Fact p.Prime := ⟨Nat.prime_three⟩
  let B := MvPowerSeries (Fin g) ℤ_[p]
  ∃ (d r : ℕ) (t : ℕ → B) (ω : B →+* ℂ) (q : B →+* (Fin r → ℂ)), 0 < d ∧
    (∀ n : ℕ, 0 < n →
    let G := Fin g → Multiplicative (ZMod (p ^ n))
    let S := MonoidAlgebra (ZMod (p ^ n)) G
    let Y := Set.range (fun a : G => MonoidAlgebra.of (ZMod (p ^ n)) G a - 1)
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module S L) (_ : Finite L)
      (ρ : B →+* Module.End S L),
      Nat.card S ^ d ≤ Nat.card L ∧
      Nat.card (L ⧸ (Ideal.span (insert (p : S) Y) • ⊤ : Submodule S L)) ≤ p ^ d ∧
      (∀ a ∈ Y, ∃ b ∈ RingHom.ker ω, ρ b = a • 1) ∧
      ∀ b ∈ RingHom.ker q, ∀ m, ρ b m ∈ Ideal.span Y • (⊤ : Submodule S L)) ∧
    (∀ p, Nat.Prime p → ¬ p ∣ N → ω (t p) = (a p:ℂ)) ∧
    ∀ i, ∃ f:CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 ∧
      ∀ p, Nat.Prime p → ¬ p ∣ N → IsIntegral ℤ (q (t p) i) ∧ T p f (q (t p) i)

def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ),
    let B := MvPowerSeries (Fin g) ℤ_[p]
    IsAdicComplete (maximalIdeal B) B ∧ Finite (ResidueField B) ∧
    (∃ x : List B, RingTheory.Sequence.IsRegular B x ∧ Ideal.ofList x = maximalIdeal B) ∧
    Ideal.span (insert (p : B) (Set.range (MvPowerSeries.X : Fin g → B))) = maximalIdeal B ∧
    (∀ b : B, ∃ k : ℕ, b - k ∈ maximalIdeal B)

def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ), 0 < n →
    let G := Fin g → Multiplicative (ZMod (p ^ n))
    let S := MonoidAlgebra (ZMod (p ^ n)) G
    let Y := Set.range (fun a : G => MonoidAlgebra.of (ZMod (p ^ n)) G a - 1)
    ∃ (_ : IsLocalRing S) (_ : Finite S),
      maximalIdeal S = Ideal.span (insert (p : S) Y) ∧
      p ≤ Nat.card (ResidueField S) ∧ Subring.closure Y = ⊤

def H4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ), 0 < n →
    let B := MvPowerSeries (Fin g) ℤ_[p]
    let G := Fin g → Multiplicative (ZMod (p ^ n))
    Ideal.span (insert (p : B) (Set.range (MvPowerSeries.X : Fin g → B))) = maximalIdeal B →
    (∀ b : B, ∃ k : ℕ, b - k ∈ maximalIdeal B) →
    ∃ φ : MonoidAlgebra (ZMod (p ^ n)) G →+* B ⧸ maximalIdeal B ^ n, Function.Surjective φ


set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro arithmetic formal diamond quotient W hΔ hcop hroot N a T hres
  obtain ⟨g,hg⟩ := arithmetic W hΔ hcop hroot hres
  let p : ℕ := 3
  haveI : Fact p.Prime := ⟨Nat.prime_three⟩
  let B := MvPowerSeries (Fin g) ℤ_[p]
  obtain ⟨d,r,t,ω,q,hd,levels,hw,forms⟩ := hg
  obtain ⟨hcomp,hfin,⟨x,hx,hxb⟩,hs,hr⟩ := formal p g
  refine ⟨B,B,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hfin,hfin,hcomp,hcomp,x,x,d,r,t,ω,q,
    hx,hxb,hx,hxb,rfl,hd,?_,hw,forms⟩
  intro n
  let G := Fin g → Multiplicative (ZMod (p ^ (n+1)))
  let S := MonoidAlgebra (ZMod (p ^ (n+1))) G
  let Y := Set.range (fun a : G => MonoidAlgebra.of (ZMod (p ^ (n+1))) G a - 1)
  obtain ⟨sL,sF,hmax,hcard,hgen⟩ := diamond p g (n+1) (Nat.succ_pos n)
  obtain ⟨L,lA,lM,lF,ρ,hlo,hup,hj,hk⟩ := levels (n+1) (Nat.succ_pos n)
  obtain ⟨φ,hφ⟩ := quotient p g (n+1) (Nat.succ_pos n) hs hr
  let ψ := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := maximalIdeal B) (Nat.le_succ n))
  have hψ : Function.Surjective ψ := Ideal.Quotient.factor_surjective _
  refine ⟨S,L,inferInstance,sL,sF,lA,lM,lF,Y,Y,ψ.comp φ,ρ,hψ.comp hφ,hlo,?_,hgen,?_,hj,hk⟩
  · rw [hmax]
    exact hup.trans (Nat.pow_le_pow_left hcard d)
  · intro a ha
    obtain ⟨b,_,hb⟩ := hj a ha
    exact ⟨b,hb⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
