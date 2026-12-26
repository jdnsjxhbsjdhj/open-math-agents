import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/drdedge/open-math-agents/blob/458d91e256690d58a07f40b8974b8a0bcdd0f0b8/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H2.R1.lean

/-!
# The two degeneracy tests when the square divides the level

The operator at the bad prime lowers the level. Apply it first to the
given form and then to its Fricke transform. In the common kernel, an
inertia element whose trace differs from two obstructs a fixed vector.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane NumberField IsDedekindDomain Ideal
open scoped MatrixGroups Classical

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]


private lemma fixed_trace {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (hd : A.det = 1) (x : Fin 2 → K) (hx : x ≠ 0) (he : A.mulVec x = x) :
    A.trace = 2 := by
  have hz : (A - 1).det = 0 := by
    by_contra h
    have e : (A - 1).mulVec x = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, he, sub_self]
    apply hx
    have hh := congrArg (fun y => ((A - 1)⁻¹).mulVec y) e
    change ((A - 1)⁻¹).mulVec ((A - 1).mulVec x) = ((A - 1)⁻¹).mulVec 0 at hh
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hh
    exact hh
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, sub_zero, Matrix.trace_fin_two] at hz hd ⊢
  linear_combination hd - hz

def H1 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ a : ℕ → ℤ,
    ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 →
    (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        (a q : ℂ) * f τ) →
    ∀ p : ℕ, p.Prime → p^2 ∣ N →
      (∀ z : ℍ, (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ))) = 0) →
      let F := fun z : ℍ =>
        f (ofComplex (-1 / ((N : ℂ) * (z : ℂ)))) * (N : ℂ) / ((N : ℂ) * (z : ℂ))^2
      (∀ z : ℍ, (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, F (ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ))) = 0) →
      ∃ (l : ℕ) (_ : Fact l.Prime), (l = 5 ∨ l = 7) ∧ p ≠ l ∧
      ∀ (D : Type) [Field D] [NumberField D],
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
        (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l)),
        (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)})),
          let H := Q.inertia (L ≃ₐ[ℚ] L)
          (∀ i ∈ H, (τ i).det = 1) ∧
          ∃ i ∈ H, (τ i).trace ≠ 2) ∧
        ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
          ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
            (_ : Finite (𝓞 L ⧸ Q)), let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
          (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l)

def H2 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ a : ℕ → ℤ,
    ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 →
    (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        (a q : ℂ) * f τ) →
    ∀ p : ℕ, p.Prime → p^2 ∣ N →
      (∀ z : ℍ, (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ))) = 0) ∨
      ∃ g : CuspForm ((Gamma0 (N/p)).map (mapGL ℝ)) 2, g ≠ 0 ∧
        ∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
          (q : ℂ) * g (ofComplex ((q : ℂ) * (τ : ℂ))) +
            (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
            (a q : ℂ) * g τ

def H3 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ a : ℕ → ℤ,
    ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 →
    (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        (a q : ℂ) * f τ) →
    ∃ g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, g ≠ 0 ∧
      (⇑g = fun z : ℍ =>
        f (ofComplex (-1 / ((N : ℂ) * (z : ℂ)))) * (N : ℂ) / ((N : ℂ) * (z : ℂ))^2) ∧
      ∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
          (q : ℂ) * g (ofComplex ((q : ℂ) * (τ : ℂ))) +
            (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
            (a q : ℂ) * g τ

set_option maxHeartbeats 1100000 in
theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro primitive lower fricke N hN a f hf he v p hN2
  have hp : p.Prime := by
    unfold p
    rw [residueField_card_eq_prime v]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2
  rcases lower N hN a f hf he p hp hN2 with h | h
  · obtain ⟨g,hg,hg',heg⟩ := fricke N hN a f hf he
    rcases lower N hN a g hg heg p hp hN2 with h' | h'
    · right
      rw [hg'] at h'
      obtain ⟨l,hl,h57,hpl,u⟩ := primitive N hN a f hf he p hp hN2 h h'
      refine ⟨l,hl,h57,hpl,?_⟩
      intro D _ _
      obtain ⟨L,fL,nL,gL,dL,τ,hi,good⟩ := u D
      refine ⟨L,fL,nL,gL,dL,τ,?_,good⟩
      intro Q hQ hov H
      obtain ⟨hd,i,hi',hne⟩ := hi Q hQ hov
      refine ⟨hd,?_⟩
      rintro ⟨x,hx,heq⟩
      exact hne (fixed_trace _ (hd i hi') x hx (heq i hi'))
    · exact Or.inl h'
  · exact Or.inl h

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
