import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3552965d09336321feed38b3d06defec07c2f14/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H3.R1.H3.R1.H4.R1.lean

/-!
# Normalisation and the split cyclotomic case

Pass from the good Hecke eigenspace to an eigenvector for every prime
operator. If the traces eventually agree with one plus the cyclotomic
character at either admissible prime, the split representation suffices.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup IsDedekindDomain
open NumberField ModularForm Ideal
open scoped Classical

def H1 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (a : ℕ → ℤ) (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2),
    let b := fun n : ℕ => (qExpansion 1 g).coeff n
    b 1 = 1 →
    (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ) * b (n/q) else 0) = b q * b n) →
    (∀ q : ℕ, q.Prime → ¬ q ∣ N → b q = (a q : ℂ)) →
    ∀ v : HeightOneSpectrum (𝓞 ℚ),
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    ¬ Nat.card k ^ 2 ∣ N →
    (∀ l : ℕ, (l = 5 ∨ l = 7) → (l : k) ≠ 0 →
      ¬ ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q → (a q : ZMod l) = 1 + (q : ZMod l)) →
    ∃ (l : ℕ) (_ : Fact l.Prime), (l = 5 ∨ l = 7) ∧ (l : k) ≠ 0 ∧
    ∀ (D : Type) [Field D] [NumberField D],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
      (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l))
      (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
      (∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), (τ i).trace = 2 ∧ (τ i).det = 1) ∧
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l)

def H2 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ a : ℕ → ℤ,
    ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 →
    (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        (a q : ℂ) * f τ) →
    ∃ g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
    let b := fun n : ℕ => (qExpansion 1 g).coeff n
    b 1 = 1 ∧
    (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ) * b (n/q) else 0) = b q * b n) ∧
    ∀ q : ℕ, q.Prime → ¬ q ∣ N → b q = (a q : ℂ)

def H3 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (l : ℕ) [Fact l.Prime],
    (l : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ 0 →
    ∀ (D : Type) [Field D] [NumberField D],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
      (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l))
      (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
      (∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), (τ i).trace = 2 ∧ (τ i).det = 1) ∧
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (τ g).trace = 1 + (q : ZMod l) ∧ (τ g).det = (q : ZMod l)

theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro nonEisenstein normalise splitRep N hN a f hf eig v k hv
  by_cases h : ∃ l : ℕ, (l = 5 ∨ l = 7) ∧ (l : k) ≠ 0 ∧
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q → (a q : ZMod l) = 1 + (q : ZMod l)
  · obtain ⟨l, hl, hk, b, hb⟩ := h
    haveI hp : Fact l.Prime := ⟨by rcases hl with h | h <;> subst l <;> decide⟩
    refine ⟨l, hp, hl, hk, ?_⟩
    intro D _ _
    obtain ⟨L, hF, hK, hG, hD, τ, Q, hQ, hV, hi, d, hd⟩ := splitRep v l hk D
    refine ⟨L, hF, hK, hG, hD, τ, Q, hQ, hV, hi, max b d, ?_⟩
    intro q hq hgt P hP hL hfin
    obtain ⟨htrace, hdet⟩ := hd q hq (lt_of_le_of_lt (le_max_right _ _) hgt) P hP hL hfin
    exact ⟨htrace.trans (hb q hq (lt_of_le_of_lt (le_max_left _ _) hgt)).symm, hdet⟩
  · obtain ⟨g, h1, recg, good⟩ := normalise N hN a f hf eig
    exact nonEisenstein N hN a g h1 recg good v hv (fun l hl hk e => h ⟨l, hl, hk, e⟩)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
