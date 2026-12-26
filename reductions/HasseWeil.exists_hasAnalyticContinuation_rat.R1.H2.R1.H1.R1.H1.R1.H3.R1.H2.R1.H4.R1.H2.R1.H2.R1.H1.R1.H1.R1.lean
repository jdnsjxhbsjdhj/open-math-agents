import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# The integral Hecke matrices at all primes

The relations on cycles at good primes determine the geometric input.
The integral matrices at primes dividing the level are needed separately
for integrality of the remaining Fourier coefficients.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open NumberField IsDedekindDomain Ideal
open scoped Classical ModularForm MatrixGroups

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (n : ℕ) (A : Gamma0 m → Fin n → ℤ) (γ : Fin n → Gamma0 m),
    ((∀ a b, A (a*b) = A a + A b) ∧
    (∀ i j, A (γ i) j = if i = j then 1 else 0) ∧
    (∀ u : Gamma0 m → ℂ, (∀ a b, u (a*b) = u a + u b) →
      ∀ a, u a = ∑ j, (A a j : ℂ) * u (γ j))) →
    ∀ T : ℕ → Matrix (Fin n) (Fin n) ℤ,
    (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ i,
      let α := fun (j : Fin (q+1)) (z : ℍ) => if j.val = q then
        ofComplex ((q : ℂ) * (z : ℂ)) else ofComplex (((z : ℂ) + (j.val : ℂ)) / (q : ℂ))
      ∃ (σ : Equiv.Perm (Fin (q+1))) (δ : Fin (q+1) → Gamma0 m),
      (∀ j z, α j ((γ i : SL(2, ℤ)) • z) = (δ j : SL(2, ℤ)) • α (σ j) z) ∧
        ∀ k, T q i k = ∑ j, A (δ j) k) →
    ∀ (D : Type) [Field D] [NumberField D],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
      (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin n) (Fin n) (ZMod 3)),
      let U := fun q => (T q).map (Int.castRingHom (ZMod 3))
      (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ g, Commute (U q) (ρ g)) ∧
      ∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ 3*m →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        ρ g + (p : ZMod 3) • ρ g⁻¹ = U p

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ (n : ℕ) (A : Gamma0 m → Fin n → ℤ) (γ : Fin n → Gamma0 m) (T : ℕ → Matrix (Fin n) (Fin n) ℤ),
    ((∀ a b, A (a*b) = A a + A b) ∧
    (∀ i j, A (γ i) j = if i = j then 1 else 0) ∧
    (∀ u : Gamma0 m → ℂ, (∀ a b, u (a*b) = u a + u b) →
      ∀ a, u a = ∑ j, (A a j : ℂ) * u (γ j))) ∧
    (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ i,
      let α := fun (j : Fin (q+1)) (z : ℍ) => if j.val = q then
        ofComplex ((q : ℂ) * (z : ℂ)) else ofComplex (((z : ℂ) + (j.val : ℂ)) / (q : ℂ))
      ∃ (σ : Equiv.Perm (Fin (q+1))) (δ : Fin (q+1) → Gamma0 m),
      (∀ j z, α j ((γ i : SL(2, ℤ)) • z) = (δ j : SL(2, ℤ)) • α (σ j) z) ∧
        ∀ k, T q i k = ∑ j, A (δ j) k) ∧
    (∀ f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2,
      let b := fun i : ℕ => (qExpansion 1 f).coeff i
      b 1 = 1 →
      (∀ p : ℕ, p.Prime → ∀ i : ℕ, 0 < i →
        b (p*i) + (if p ∣ m then 0 else if p ∣ i then (p : ℂ) * b (i/p) else 0) = b p * b i) →
      ∃ x : Fin n → ℂ, x ≠ 0 ∧ ∀ p : ℕ, p.Prime →
        ((T p).map (Int.castRingHom ℂ)).mulVec x = b p • x)

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro geometry periods m hm
  obtain ⟨n,A,γ,T,hA,hT,hf⟩ := periods m hm
  exact ⟨n,T,hf,geometry m hm n A γ hA T hT⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
