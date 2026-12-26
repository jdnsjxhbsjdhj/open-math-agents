import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/drdedge/open-math-agents/blob/5f02ac36dfc41dfd5b239572432afc1efee472b8/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H3.R1.H3.R1.H4.R1.H1.R1.lean

/-!
# The semistable pairing and the cuspidal boundary

The first hypothesis retains the Galois and Hecke comparison. Its local
input consists of the cusp labels and an inertia-fixed subspace of the
Jacobian containing its own orthogonal complement under the Weil pairing.
The second hypothesis gives the inertia exponent on the whole extension.
The third derives orthogonality from the toric rank bound.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open NumberField IsDedekindDomain Ideal
open scoped Classical ModularForm MatrixGroups

open Module (finrank)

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
  ∀ (p : ℕ) [Fact p.Prime], ¬ p^2 ∣ m →
  ∀ (l : ℕ) [Fact l.Prime], l = 5 ∨ l = 7 → p ≠ l →
  ∀ (D : Type) [Field D] [NumberField D],
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin n) (Fin n) (ZMod l))
    (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})),
    let U := fun q => (T q).map (Int.castRingHom (ZMod l))
    ∃ ζ : L, IsPrimitiveRoot ζ l ∧
    (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ g, Commute (U q) (ρ g)) ∧
    (let F := ZMod l
     let X := Fin n → F
     let I := w.asIdeal.inertia (L ≃ₐ[ℚ] L)
     let r := fun g => (ρ g).mulVec
     ∃ (Y V J : Submodule F X) (b : LinearMap.BilinForm F X), Y ≤ V ∧ V ≤ J ∧
       (∀ g : L ≃ₐ[ℚ] L, (∀ c d : ℕ, c*d=m → ∀ z : L, z^c=1 → z^d=1 → g z=z) →
         ∀ x, r g x-x ∈ J) ∧
       (∀ i ∈ I, ∀ y ∈ V, r i y = y) ∧
       (b.restrict J).Nondegenerate ∧
       (∀ i ∈ I, ∀ x ∈ J, ∀ y ∈ J, ζ^(b (r i x) (r i y)).val = i (ζ^(b x y).val)) ∧
       (∀ x ∈ V, ∀ y ∈ Y, b x y = 0) ∧
       finrank F J ≤ finrank F V + finrank F Y) ∧
    ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      ρ g + (q : ZMod l) • ρ g⁻¹ = U q

def H2 : Prop :=
  ∀ (m p l n : ℕ) [Fact p.Prime] [Fact l.Prime], ¬ p^2 ∣ m → 3 ≤ l → p ≠ l →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
      (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
      (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin n) (Fin n) (ZMod l)),
      let X := Fin n → ZMod l
      let I := w.asIdeal.inertia (L ≃ₐ[ℚ] L)
      let r := fun g => (ρ g).mulVec
      ∀ (V J : Submodule (ZMod l) X) (b : X → X → L), V ≤ J →
        (∀ g : L ≃ₐ[ℚ] L, (∀ c d : ℕ, c*d=m → ∀ z : L, z^c=1 → z^d=1 → g z=z) →
          ∀ x, r g x-x ∈ J) →
        (∀ i ∈ I, ∀ y ∈ V, r i y = y) →
        (∀ x ∈ J, ∀ y ∈ J, b x y ^ l = 1 ∧ ∀ i ∈ I, b (r i x) (r i y) = i (b x y)) →
        (∀ x ∈ J, ∀ y ∈ J, (∀ z ∈ V, b x z = b y z) → x-y ∈ V) →
        ∀ i ∈ I, ρ (i^l) = 1

def H3 : Prop :=
  ∀ (l n : ℕ) [Fact l.Prime] (L : Type) [Field L] (ζ : L), IsPrimitiveRoot ζ l →
    let X := Fin n → ZMod l
    ∀ (Y V J : Submodule (ZMod l) X) (b : LinearMap.BilinForm (ZMod l) X),
      Y ≤ V → V ≤ J → (b.restrict J).Nondegenerate →
      (∀ x ∈ V, ∀ y ∈ Y, b x y = 0) →
      finrank (ZMod l) J ≤ finrank (ZMod l) V + finrank (ZMod l) Y →
      ∀ x ∈ J, ∀ y ∈ J, (∀ z ∈ V, ζ ^ (b z x).val = ζ ^ (b z y).val) → x-y ∈ V

set_option maxHeartbeats 980000 in
theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro geometry monodromy rank m hm n A γ hA T hT p hp hpm l hl h57 hpl D _ _
  obtain ⟨L,fL,nL,gL,alg,ρ,w,hw,ζ,hζ,hc,hfil,B,hes⟩ :=
    geometry m hm n A γ hA T hT p hpm l h57 hpl D
  obtain ⟨Y,V,J,b,hY,hV,hB,hF,hN,hP,hO,hR⟩ := hfil
  let β := fun x y : Fin n → ZMod l => ζ ^ (b y x).val
  have hC := rank l n L ζ hζ Y V J b hY hV hN hO hR
  refine ⟨L,fL,nL,gL,alg,ρ,w,hw,⟨ζ,hζ⟩,hc,?_,B,hes⟩
  refine monodromy m p l n hpm (by omega) hpl L w ρ V J β hV hB hF ?_ hC
  intro x hx y hy
  refine ⟨?_,fun i hi => hP i hi y hy x hx⟩
  unfold β
  rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
