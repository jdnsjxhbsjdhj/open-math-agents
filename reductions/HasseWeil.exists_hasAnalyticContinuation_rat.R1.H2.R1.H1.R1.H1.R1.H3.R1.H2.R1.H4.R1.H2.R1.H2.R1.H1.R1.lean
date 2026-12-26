import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Comparing the two actions in characteristic three

The integral Hecke matrices give integrality of the prime coefficients
and a common eigenvector over any residue field. Recover a plane from
the Frobenius relation on that eigenspace. On the elliptic side use the
absence of a rational three-division root to get irreducibility. Both
actions have the cyclotomic determinant at every good prime away from three.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve NumberField Ideal
open scoped Classical ModularForm

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ (n : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℤ),
    (∀ f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2,
      let b := fun i : ℕ => (qExpansion 1 f).coeff i
      b 1 = 1 →
      (∀ p : ℕ, p.Prime → ∀ i : ℕ, 0 < i →
        b (p*i) + (if p ∣ m then 0 else if p ∣ i then (p : ℂ) * b (i/p) else 0) = b p * b i) →
      ∃ x : Fin n → ℂ, x ≠ 0 ∧ ∀ p : ℕ, p.Prime →
        ((T p).map (Int.castRingHom ℂ)).mulVec x = b p • x) ∧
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
  ∀ (n : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℤ) (b : ℕ → ℂ) (x : Fin n → ℂ),
    x ≠ 0 → (∀ p : ℕ, p.Prime → ((T p).map (Int.castRingHom ℂ)).mulVec x = b p • x) →
    (∀ p : ℕ, p.Prime → IsIntegral ℤ (b p)) ∧
    ∀ (R : Subring ℂ) (I : Ideal R) [I.IsMaximal] (hb : ∀ p : ℕ, p.Prime → b p ∈ R),
      ∃ y : Fin n → R ⧸ I, y ≠ 0 ∧ ∀ (p : ℕ) (hp : p.Prime),
        ((T p).map (Int.castRingHom (R ⧸ I))).mulVec y = (Ideal.Quotient.mk I ⟨b p,hb p hp⟩) • y

def H3 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let a := fun p : ℕ => (p : ℤ)+1-(Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Algebra D L] [DecidableEq L],
      (∃ ζ : L, IsPrimitiveRoot ζ 3) ∧
      ∃ τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod 3),
      ∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ 3*N →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (τ g).trace = (a p : ZMod 3) ∧ (τ g).det = (p : ZMod 3)

def H4 : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ (K : Type) [Field K] [CharP K 3] (n : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℤ)
      (b : ℕ → K) (x : Fin n → K), x ≠ 0 →
    (∀ q : ℕ, q.Prime → ((T q).map (Int.castRingHom K)).mulVec x = b q • x) →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], (∃ ζ : L, IsPrimitiveRoot ζ 3) →
    ∀ (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin n) (Fin n) (ZMod 3)),
      let U := fun q => (T q).map (Int.castRingHom (ZMod 3))
      (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ g, Commute (U q) (ρ g)) →
      (∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ 3*m →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        ρ g + (p : ZMod 3) • ρ g⁻¹ = U p) →
      ∃ τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) K,
      ∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ 3*m →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (τ g).trace = b p ∧ (τ g).det = (p : K)


set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro lattice specialise torsion realise W hΔ _ hirr N a m hm hd f b h1 he
  obtain ⟨n,T,ha,hg⟩ := lattice m hm
  obtain ⟨x,hx,hT⟩ := ha f h1 he
  obtain ⟨hint,hres⟩ := specialise n T b x hx hT
  refine ⟨hint,?_⟩
  intro R I hI hi hb
  let K := R ⧸ I
  letI : I.IsMaximal := hI
  letI : Field K := Ideal.Quotient.field I
  haveI : CharP K 3 := by
    apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact_mod_cast hi
  obtain ⟨y,hy,hyT⟩ := hres R I hb
  obtain ⟨D,fD,nD,hs⟩ := torsion W hΔ hirr
  obtain ⟨L,fL,nL,gL,alg,ρ,hc,hq⟩ := hg D
  letI : DecidableEq L := Classical.decEq L
  obtain ⟨hζ,τ,hτ⟩ := hs L
  let b' (p : ℕ) : K := if hp : p.Prime then Ideal.Quotient.mk I ⟨b p,hb p hp⟩ else 0
  obtain ⟨σ,hσ⟩ := realise m hm K n T b' y hy (by
    intro p hp
    simpa only [b',dif_pos hp] using hyT p hp) L hζ ρ hc hq
  let ι := ZMod.castHom (dvd_refl 3) K
  refine ⟨L,fL,nL,gL,σ,ι.mapMatrix.toMonoidHom.comp τ,?_⟩
  intro p hp hN Q hQ hP fin g
  have hpm : ¬ p ∣ 3*m := fun h => hN (h.trans (Nat.mul_dvd_mul_left 3 hd))
  obtain ⟨hm₁,hm₂⟩ := hσ p hp hpm Q hQ hP fin
  obtain ⟨he₁,he₂⟩ := hτ p hp hN Q hQ hP fin
  refine ⟨hm₁.trans (dif_pos hp),?_,hm₂.trans ?_⟩
  · change (ι.mapMatrix (τ g)).trace = (a p : K)
    exact (AddMonoidHom.map_trace ι (τ g)).symm.trans
      ((congrArg ι he₁).trans (map_intCast ι (a p)))
  · change (p : K) = (ι.mapMatrix (τ g)).det
    rw [← RingHom.map_det, he₂, map_natCast]

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
