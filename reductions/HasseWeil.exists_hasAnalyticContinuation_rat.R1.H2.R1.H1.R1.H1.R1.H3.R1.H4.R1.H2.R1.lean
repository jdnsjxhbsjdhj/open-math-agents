import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# Excluding a smaller level by an inertia trace

A proper divisor of a squarefree level misses some prime p.
Choose a residual representation of the curve in which inertia at p
contains a nonidentity unipotent. Irreducibility gives an element
whose trace changes after multiplication by this inertia element.

The lower-level system is unramified at p. Restricting the same two
elements to its field therefore gives equal traces. Comparison at
good primes transports the equality up the tower, a contradiction.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

open Filter NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory
open scoped Classical Topology ModularForm MatrixGroups UpperHalfPlane nonZeroDivisors Manifold
noncomputable section

lemma fc_restrict {A E : Type} [Field A] [NumberField A] [IsGalois ℚ A]
    [Field E] [NumberField E] (i : A →ₐ[ℚ] E) (g : E ≃ₐ[ℚ] E) :
    ∃ s : A ≃ₐ[ℚ] A, ∀ x, g (i x) = i (s x) := by
  letI := i.toAlgebra
  letI : IsScalarTower ℚ A E := IsScalarTower.of_algebraMap_eq fun r => (i.commutes r).symm
  exact ⟨g.restrictNormal A,fun x => (g.restrictNormal_commutes A x).symm⟩

lemma ml_inertia {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (P : {P : Ideal (𝓞 E) // P.IsMaximal}) (p : ℕ) (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1)
    (τ : E ≃ₐ[ℚ] E) (hτ : ∀ x : 𝓞 E, τ • x - x ∈ P.1)
    (i : L →ₐ[ℚ] E) (g : L ≃ₐ[ℚ] L) (h : ∀ y, τ (i y) = i (g y)) :
    ∃ R : {R : Ideal (𝓞 L) // R.IsMaximal}, (p : 𝓞 L) ∈ R.1 ∧ ∀ y : 𝓞 L, g • y - y ∈ R.1 := by
  letI : P.1.IsMaximal := P.2
  let j := RingOfIntegers.mapRingHom i.toRingHom
  let R := P.1.comap j
  have hR : (p : 𝓞 L) ∈ R := by
    change j (p : 𝓞 L) ∈ P.1
    rwa [map_natCast]
  have hne : R ≠ ⊥ := by
    intro hv
    rw [hv, Ideal.mem_bot] at hR
    exact Nat.cast_ne_zero.mpr hp.ne_zero hR
  have hmax : R.IsMaximal := (Ideal.comap_isPrime j P.1).isMaximal hne
  refine ⟨⟨R,hmax⟩, hR, ?_⟩
  intro y
  have hj : τ • j y = j (g • y) := RingOfIntegers.ext (h (y : L))
  change j (g • y - y) ∈ P.1
  rw [map_sub, ← hj]
  exact hτ (j y)

/-- Ramified residual representations of the semistable curve.
The field of definition may contain any prescribed finite Galois field. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∀ p : ℕ, p.Prime → p ∣ N →
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), 5 ≤ ℓ ∧ ℓ ≠ p ∧
      ∀ (K : Subfield ℂ) [NumberField K] [IsGalois ℚ K],
      let F := AlgebraicClosure (ZMod ℓ)
      ∃ (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : K →ₐ[ℚ] L)
        (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) F),
          (∀ q : ℕ, q.Prime → ¬ q ∣ ℓ*N →
            ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (q : 𝓞 L) ∈ P →
            ∀ σ : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, σ • z - z^q ∈ P) →
            (ρ σ).val.trace = (((q : ℤ)+1-Nat.card
              (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) : F) ∧
            (ρ σ).val.det = (q : F)) ∧
          (∀ v : Fin 2 → F, v ≠ 0 → ∃ g, ∀ z : F, (ρ g).val.mulVec v ≠ z • v) ∧
          ∃ (P : Ideal (𝓞 L)) (s : L ≃ₐ[ℚ] L), P.IsMaximal ∧ (p : 𝓞 L) ∈ P ∧
            (∀ z : 𝓞 L, s • z - z ∈ P) ∧ ρ s ≠ 1 ∧ ((ρ s).val - 1)^2 = 0

/-- Residual representations of a good-prime Hecke system are unramified
outside the level and the residual characteristic. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∀ D : ℕ, 0 < D → D ∣ N →
    ∀ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
      g ≠ 0 → (∀ p : ℕ, p.Prime → ¬ (p ∣ N) → ∀ τ : ℍ,
          (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ℂ) * g τ) →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], 5 ≤ ℓ →
      let F := AlgebraicClosure (ZMod ℓ)
      ∃ (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L)
        (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) F),
          (∀ q : ℕ, q.Prime → ¬ q ∣ ℓ*N →
            ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (q : 𝓞 L) ∈ P →
            ∀ σ : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, σ • z - z^q ∈ P) →
            (ρ σ).val.trace = (((q : ℤ)+1-Nat.card
              (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) : F) ∧
            (ρ σ).val.det = (q : F)) ∧
          ∀ p : ℕ, p.Prime → ¬ p ∣ ℓ*D →
          ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (p : 𝓞 L) ∈ P →
          ∀ s : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, s • z - z ∈ P) → ρ s = 1

/-- Agreement of traces in a tower from agreement at the good primes. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] (L K : Subfield ℂ) [NumberField L] [NumberField K]
    [IsGalois ℚ L] [IsGalois ℚ K] (i : L →ₐ[ℚ] K)
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) F)
    (ρ' : (K ≃ₐ[ℚ] K) →* Matrix.GeneralLinearGroup (Fin 2) F)
    (a : ℕ → F) (m : ℕ), 0 < m →
    (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (q : 𝓞 L) ∈ P →
      ∀ σ : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, σ • z - z^q ∈ P) →
      (ρ σ).val.trace = a q ∧ (ρ σ).val.det = (q : F)) →
    (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ (P : Ideal (𝓞 K)), P.IsMaximal → (q : 𝓞 K) ∈ P →
      ∀ σ : K ≃ₐ[ℚ] K, (∀ z : 𝓞 K, σ • z - z^q ∈ P) →
      (ρ' σ).val.trace = a q ∧ (ρ' σ).val.det = (q : F)) →
    ∀ (g : K ≃ₐ[ℚ] K) (s : L ≃ₐ[ℚ] L), (∀ x, g (i x) = i (s x)) →
      (ρ' g).val.trace = (ρ s).val.trace

/-- A nonidentity unipotent in an irreducible representation is visible to traces. -/
def H4 : Prop :=
  ∀ (F : Type) [Field F] (G : Type) [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) F),
    (∀ v : Fin 2 → F, v ≠ 0 → ∃ g : G, ∀ z : F, (ρ g).val.mulVec v ≠ z • v) →
    ∀ s : G, ρ s ≠ 1 → ((ρ s).val - 1)^2 = 0 →
      ∃ g : G, (ρ (s*g)).val.trace ≠ (ρ g).val.trace

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro hcurve hform hcmp htrace W hd hc N D hD hdvd hlt
  rintro ⟨f,hf,he⟩
  have hp0 : ∃ p ∈ W.Δ.natAbs.primeFactors, ¬ p ∣ D := by
    by_contra! hn
    exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hD
      (Finset.prod_primes_dvd D (fun _ h => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors h)) hn))
  obtain ⟨p,hp',hpn⟩ := hp0
  have hp := Nat.prime_of_mem_primeFactors hp'
  have hpN : p ∣ N := Finset.dvd_prod_of_mem (fun q => q) hp'
  obtain ⟨ℓ,hpr,h5,hne,hres⟩ := hcurve W hd hc p hp hpN
  have hℓ := hpr.out
  have hpℓ : ¬ p ∣ ℓ*D := fun h => (hp.dvd_mul.mp h).elim
    (fun e => hne ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp e).symm) hpn
  obtain ⟨L,hL,hg,ρ,hρ,hun⟩ := hform W hd hc D hD hdvd f hf he ℓ h5
  obtain ⟨K,hK,hg',i,ρ',hρ',hi,P,s,hP,hm,hs,hn,hsq⟩ := hres L
  obtain ⟨u,hu⟩ := fc_restrict i s
  obtain ⟨R,hm',hr⟩ := ml_inertia ⟨P,hP⟩ p hp hm s hs i u hu
  have he₀ : ρ u = 1 := hun p hp hpℓ R.1 R.2 hm' u hr
  let F := AlgebraicClosure (ZMod ℓ)
  obtain ⟨g,hg₀⟩ := htrace F _ ρ' hi s hn hsq
  obtain ⟨v,hv⟩ := fc_restrict i g
  have hc' := hcmp F L K i ρ ρ' (fun q => (((q : ℤ)+1-Nat.card
      (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) : F))
      (ℓ*N) (Nat.mul_pos hℓ.pos (hD.trans hlt)) hρ hρ'
  have hmul : ∀ x, (s*g) (i x) = i ((u*v) x) := by
    intro x
    rw [AlgEquiv.mul_apply,hv,hu,AlgEquiv.mul_apply]
  apply hg₀
  rw [hc' (s*g) (u*v) hmul,hc' g v hv,map_mul,he₀,one_mul]

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
