import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Recovering the missing trace at three

Use residual representations with matching good Frobenius traces and
cyclotomic determinants. A finite Galois comparison recovers the trace
at three in each residual characteristic at least five.

To return to characteristic zero, take the minimal polynomial of the
difference at three. If the difference is nonzero its constant term
is a nonzero integer, yet every sufficiently large prime divides it.
The coefficient subring may vary with the residual characteristic.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H4_R1

open Filter NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory
open scoped Classical Topology ModularForm MatrixGroups UpperHalfPlane nonZeroDivisors Manifold
noncomputable section

lemma fc_vanish (z : ℂ) (hi : IsIntegral ℤ z)
    (h : ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], 5 ≤ ℓ →
      ∃ (R : Subring ℂ) (φ : R →+* AlgebraicClosure (ZMod ℓ)) (x : R),
        (x : ℂ) = z ∧ φ x = 0) : z = 0 := by
  by_contra hz
  have hq : IsIntegral ℚ z := hi.tower_top
  have hc : (minpoly ℤ z).coeff 0 ≠ 0 := by
    intro he
    apply minpoly.coeff_zero_ne_zero hq hz
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, Polynomial.coeff_map, he, map_zero]
  obtain ⟨ℓ, hℓ, hp⟩ := Nat.exists_infinite_primes (((minpoly ℤ z).coeff 0).natAbs + 5)
  letI : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨R, φ, x, hx, hφ⟩ := h ℓ (by omega)
  have hr : Polynomial.aeval x (minpoly ℤ z) = 0 := by
    apply R.subtype_injective
    change R.subtype.toIntAlgHom (Polynomial.aeval x (minpoly ℤ z)) = R.subtype.toIntAlgHom 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (x : ℂ) (minpoly ℤ z) = 0
    rw [hx, minpoly.aeval]
  have hcℓ : ((minpoly ℤ z).coeff 0 : AlgebraicClosure (ZMod ℓ)) = 0 := by
    have hm := Polynomial.aeval_algHom_apply φ.toIntAlgHom x (minpoly ℤ z)
    rw [hr, map_zero, RingHom.toIntAlgHom_apply, hφ,
      ← Polynomial.coeff_zero_eq_aeval_zero'] at hm
    exact hm
  have hd := (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod ℓ)) ℓ _).mp hcℓ
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp hd)
  omega

/-- Residual Galois realisation of the good Hecke eigenvalues. -/
def H1 : Prop :=
  let eig (M : ℕ) (h : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) : Prop :=
    let c := fun n => (qExpansion 1 h).coeff n
    c 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
    (∀ p : ℕ, p.Prime → p ∣ M → ∀ k : ℕ, c (p ^ (k + 1)) = c p * c (p ^ k))
  ∀ (N : ℕ), 0 < N → ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, eig N f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], 5 ≤ ℓ →
      ∃ (R : Subring ℂ) (φ : R →+* AlgebraicClosure (ZMod ℓ)) (u : ℕ → R)
        (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L)
        (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (AlgebraicClosure (ZMod ℓ))),
        ∀ p : ℕ, p.Prime → ¬ p ∣ ℓ*N →
          (u p : ℂ) = (qExpansion 1 f).coeff p ∧
          ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (p : 𝓞 L) ∈ P →
          ∀ σ : L ≃ₐ[ℚ] L, (∀ x : 𝓞 L, σ • x - x^p ∈ P) →
            (ρ σ).val.trace = φ (u p) ∧ (ρ σ).val.det = (p : AlgebraicClosure (ZMod ℓ))

/-- Good Frobenius polynomials of the residual representation of the curve. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let ap (p : ℕ) : ℤ := (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], 5 ≤ ℓ →
      ∃ (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L)
        (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (AlgebraicClosure (ZMod ℓ))),
        ∀ p : ℕ, p.Prime → ¬ p ∣ ℓ*N →
          ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (p : 𝓞 L) ∈ P →
          ∀ σ : L ≃ₐ[ℚ] L, (∀ x : 𝓞 L, σ • x - x^p ∈ P) →
            (ρ σ).val.trace = (ap p : AlgebraicClosure (ZMod ℓ)) ∧ (ρ σ).val.det = (p : AlgebraicClosure (ZMod ℓ))

/-- Integrality at a good prime, from just the normalisation and its recursion. -/
def H3 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
    let c := fun n => (qExpansion 1 f).coeff n
    c 1 = 1 →
    (∀ k : ℕ, c (3^(k+2)) = c 3 * c (3^(k+1)) - 3 * c (3^k)) →
    IsIntegral ℤ (c 3)

/-- Uniqueness of two-dimensional Frobenius traces after omission of
finitely many primes. Both systems have the cyclotomic determinant. -/
def H4 : Prop :=
  ∀ (F : Type) [Field F] (L K : Subfield ℂ) [NumberField L] [NumberField K]
    [IsGalois ℚ L] [IsGalois ℚ K]
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) F)
    (ρ' : (K ≃ₐ[ℚ] K) →* Matrix.GeneralLinearGroup (Fin 2) F)
    (a b : ℕ → F) (m d : ℕ), 0 < m → 0 < d →
    (∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (p : 𝓞 L) ∈ P →
      ∀ σ : L ≃ₐ[ℚ] L, (∀ x : 𝓞 L, σ • x - x^p ∈ P) →
      (ρ σ).val.trace = a p ∧ (ρ σ).val.det = (p : F)) →
    (∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ (P : Ideal (𝓞 K)), P.IsMaximal → (p : 𝓞 K) ∈ P →
      ∀ σ : K ≃ₐ[ℚ] K, (∀ x : 𝓞 K, σ • x - x^p ∈ P) →
      (ρ' σ).val.trace = b p ∧ (ρ' σ).val.det = (p : F)) →
    (∀ p : ℕ, p.Prime → ¬ p ∣ d*m → a p = b p) →
    ∀ p : ℕ, p.Prime → ¬ p ∣ m → a p = b p

set_option maxHeartbeats 950000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 W hΔ hcop N ap hN f hf he
  have hN' : 0 < N := by
    unfold N
    exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hint : IsIntegral ℤ ((qExpansion 1 f).coeff 3) :=
    h3 N hN' f hf.1 (fun k => by simpa using hf.2.2.1 3 Nat.prime_three hN k)
  apply sub_eq_zero.mp
  apply fc_vanish _ (hint.sub (isIntegral_intCast _))
  intro ℓ hℓ h5
  have hpr := hℓ.out
  have h3ℓ : ¬ 3 ∣ ℓ := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h
    omega
  have h3m : ¬ 3 ∣ ℓ*N := fun h =>
    (Nat.prime_three.dvd_mul.mp h).elim h3ℓ hN
  obtain ⟨R,φ,u,L,hL,hgL,ρ,hρ⟩ := h1 N hN' f hf ℓ h5
  obtain ⟨K,hK,hgK,ρ',hρ'⟩ := h2 W hΔ hcop ℓ h5
  have heq (p : ℕ) (hp : p.Prime) (h : ¬ p ∣ 3*(ℓ*N)) :
      φ (u p) = (ap p : AlgebraicClosure (ZMod ℓ)) := by
    have hgood : ¬ p ∣ ℓ*N := fun e => h (dvd_mul_of_dvd_right e _)
    have hfar : ¬ p ∣ 3*N := fun e => h (by rw [mul_left_comm]; exact dvd_mul_of_dvd_right e _)
    have hu : u p = (ap p : R) := by
      apply Subtype.ext
      rw [(hρ p hp hgood).1,he p hp hfar]
      simp
    rw [hu,map_intCast]
  have ht := h4 (AlgebraicClosure (ZMod ℓ)) L K ρ ρ'
    (fun p => φ (u p)) (fun p => (ap p : AlgebraicClosure (ZMod ℓ)))
    (ℓ*N) 3 (Nat.mul_pos hpr.pos hN') (by decide)
    (fun p hp hm => (hρ p hp hm).2) hρ' heq 3 Nat.prime_three h3m
  refine ⟨R,φ,u 3 - (ap 3 : R),?_,?_⟩
  · simp [(hρ 3 Nat.prime_three h3m).1]
  · rw [map_sub,map_intCast,ht,sub_self]

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H4_R1
