import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# Descent to a minimal residual level

The geometric lowering input produces a maximal ideal of a Hecke algebra
at a smaller level. Lifting this ideal supplies the complex character that
retains all residual congruences at once. At a minimal positive level the
extra level factors have therefore disappeared. The final arithmetic step
fills in primes omitted by the initial finite exceptional set.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1

open Complex Real UpperHalfPlane CongruenceSubgroup WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

/-- Residual level lowering to a maximal ideal at a smaller level. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let a := fun p : ℕ => (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
    ∀ K S : ℕ, 0 < K → 0 < S → ¬ K ∣ N →
      ∀ (f : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2) (R : Subring ℂ) (I : Ideal R),
        let b := fun n : ℕ => (qExpansion 1 f).coeff n
        b 1 = 1 →
        (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
          b (p*n) + (if p ∣ K then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n) →
        I.IsMaximal → (3 : R) ∈ I →
        (∀ p : ℕ, p.Prime → ¬ p ∣ S → ∃ h : b p ∈ R, (⟨b p, h⟩ - (a p : R)) ∈ I) →
        ∃ D T : ℕ, 0 < D ∧ D < K ∧ 0 < T ∧
          ∃ (B : Type) (_ : CommRing B) (_ : Module.Finite ℤ B) (J : Ideal B) (t : ℕ → B),
            (∀ z : ℤ, z ≠ 0 → (z : B) ∈ nonZeroDivisors B) ∧ J.IsMaximal ∧ (3 : B) ∈ J ∧
            (∀ p : ℕ, p.Prime → ¬ p ∣ T → t p - (a p : B) ∈ J) ∧
            ∀ χ : B →+* ℂ, ∃ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
              let c := fun n : ℕ => (qExpansion 1 g).coeff n
              c 1 = 1 ∧
              (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
                c (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * c (n/p) else 0) = c p * c n) ∧
              ∀ p : ℕ, p.Prime → ¬ p ∣ T → c p = χ (t p)

/-- Equality of residual traces outside a finite set extends to all primes
of common good reduction away from three at a divisor of the conductor.
The coefficient ring can be enlarged to include the remaining eigenvalues. -/
def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let a := fun p : ℕ => (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
    ∀ K S : ℕ, 0 < K → 0 < S → K ∣ N →
      ∀ (f : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2) (R : Subring ℂ) (I : Ideal R),
        let b := fun n : ℕ => (qExpansion 1 f).coeff n
        b 1 = 1 →
        (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
          b (p*n) + (if p ∣ K then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n) →
        I.IsMaximal → (3 : R) ∈ I →
        (∀ p : ℕ, p.Prime → ¬ p ∣ S → ∃ h : b p ∈ R, (⟨b p, h⟩ - (a p : R)) ∈ I) →
        ∃ (R' : Subring ℂ) (I' : Ideal R'), I'.IsMaximal ∧ (3 : R') ∈ I' ∧
          ∀ p : ℕ, p.Prime → ¬ p ∣ 3*N → ∃ h : b p ∈ R', (⟨b p, h⟩ - (a p : R')) ∈ I'

/-- Lifting a residual character through a characteristic zero component. -/
def H3 : Prop :=
  ∀ (B : Type) [CommRing B] [Module.Finite ℤ B],
    (∀ z : ℤ, z ≠ 0 → (z : B) ∈ nonZeroDivisors B) →
    ∀ J : Ideal B, J.IsMaximal →
      ∃ (R : Subring ℂ) (φ : B →+* R) (I : Ideal R), I.IsMaximal ∧ ∀ x ∈ J, φ x ∈ I

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro lower extendTraces lift W hΔ hcop hroot N K₀ S₀ hK₀ hS₀ g₀ R₀ I₀ c₀ h1₀ hT₀ _ hI₀ h3₀ hres₀
  let a := fun p : ℕ => (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
  let Has := fun K : ℕ => 0 < K ∧ ∃ S : ℕ, 0 < S ∧
      ∃ (f : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2) (R : Subring ℂ) (I : Ideal R),
        let b := fun n : ℕ => (qExpansion 1 f).coeff n
        b 1 = 1 ∧
        (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
          b (p*n) + (if p ∣ K then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n) ∧
        I.IsMaximal ∧ (3 : R) ∈ I ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ S → ∃ h : b p ∈ R, (⟨b p, h⟩ - (a p : R)) ∈ I
  have ex : ∃ K, Has K := by
    refine ⟨K₀, hK₀, S₀, hS₀, g₀, R₀, I₀, h1₀, hT₀, hI₀, h3₀, ?_⟩
    simpa only [a, Int.cast_sub, Int.cast_add, Int.cast_one] using hres₀
  let K := Nat.find ex
  obtain ⟨hK, S, hS, f, R, I, h1, hT, hI, h3, hres⟩ := Nat.find_spec ex
  have hd : K ∣ N := by
    by_contra hn
    obtain ⟨D, T, hD, hlt, hpos, B, bR, bF, J, t, reg, hJ, h3J, hcong, classicalForm⟩ :=
      lower W hΔ hcop hroot K S hK hS hn f R I h1 hT hI h3 hres
    obtain ⟨R', φ, I', hI', hm⟩ := lift B reg J hJ
    obtain ⟨g, h1', hT', he⟩ := classicalForm (R'.subtype.comp φ)
    apply Nat.find_min ex hlt
    refine ⟨hD, T, hpos, g, R', I', h1', hT', hI', ?_, ?_⟩
    · simpa only [map_ofNat] using hm 3 h3J
    · intro p hp ht
      rw [he p hp ht]
      refine ⟨(φ (t p)).property, ?_⟩
      have h := hm _ (hcong p hp ht)
      rw [map_sub, map_intCast] at h
      exact h
  obtain ⟨R', I', hI', h3', h⟩ := extendTraces W hΔ hcop hroot K S hK hS hd f R I h1 hT hI h3 hres
  refine ⟨K, hK, hd, f, R', I', h1, ?_, hI', h3', ?_⟩
  · intro p hp hk n hn
    change ¬ p ∣ Nat.find ex at hk
    simpa only [if_neg hk] using hT p hp n hn
  · simpa only [Int.cast_add, Int.cast_sub, Int.cast_one] using h

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
