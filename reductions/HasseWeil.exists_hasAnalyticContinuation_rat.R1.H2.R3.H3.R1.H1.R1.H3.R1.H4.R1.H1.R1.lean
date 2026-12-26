import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# Lifting the residual character in the cuspidal Hecke algebra

A common eigenline is obtained in the image of any component of the
finite integral algebra through the residual character. Only Hecke
operators at good primes below the residual characteristic are needed.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup

/-- Residual occurrence on the integral algebra at a bounded level.
The residue field may enlarge when passing to a larger finite order. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ)) →
    ¬ IsCoprime W.c₄ W.Δ →
    ∀ b : ℕ, ∃ ℓ > b, ℓ.Prime ∧ ∃ m : ℕ, 0 < m ∧ m ∣ W.Δ.natAbs ∧
    let V := CuspForm ((Gamma0 m).map (mapGL ℝ)) 2
    ∀ (B : Type) [CommRing B] [Module.Finite ℤ B]
      (ρ : B →+* Module.End ℂ V) (t : ℕ → B), Function.Injective ρ →
    (∀ p < ℓ, p.Prime → ¬ p ∣ m → ∀ f : V, ∀ τ : ℍ,
      ρ (t p) f τ = (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p,
          f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) →
    ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ) (φ : B →+* k),
      ∀ p < ℓ, p.Prime → ¬ ((p : ℤ) ∣ W.Δ) →
        φ (t p) = (((p : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : k)

/-- Commuting good Hecke operators on holomorphic cusp forms. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    let V := CuspForm ((Gamma0 m).map (mapGL ℝ)) 2
    ∃ T : ℕ → Module.End ℂ V, (∀ p q, Commute (T p) (T q)) ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ f : V, ∀ τ : ℍ,
        T p f τ = (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
          (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p,
            f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))

/-- A finite faithful integral order for any finite window of good primes. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m →
    let V := CuspForm ((Gamma0 m).map (mapGL ℝ)) 2
    ∀ T : ℕ → Module.End ℂ V, (∀ p q, Commute (T p) (T q)) →
    (∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ f : V, ∀ τ : ℍ,
      T p f τ = (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p,
          f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) →
    FiniteDimensional ℂ V ∧ ∀ b : ℕ,
      ∃ (B : Type) (_ : CommRing B) (_ : Module.Finite ℤ B)
        (ρ : B →+* Module.End ℂ V) (t : ℕ → B),
        Function.Injective ρ ∧ ∀ p < b, p.Prime → ¬ p ∣ m → ρ (t p) = T p

/-- Deligne–Serre lifting inside a faithful complex representation. -/
def H4 : Prop :=
  ∀ (B V k : Type) [CommRing B] [Module.Finite ℤ B]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Field k]
    (ρ : B →+* Module.End ℂ V), Function.Injective ρ →
    ∀ φ : B →+* k, ∃ (v : V) (R : Subalgebra ℤ ℂ) (χ : B →+* R) (ψ : R →+* k),
      v ≠ 0 ∧ ∀ b : B, ψ (χ b) = φ b ∧ ρ b v = (χ b : ℂ) • v

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro residual operators order lift W hΔ hmin hadd b
  obtain ⟨ℓ, hℓ, hp, m, hm, hd, hres⟩ := residual W hΔ hmin hadd b
  let V := CuspForm ((Gamma0 m).map (mapGL ℝ)) 2
  obtain ⟨T, hcomm, hT⟩ := operators m hm
  obtain ⟨fd, horder⟩ := order m hm T hcomm hT
  haveI : FiniteDimensional ℂ V := fd
  obtain ⟨B, hB, hfin, ρ, t, hinj, ht⟩ := horder ℓ
  obtain ⟨k, hk, hchar, φ, hφ⟩ := hres B ρ t hinj (by
    intro p hpl hprime hg f τ
    rw [ht p hpl hprime hg]
    exact hT p hprime hg f τ)
  obtain ⟨f, R, χ, ψ, hf, hχ⟩ := lift B V k ρ hinj φ
  refine ⟨ℓ, hℓ, hp, m, hm, hd, f, R, k, hk, hchar, ψ, hf, ?_⟩
  intro p hpl hprime hg
  have hn : ¬ p ∣ m := fun h => hg (Int.natCast_dvd.mpr (h.trans hd))
  let a : ℤ := (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
  refine ⟨χ (t p - (a : B)), ?_, ?_, ?_⟩
  · exact ((Algebra.IsIntegral.isIntegral (R := ℤ) (t p - (a : B))).map
      (R.val.comp χ.toIntAlgHom)).isAlgebraic
  · rw [(hχ _).1, map_sub, map_intCast, hφ p hpl hprime hg]
    simp only [a, Int.cast_sub, Int.cast_add, Int.cast_one, sub_self]
  intro τ
  rw [← hT p hprime hn f τ, ← ht p hpl hprime hn, (hχ _).2]
  let c := R.val.toRingHom.comp χ
  change c (t p) * f τ = (((p : ℤ) : ℂ) + 1 -
      ((Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℂ) +
        c (t p - (a : B))) * f τ
  rw [map_sub, map_intCast, show (a : ℂ) = ((p : ℤ) : ℂ) + 1 -
    ((Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℂ) by
    simp only [a, Int.cast_sub, Int.cast_add, Int.cast_one]]
  ring

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
