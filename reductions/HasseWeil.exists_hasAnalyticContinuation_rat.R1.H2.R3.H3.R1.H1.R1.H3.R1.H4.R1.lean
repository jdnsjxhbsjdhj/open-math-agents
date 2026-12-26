import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Recovering exact good-prime traces from residual modularity

For arbitrarily large residual characteristics we ask only for a finite
window of congruences. Both the coefficient ring and the form can
vary. The discriminant supplies a common level by restriction of the
transformation law. The Hecke differences take values in the space of all
functions, so simultaneous recovery needs no stability theorem for Hecke
operators on cusp forms.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

/-- Residual modularity at arbitrarily large primes with a weight-two
lift of level dividing the absolute minimal discriminant. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ)) →
    ¬ IsCoprime W.c₄ W.Δ →
    ∀ b : ℕ, ∃ ℓ > b, ℓ.Prime ∧ ∃ m : ℕ, 0 < m ∧ m ∣ W.Δ.natAbs ∧
      ∃ (f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2)
        (R : Subalgebra ℤ ℂ) (k : Type) (_ : Field k) (_ : CharP k ℓ) (φ : R →+* k),
        f ≠ 0 ∧ ∀ p < ℓ, p.Prime → ¬ ((p : ℤ) ∣ W.Δ) →
          ∃ x : R, IsAlgebraic ℤ (x : ℂ) ∧ φ x = 0 ∧ ∀ τ : ℍ,
            (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
              (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p,
                f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              ((((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ℂ)
                + (x : ℂ)) * f τ

/-- Finite dimensionality at a fixed positive level. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → FiniteDimensional ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)

/-- A nonzero algebraic number cannot vanish in arbitrarily large
residue characteristics, uniformly over the ring used to reduce it. -/
def H3 : Prop :=
  ∀ x : ℂ, IsAlgebraic ℤ x → x ≠ 0 → ∃ b : ℕ, ∀ ℓ > b,
    ∀ (R : Subalgebra ℤ ℂ) (k : Type) [Field k] [CharP k ℓ] (φ : R →+* k) (y : R),
      (y : ℂ) = x → φ y ≠ 0

/-- Simultaneous recovery from growing finite systems of scalar errors
on a finite-dimensional source with a possibly larger target space. -/
def H4 : Prop :=
  ∀ (V U : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup U] [Module ℂ U] (j : V →ₗ[ℂ] U), Function.Injective j →
    ∀ (T : ℕ → V →ₗ[ℂ] U) (S : ℕ → Set ℂ),
      (∀ x : ℂ, x ≠ 0 → ∃ b : ℕ, ∀ ℓ > b, x ∉ S ℓ) →
      (∀ b : ℕ, ∃ ℓ > b, ∃ v : V, v ≠ 0 ∧
        ∀ p < ℓ, ∃ x ∈ S ℓ, T p v = x • j v) →
      ∃ v : V, v ≠ 0 ∧ ∀ p, T p v = 0

private lemma raise_level {m N : ℕ} (h : m ∣ N)
    (f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2) :
    ∃ g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, ∀ τ : ℍ, g τ = f τ := by
  have inc : (Gamma0 N).map (mapGL ℝ) ≤ (Gamma0 m).map (mapGL ℝ) := by
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨γ, Gamma0_mem.mpr ?_, rfl⟩
    simpa only [map_intCast, map_zero] using
      congrArg (ZMod.castHom h (ZMod m)) (Gamma0_mem.mp hγ)
  exact ⟨{ toFun := f.toFun
           slash_action_eq' := fun γ hγ => f.slash_action_eq' γ (inc hγ)
           holo' := f.holo'
           zero_at_cusps' := fun {_} hc => f.zero_at_cusps' (IsCusp.mono inc hc) },
    fun _ => rfl⟩

private lemma hecke_differences (a : ℕ → ℂ) :
    ∃ H : ℕ → (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ), ∀ p f (τ : ℍ),
      H p f τ = (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        (p : ℂ)⁻¹ * (∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) -
          a p * f τ := by
  refine ⟨fun p => {
    toFun := fun f τ => (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
      (p : ℂ)⁻¹ * (∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) -
        a p * f τ
    map_add' := ?_
    map_smul' := ?_ }, fun _ _ _ => rfl⟩
  · intro f g
    funext τ
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  · intro c f
    funext τ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1.H4 := by
  intro residual fd avoidLarge recover W hΔ hmin hadd
  let D := W.Δ.natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr hΔ
  let a (p : ℕ) : ℂ :=
    (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ℂ)
  let S (ℓ : ℕ) := {x : ℂ | x = 0 ∨ IsAlgebraic ℤ x ∧
    ∃ (R : Subalgebra ℤ ℂ) (k : Type) (_ : Field k) (_ : CharP k ℓ) (φ : R →+* k) (y : R),
      (y : ℂ) = x ∧ φ y = 0}
  have avoid (x : ℂ) (hx : x ≠ 0) : ∃ b : ℕ, ∀ ℓ > b, x ∉ S ℓ := by
    by_cases hi : IsAlgebraic ℤ x
    · obtain ⟨b, hb⟩ := avoidLarge x hi hx
      refine ⟨b, ?_⟩
      rintro ℓ hℓ (h | ⟨_, R, k, hk, hc, φ, y, hy, hz⟩)
      · exact hx h
      · exact @hb ℓ hℓ R k hk hc φ y hy hz
    · refine ⟨0, ?_⟩
      rintro _ _ (h | ⟨h, _⟩)
      · exact hx h
      · exact hi h
  let j : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2 →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := fun f => (f : ℍ → ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Injective j := fun _ _ h => CuspForm.ext fun τ => congrFun h τ
  obtain ⟨H, hH⟩ := hecke_differences a
  let T (p : ℕ) := if p.Prime ∧ ¬ p ∣ D then (H p).comp j else 0
  haveI := fd D hD
  have approx (b : ℕ) : ∃ ℓ > b, ∃ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
      g ≠ 0 ∧ ∀ p < ℓ, ∃ x ∈ S ℓ, T p g = x • j g := by
    obtain ⟨ℓ, hℓ, _, m, _, hm, f, R, k, hk, hc, φ, hf, he⟩ :=
      residual W hΔ hmin hadd b
    obtain ⟨g, hg⟩ := raise_level (N := D) hm f
    refine ⟨ℓ, hℓ, g, ?_, ?_⟩
    · intro h
      apply hf
      exact CuspForm.ext fun τ => by simpa [h] using (hg τ).symm
    · intro p hpℓ
      by_cases hp : p.Prime ∧ ¬ p ∣ D
      · obtain ⟨x, hx, hz, heq⟩ :=
          he p hpℓ hp.1 (fun hd => hp.2 (Int.natCast_dvd.mp hd))
        refine ⟨(x : ℂ), Or.inr ⟨hx, R, k, hk, hc, φ, x, rfl, hz⟩, ?_⟩
        have hjg : j g = (f : ℍ → ℂ) := funext hg
        rw [show T p = (H p).comp j from if_pos hp, LinearMap.comp_apply, hjg]
        funext τ
        rw [hH, Pi.smul_apply, smul_eq_mul, heq]
        dsimp only [a]
        ring
      · refine ⟨0, Or.inl rfl, ?_⟩
        rw [show T p = 0 from if_neg hp, LinearMap.zero_apply, zero_smul]
  obtain ⟨f, hf, h⟩ := recover _ _ j hj T S avoid approx
  refine ⟨D, hD, fun _ _ => Int.natCast_dvd.symm, f, hf, ?_⟩
  intro p hp hn τ
  have he := congrFun (h p) τ
  rw [show T p = (H p).comp j from if_pos ⟨hp, hn⟩, LinearMap.comp_apply, hH,
    Pi.zero_apply] at he
  exact sub_eq_zero.mp he

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1
