import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# From finite Hecke congruences to an exact lift

At depth n ask for a normalised form on which just the first n
coefficient identities for good primes up to n hold modulo 3 to
the power n. The error terms are integral multiples of this power.
The forms can vary independently and need not be eigenforms.

At fixed level, failure of simultaneous exact lifting would express
the first coefficient as a finite linear combination of the errors.
A rational linear functional followed by clearing denominators then
forces a fixed positive integer to be divisible by every large power
of three. The resulting exact coefficient identities give the analytic
Hecke equations.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

open Filter NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory
open scoped Classical Topology ModularForm MatrixGroups UpperHalfPlane nonZeroDivisors Manifold
noncomputable section

/-- Finite-depth lifting. Only finitely many coefficient congruences are
asked for at any given depth. The form can depend on the depth. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    (∃ (M : ℕ), 0 < M ∧ M ∣ N ∧
      ∃ (g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (μ : ℕ → ℂ) (R : Subring ℂ) (I : Ideal R),
        g ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ (p ∣ M) → ∀ τ : ℍ,
          (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            μ p * g τ) ∧
        I.IsMaximal ∧ (3 : R) ∈ I ∧
        ∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * N) →
          ∃ hmem : μ p ∈ R,
            (⟨μ p, hmem⟩ -
              (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R)) ∈ I) →
    ∀ n : ℕ, ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
      let c := fun j => (qExpansion 1 f).coeff j
      c 1 = 1 ∧
      ∀ p j : ℕ, p.Prime → ¬ p ∣ N → p ≤ n → j ≤ n →
        ∃ z : ℤ, c (p*j) + (if p ∣ j then (p : ℂ) * c (j/p) else 0) -
          (((p : ℤ)+1-Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℂ) * c j =
            (3 : ℂ)^n*(z : ℂ)

/-- Finite dimension at a fixed positive level. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → FiniteDimensional ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)

/-- Simultaneous exact vanishing from divisibility on finite portions of a system. -/
def H3 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (I : Type) (r : I → ℕ) (l : V →ₗ[ℂ] ℂ) (T : I → V →ₗ[ℂ] ℂ)
    (m : ℕ), 2 ≤ m →
    (∀ n : ℕ, ∃ v : V, l v = 1 ∧ ∀ i, r i ≤ n →
      ∃ z : ℤ, T i v = (m:ℂ)^n * (z:ℂ)) →
    ∃ v : V, l v = 1 ∧ ∀ i, T i v = 0

/-- Translate the coefficient identities into the analytic Hecke equations. -/
def H4 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (a : ℕ → ℂ),
    let c := fun j => (qExpansion 1 f).coeff j
    (∀ p j : ℕ, p.Prime → ¬ p ∣ N →
      c (p*j) + (if p ∣ j then (p : ℂ)*c (j/p) else 0) = a p*c j) →
    ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
      (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        a p * f τ

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro hmod hdim hlin hfun W hd hc hirr N hg
  have hN : 0 < N := by
    unfold N
    exact Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  letI : NeZero N := ⟨hN.ne'⟩
  let Γ := (Gamma0 N).map (mapGL ℝ)
  let V := CuspForm Γ 2
  letI : FiniteDimensional ℂ V := hdim N hN
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 N] at h
  let c (j : ℕ) : V →ₗ[ℂ] ℂ := {
    toFun := fun f => (qExpansion 1 f).coeff j
    map_add' := by
      intro u v
      change (qExpansion 1 (⇑u + ⇑v)).coeff j = _
      rw [ModularForm.qExpansion_add one_pos hΓ u v]
      simp
    map_smul' := by
      intro a u
      change (qExpansion 1 (a • ⇑u)).coeff j = _
      rw [ModularForm.qExpansion_smul one_pos hΓ a u]
      simp }
  let a (p : ℕ) : ℂ := (((p : ℤ)+1-Nat.card
    (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℂ)
  let I := {p : ℕ // p.Prime ∧ ¬ p ∣ N} × ℕ
  let r (i : I) := max i.1.val i.2
  let T (i : I) : V →ₗ[ℂ] ℂ :=
    let p := i.1.val
    let j := i.2
    c (p*j) + (if p ∣ j then (p : ℂ) • c (j/p) else 0) - a p • c j
  have hT (i : I) (f : V) :
      T i f = c (i.1.val*i.2) f +
        (if i.1.val ∣ i.2 then (i.1.val : ℂ)*c (i.2/i.1.val) f else 0) -
        a i.1.val * c i.2 f := by
    by_cases h : i.1.val ∣ i.2 <;> simp [T,h]
  obtain ⟨f,hf,ht⟩ := hlin V I r (c 1) T 3 (by decide) (by
    intro n
    obtain ⟨g,hg₁,hr⟩ := hmod W hd hc hirr hg n
    refine ⟨g,hg₁,fun i hi => ?_⟩
    rw [hT]
    exact hr i.1.val i.2 i.1.property.1 i.1.property.2 (le_max_left _ _ |>.trans hi)
      (le_max_right _ _ |>.trans hi))
  refine ⟨f,fun e => one_ne_zero (hf.symm.trans (by rw [e,map_zero])),?_⟩
  have he := hfun N hN f a (by
    intro p j hp hn
    have h := ht (⟨p,hp,hn⟩,j)
    rw [hT] at h
    exact sub_eq_zero.mp h)
  simpa only [a, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast] using he

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
