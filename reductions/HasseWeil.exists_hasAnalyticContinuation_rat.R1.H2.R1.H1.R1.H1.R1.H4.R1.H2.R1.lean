import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# Transfer of modularity through the three-to-five switch

Choose an auxiliary curve with irreducible three-torsion and the
same Galois action on the five-torsion. Modularity of the auxiliary
curve gives a Fourier system at an arbitrary level. Comparison of
the two torsion actions makes the good coefficients congruent
modulo five outside a finite set.

After level lowering, averaging the Fourier series gives the analytic
Hecke equations. A maximal ideal containing the kernel of the
reduction map witnesses all the required congruences.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/810dbe8a2c47f8832b2437c8525c5601b5d6b5bc/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.lean

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1

open Filter NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory
open scoped Classical Topology ModularForm MatrixGroups UpperHalfPlane nonZeroDivisors Manifold
noncomputable section

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical

private lemma sum_roots_of_unity {p m : ℕ} (hp : p.Prime) :
    ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j =
      if p ∣ m then (1 : ℂ) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) with hζ_def
  by_cases hdvd : p ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ_def]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((p * k : ℕ) : ℂ)) / (p : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hp0]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(k : ℤ), by push_cast; rfl⟩
    simp [hζ1, hp0]
  · have hζne : ζ ≠ 1 := by
      intro h1
      rw [hζ_def, Complex.exp_eq_one_iff] at h1
      obtain ⟨r, hr⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm_eq : (m : ℂ) = (r : ℂ) * (p : ℂ) := by
        have hmul := congrArg (fun z : ℂ => z * (p : ℂ)) hr
        have hlhs : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ) * (p : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
          field_simp [hp0]
        have hrhs : (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (p : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((r : ℂ) * (p : ℂ)) := by ring
        rw [hlhs, hrhs] at hmul
        exact mul_left_cancel₀ h2piI hmul
      have hm_int : (m : ℤ) = r * (p : ℤ) := by exact_mod_cast hm_eq
      have hpdvd_int : (p : ℤ) ∣ (m : ℤ) := ⟨r, hm_int.trans (mul_comm _ _)⟩
      exact hdvd (Int.ofNat_dvd.mp hpdvd_int)
    have hζp : ζ ^ p = 1 := by
      rw [hζ_def, ← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hp0]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(m : ℤ), by push_cast; rfl⟩
    rw [if_neg hdvd, geom_sum_eq hζne, hζp, sub_self, zero_div, mul_zero]

private lemma hasSum_hecke_qExpansion {N p : ℕ} [NeZero N] (hp : p.Prime)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (τ : ℍ) :
    let c : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
    HasSum
      (fun n : ℕ =>
        (c (p * n) + (if ¬ p ∣ N ∧ p ∣ n then (p : ℂ) * c (n / p) else 0)) •
          (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
      ((if p ∣ N then 0 else (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
  intro c
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hh : 0 < Γ.strictWidthInfty := Γ.strictWidthInfty_pos
  have hΓ : Γ.strictWidthInfty ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  have hwidth : Γ.strictWidthInfty = 1 := strictWidthInfty_Gamma0 N
  have hsum_all : ∀ z : ℍ,
      HasSum (fun m : ℕ => c m * (Function.Periodic.qParam (1 : ℝ) z) ^ m) (f z) := by
    intro z
    have hs := ModularForm.hasSum_qExpansion f hh hΓ z
    rw [hwidth] at hs
    exact hs
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_inj : Function.Injective (fun n : ℕ => p * n) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp.pos hab
  set q : ℂ := Function.Periodic.qParam (1 : ℝ) τ with hq_def
  have hpart1 :
      HasSum
        (fun n : ℕ => (if ¬ p ∣ N ∧ p ∣ n then (p : ℂ) * c (n / p) else 0) * q ^ n)
        (if p ∣ N then 0 else (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
    by_cases hdiv : p ∣ N
    · simp only [hdiv, ↓reduceIte, not_true_eq_false, false_and, zero_mul]
      exact hasSum_zero
    · simp only [hdiv, ↓reduceIte, not_false_eq_true, true_and]
      have him1 : 0 < ((p : ℂ) * (τ : ℂ)).im := by
        rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
        exact mul_pos hp_pos τ.im_pos
      have hq1 : Function.Periodic.qParam (1 : ℝ) (ofComplex ((p : ℂ) * (τ : ℂ))) = q ^ p := by
        rw [hq_def, Function.Periodic.qParam, Function.Periodic.qParam,
          ofComplex_apply_of_im_pos him1, ← Complex.exp_nat_mul]
        congr 1
        simp only [Complex.ofReal_one, div_one]
        ring
      have h1_base : HasSum (fun m : ℕ => (p : ℂ) * c m * q ^ (p * m))
          ((p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
        have hs := (hsum_all (ofComplex ((p : ℂ) * (τ : ℂ)))).mul_left (p : ℂ)
        refine hs.congr_fun fun m => ?_
        rw [hq1, ← pow_mul]
        ring
      have hcomp :
          ((fun n : ℕ => (if p ∣ n then (p : ℂ) * c (n / p) else 0) * q ^ n) ∘
            (fun m : ℕ => p * m)) =
            fun m : ℕ => (p : ℂ) * c m * q ^ (p * m) := by
        funext m
        simp [Nat.mul_div_right m hp.pos]
      rw [← hcomp] at h1_base
      refine (hp_inj.hasSum_iff ?_).mp h1_base
      intro n hn
      have hndvd : ¬ p ∣ n := by
        intro hd
        obtain ⟨m, rfl⟩ := hd
        exact hn ⟨m, rfl⟩
      simp [hndvd]
  have hpart2 :
      HasSum
        (fun n : ℕ => c (p * n) * q ^ n)
        (((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
    have hsum_j : ∀ j ∈ Finset.range p,
        HasSum
          (fun m : ℕ =>
            c m * (Function.Periodic.qParam (1 : ℝ)
              (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m)
          (f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) :=
      fun j _ => hsum_all _
    have hsum_all_j := (hasSum_sum hsum_j).mul_left ((p : ℂ)⁻¹)
    have hterm_eq : ∀ m : ℕ,
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
            c m * (Function.Periodic.qParam (1 : ℝ)
              (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m =
          c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
            (if p ∣ m then (1 : ℂ) else 0) := by
      intro m
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hfactor : ∀ j ∈ Finset.range p,
          c m * (Function.Periodic.qParam (1 : ℝ)
              (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m =
            (c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j := by
        intro j _
        have him_j : 0 < (((τ : ℂ) + (j : ℂ)) / (p : ℂ)).im := by
          rw [div_eq_mul_inv, Complex.mul_im]
          have hinv_im : ((p : ℂ)⁻¹).im = 0 := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
          have hinv_re : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
          rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
          exact mul_pos τ.im_pos (inv_pos.mpr hp_pos)
        rw [Function.Periodic.qParam, ofComplex_apply_of_im_pos him_j,
          ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc (c m), ← Complex.exp_add]
        congr 2
        simp only [Complex.ofReal_one, div_one]
        field_simp [hp0]
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      calc ((p : ℂ)⁻¹) *
            ((c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              ∑ j ∈ Finset.range p,
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j)
          = (c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              (((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j) := by ring
        _ = c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
              (if p ∣ m then (1 : ℂ) else 0) := by rw [sum_roots_of_unity hp]
    have hsum_simp := hsum_all_j.congr_fun fun m => (hterm_eq m).symm
    have hsupp : ∀ m ∉ Set.range (fun n : ℕ => p * n),
        c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
          (if p ∣ m then (1 : ℂ) else 0) = 0 := by
      intro m hm
      have hndvd : ¬ p ∣ m := by
        intro hd
        obtain ⟨n, rfl⟩ := hd
        exact hm ⟨n, rfl⟩
      simp [hndvd]
    have hcomp2 := (hp_inj.hasSum_iff hsupp).mpr hsum_simp
    refine hcomp2.congr_fun fun n => ?_
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, mul_one]
    congr 1
    rw [hq_def, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simp only [Complex.ofReal_one, div_one]
    push_cast
    field_simp [hp0]
  have hcomb := hpart1.add hpart2
  refine hcomb.congr_fun fun n => ?_
  simp only [smul_eq_mul]
  ring

theorem ap_transform :
  ∀ (N : ℕ), 0 < N → ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (a : ℕ → ℂ),
    let c := fun j => (qExpansion 1 f).coeff j
    (∀ p j : ℕ, p.Prime → ¬ p ∣ N →
      c (p*j) + (if p ∣ j then (p : ℂ)*c (j/p) else 0) = a p*c j) →
    ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
      (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        a p * f τ := by
  intro N hN f a c hrec p hp hd τ
  letI : NeZero N := ⟨hN.ne'⟩
  have hΓ : (1 : ℝ) ∈ ((Gamma0 N).map (mapGL ℝ)).strictPeriods := by
    have h := ((Gamma0 N).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 N] at h
  have h := hasSum_hecke_qExpansion hp f τ
  dsimp only at h
  rw [if_neg hd] at h
  apply h.unique
  refine ((ModularForm.hasSum_qExpansion f zero_lt_one hΓ τ).mul_left (a p)).congr_fun fun j => ?_
  have he := hrec p j hp hd
  unfold c at he
  simp only [hd,not_false_eq_true,true_and,he,smul_eq_mul,mul_assoc]

/-- The auxiliary elliptic curve in the three-to-five switch, with matching
bases of the geometric five-torsion and semistable reduction at three and five. -/
def H1 : Prop :=
  let V := Fin 2 → ZMod 5
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    ∃ (U : WeierstrassCurve ℤ), U.Δ ≠ 0 ∧
      (∀ x : ℚ, ((U.baseChange ℚ).Ψ₃).eval x ≠ 0) ∧
      (∀ p : ℕ, p = 3 ∨ p = 5 → ¬ (p ∣ U.c₄.natAbs ∧ p ∣ U.Δ.natAbs)) ∧
      ∃ (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L)
        (e : V →+ (W.baseChange L).toAffine.Point)
        (f : V →+ (U.baseChange L).toAffine.Point),
        Function.Injective e ∧ Function.Injective f ∧
        (∀ P : (W.baseChange L).toAffine.Point, 5 • P = 0 ↔ ∃ v, e v = P) ∧
        (∀ (σ : L ≃ₐ[ℚ] L) (v w : V),
          WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ.toAlgHom (e v) = e w →
          WeierstrassCurve.Affine.Point.map (W' := U.toAffine) σ.toAlgHom (f v) = f w)

/-- Frobenius traces for curves with the same residual Galois action. -/
def H2 : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], 5 ≤ ℓ →
    let V := Fin 2 → ZMod ℓ
    ∀ (W U : WeierstrassCurve ℤ), W.Δ ≠ 0 → U.Δ ≠ 0 →
    ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
      (e : V →+ (W.baseChange L).toAffine.Point) (f : V →+ (U.baseChange L).toAffine.Point),
      Function.Injective e → Function.Injective f →
      (∀ P : (W.baseChange L).toAffine.Point, ℓ • P = 0 ↔ ∃ v, e v = P) →
      (∀ (σ : L ≃ₐ[ℚ] L) (v w : V),
        WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ.toAlgHom (e v) = e w →
        WeierstrassCurve.Affine.Point.map (W' := U.toAffine) σ.toAlgHom (f v) = f w) →
      ∀ p : ℕ, p.Prime → ¬ p ∣ ℓ * W.Δ.natAbs * U.Δ.natAbs →
        (ℓ : ℤ) ∣ ((p : ℤ)+1-Nat.card (U.map (Int.castRingHom (ZMod p))).toAffine.Point) -
          ((p : ℤ)+1-Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point)

/-- Level lowering and removal of the exceptional set for a modular
system congruent to the trace of the curve away from finitely many primes. -/
def H3 : Prop :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let a := fun p : ℕ => (p : ℤ)+1-Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
    ∀ D S : ℕ, 0 < D → 0 < S →
      ∀ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
      let c := fun n => (qExpansion 1 g).coeff n
      c 1 = 1 → (∀ p n : ℕ, p.Prime → ¬ p ∣ D →
        c (p*n) + (if p ∣ n then (p : ℂ)*c (n/p) else 0) = c p*c n) →
      (∀ p : ℕ, p.Prime → ¬ p ∣ S → ∃ z : ℤ, c p = (a p : ℂ) + 5*(z : ℂ)) →
      ∃ M : ℕ, 0 < M ∧ M ∣ N ∧
        ∃ f : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
          let b := fun n => (qExpansion 1 f).coeff n
          b 1 = 1 ∧ (∀ p n : ℕ, p.Prime → ¬ p ∣ M →
            b (p*n) + (if p ∣ n then (p : ℂ)*b (n/p) else 0) = b p*b n) ∧
          ∃ (R : Subring ℂ) (φ : R →+* AlgebraicClosure (ZMod 5)),
            ∀ p : ℕ, p.Prime → ¬ p ∣ 5*N →
              ∃ h : b p ∈ R, φ ⟨b p,h⟩ = (a p : AlgebraicClosure (ZMod 5))

/-- Modularity of the auxiliary curve with irreducible three-torsion.
The level and the finite exceptional set are unrestricted. -/
def H4 : Prop :=
  ∀ (U : WeierstrassCurve ℤ), U.Δ ≠ 0 →
    (∀ x : ℚ, ((U.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    (∀ p : ℕ, p = 3 ∨ p = 5 → ¬ (p ∣ U.c₄.natAbs ∧ p ∣ U.Δ.natAbs)) →
    ∃ (D S : ℕ), 0 < D ∧ 0 < S ∧
      ∃ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
        let c := fun n => (qExpansion 1 g).coeff n
        c 1 = 1 ∧ (∀ p n : ℕ, p.Prime → ¬ p ∣ D →
          c (p*n) + (if p ∣ n then (p : ℂ)*c (n/p) else 0) = c p*c n) ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ S →
          c p = (((p : ℤ)+1-Nat.card (U.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℂ)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro haux hcmp hlower hmod W hd hc h3 N
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨U,hU,hu3,hss,L,hL,hg,e,f,he,hf,ht,hσ⟩ := haux W hd hc h3
  obtain ⟨D,S,hD,hS,g,hg1,hrec,htr⟩ := hmod U hU hu3 hss
  let B := 5 * W.Δ.natAbs * U.Δ.natAbs
  have hb : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hd))
    (Int.natAbs_pos.mpr hU)
  have hcong (p : ℕ) (hp : p.Prime) (hn : ¬ p ∣ S * B) :
      ∃ z : ℤ, (qExpansion 1 g).coeff p =
        (((p : ℤ)+1-Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℂ) +
          5*(z : ℂ) := by
    have hs : ¬ p ∣ S := fun h => hn (dvd_mul_of_dvd_left h _)
    have hb' : ¬ p ∣ B := fun h => hn (dvd_mul_of_dvd_right h _)
    obtain ⟨z,hz⟩ := hcmp 5 (by decide) W U hd hU L e f he hf ht hσ p hp hb'
    refine ⟨z,?_⟩
    have hgp := htr p hp hs
    dsimp only at hgp
    rw [hgp]
    have eq := sub_eq_iff_eq_add'.mp hz
    exact_mod_cast eq
  obtain ⟨M,hM,hMN,F,hF,hT,R,φ,hφ⟩ := hlower W hd hc h3 D (S*B) hD
    (Nat.mul_pos hS hb) g hg1 hrec hcong
  let b := fun j => (qExpansion 1 F).coeff j
  obtain ⟨I,hI,hker⟩ := Ideal.exists_le_maximal (RingHom.ker φ) (RingHom.ker_ne_top φ)
  refine ⟨M,hM,hMN,F,b,R,I,?_,ap_transform M hM F b hT,hI,hker ?_,?_⟩
  · intro h
    simp [h, qExpansion_zero] at hF
  · rw [RingHom.mem_ker, map_ofNat]
    exact CharP.ofNat_eq_zero (AlgebraicClosure (ZMod 5)) 5
  · intro p hp hn
    obtain ⟨h,hp'⟩ := hφ p hp hn
    refine ⟨h,hker ?_⟩
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    simpa only [b, map_sub, map_add, map_one, map_intCast, map_natCast,
      Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast] using hp'

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
