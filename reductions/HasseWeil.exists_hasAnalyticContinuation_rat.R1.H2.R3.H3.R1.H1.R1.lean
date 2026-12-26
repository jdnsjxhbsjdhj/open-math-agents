import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.ZMod.Basic

-- Credit: @bigdegenenergy

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1.H1`
(modularity at prime powers for integral short Weierstrass elliptic curves `y^2 = x^3 + A x + B`)
to four independent arithmetic and automorphic pillars:

1. `H1`: Unified prime-power Hecke recurrence of `WeierstrassCurve.LFunction` over `ℚ`:
   `a(p^(k+2)) = a(p) * a(p^(k+1)) - (if good at v then p else 0) * a(p^k)`.
2. `H2`: Good-prime modularity for semistable curves (Wiles and Taylor-Wiles): existence of a
   positive level `N` supported exactly on bad primes and a nonzero weight-2 cusp form on `Gamma0 N`
   matching `T_p` eigenvalues `E.LFunction p` at all good primes `p` not dividing `N`.
3. `H3`: Good-prime modularity for non-semistable curves (Breuil-Conrad-Diamond-Taylor): the
   corresponding good-prime `T_p`-eigenform existence when `E` has additive reduction at some place.
4. `H4`: Minimal-level local-global compatibility at bad primes (Atkin-Lehner and Carayol): at the
   minimal level `N` admitting a nonzero good-prime `T_p`-eigenform for `E`, that eigenform also
   matches `U_p` eigenvalues `E.LFunction p` at every bad prime `p` dividing `N`.

Unconditionally in `main`, we prove:
- exact weight-2 Hecke `T_p` / `U_p` q-expansion action via root-of-unity orthogonality and
  uniqueness of q-expansion coefficients;
- nonvanishing of `(qExpansion 1 f).coeff 1` for every nonzero simultaneous Hecke eigenform;
- normalization `g = ((qExpansion 1 f).coeff 1)⁻¹ • f`, coprime multiplicativity, and the
  prime-power Hecke recurrence for `g`;
- minimal-level selection via `Nat.find`, combining `H2`, `H3`, `H4`, and `H1` to match
  `(qExpansion 1 g).coeff (p ^ k) = E.LFunction (p ^ k)` at all prime powers `p ^ k`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma localPolynomial_coeff_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

private lemma localPowerSeries_constantCoeff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : ((W.localPolynomial R : PowerSeries ℤ)).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul : (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

private lemma isMultiplicative_localEulerFactor {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have h1 : (W.localPowerSeries R).constantCoeff = 1 := localPowerSeries_constantCoeff W
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hcard : Nat.card (IsLocalRing.ResidueField R) =
        Fintype.card (IsLocalRing.ResidueField R) := Nat.card_eq_fintype_card
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [hcard]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ h1
  · have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := by
      have : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
      exact Nat.card_eq_zero_of_infinite
    rw [hzero]
    have hfun : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h1]
    rw [hfun]
    exact ArithmeticFunction.isMultiplicative_one

private lemma isMultiplicative_LFunction (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun _ =>
    isMultiplicative_localEulerFactor _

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
      have hpdvd_int : (p : ℤ) ∣ (m : ℤ) := ⟨r, by linarith⟩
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

private lemma hecke_eigen_coeff {N p : ℕ} [NeZero N] (hp : p.Prime)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (lam : ℂ)
    (heig : ∀ τ : ℍ,
      (if p ∣ N then 0 else (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        lam * f τ)
    (n : ℕ) :
    let c : ℕ → ℂ := fun k => (qExpansion 1 f).coeff k
    c (p * n) + (if ¬ p ∣ N ∧ p ∣ n then (p : ℂ) * c (n / p) else 0) = lam * c n := by
  intro c
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 N] at h
  have hhas : ∀ τ : ℍ,
      HasSum
        (fun k : ℕ =>
          (c (p * k) + (if ¬ p ∣ N ∧ p ∣ k then (p : ℂ) * c (k / p) else 0)) •
            (Function.Periodic.qParam (1 : ℝ) τ) ^ k)
        ((lam • f) τ) := by
    intro τ
    have h := hasSum_hecke_qExpansion hp f τ
    rw [heig τ] at h
    exact h
  have huniq := ModularFormClass.qExpansion_coeff_unique (f := lam • f) hh hΓ hhas n
  have hsmul : (qExpansion 1 (lam • f)).coeff n = lam * c n := by
    rw [ModularForm.qExpansion_smul hh hΓ lam f]
    simp [c]
  exact huniq.trans hsmul

private lemma eigenform_coeff_one_ne_zero {N : ℕ} [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (hf : f ≠ 0) (lam : ℕ → ℂ)
    (heig : ∀ p : ℕ, p.Prime → ∀ τ : ℍ,
      (if p ∣ N then 0 else (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        lam p * f τ) :
    (qExpansion 1 f).coeff 1 ≠ 0 := by
  intro hc1
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 N] at h
  have hc0 : (qExpansion 1 f).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f hh hΓ
  have hall : ∀ n : ℕ, (qExpansion 1 f).coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | m
      · exact hc0
      · exact hc1
      · have hne1 : m + 2 ≠ 1 := by omega
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        obtain ⟨k, hk⟩ := hpdvd
        have hk_lt : k < m + 2 := by
          have hp2 : 2 ≤ p := hp.two_le
          have hk_pos : 0 < k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            rw [hk0', mul_zero] at hk
            omega
          nlinarith
        have hrec := hecke_eigen_coeff hp f (lam p) (heig p hp) k
        dsimp only at hrec
        have hk_zero : (qExpansion 1 f).coeff k = 0 := ih k hk_lt
        have hkdiv_zero : (qExpansion 1 f).coeff (k / p) = 0 :=
          ih (k / p) (lt_of_le_of_lt (Nat.div_le_self k p) hk_lt)
        rw [hk_zero, mul_zero, hkdiv_zero, mul_zero, ite_self, add_zero] at hrec
        rwa [hk]
  have hq0 : qExpansion 1 (ModularFormClass.modularForm f) = 0 := by
    ext n
    simpa using hall n
  have hmod0 : ModularFormClass.modularForm f = 0 :=
    (ModularForm.qExpansion_eq_zero_iff hh hΓ (ModularFormClass.modularForm f)).mp hq0
  apply hf
  ext z
  exact DFunLike.congr_fun hmod0 z

private lemma normalized_eigenform_properties {N : ℕ} [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (hf : f ≠ 0) (lam : ℕ → ℂ)
    (heig : ∀ p : ℕ, p.Prime → ∀ τ : ℍ,
      (if p ∣ N then 0 else (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        lam p * f τ) :
    ∃ g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
      let c : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
      c 1 = 1 ∧
      (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ,
        c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (if p ∣ N then (0 : ℂ) else p) * c (p ^ k)) ∧
      (∀ p : ℕ, p.Prime → c p = lam p) := by
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 N] at h
  have hc1_ne : (qExpansion 1 f).coeff 1 ≠ 0 := eigenform_coeff_one_ne_zero f hf lam heig
  let α : ℂ := ((qExpansion 1 f).coeff 1)⁻¹
  let g : CuspForm Γ 2 := α • f
  let c : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
  have hcoeff_g : ∀ n : ℕ, c n = α * (qExpansion 1 f).coeff n := by
    intro n
    change (qExpansion 1 (α • f)).coeff n = α * (qExpansion 1 f).coeff n
    rw [ModularForm.qExpansion_smul hh hΓ α f]
    simp
  have hc0 : c 0 = 0 := CuspFormClass.qExpansion_coeff_zero g hh hΓ
  have hc1 : c 1 = 1 := by
    rw [hcoeff_g 1]
    exact inv_mul_cancel₀ hc1_ne
  have hrec : ∀ (p : ℕ), p.Prime → ∀ n : ℕ,
      c (p * n) + (if ¬ p ∣ N ∧ p ∣ n then (p : ℂ) * c (n / p) else 0) = lam p * c n := by
    intro p hp n
    have h := hecke_eigen_coeff hp f (lam p) (heig p hp) n
    dsimp only at h
    rw [hcoeff_g (p * n), hcoeff_g n]
    have hmul := congrArg (fun z : ℂ => α * z) h
    by_cases hcond : ¬ p ∣ N ∧ p ∣ n
    · rw [if_pos hcond] at hmul ⊢
      rw [hcoeff_g (n / p)]
      linear_combination hmul
    · rw [if_neg hcond, add_zero] at hmul ⊢
      linear_combination hmul
  have hprime : ∀ p : ℕ, p.Prime → c p = lam p := by
    intro p hp
    have h := hrec p hp 1
    have hndvd : ¬ p ∣ 1 := Nat.Prime.not_dvd_one hp
    simp only [mul_one, hndvd, and_false, ↓reduceIte, add_zero, hc1] at h
    exact h
  have hpp : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (if p ∣ N then (0 : ℂ) else p) * c (p ^ k) := by
    intro p hp k
    have h := hrec p hp (p ^ (k + 1))
    have hpow : p * p ^ (k + 1) = p ^ (k + 2) := by
      rw [pow_succ, pow_succ]
      ring
    have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
    have hdiv : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hpow, hdiv, ← hprime p hp] at h
    by_cases hpN : p ∣ N
    · simp only [hpN, not_true_eq_false, false_and, ↓reduceIte, add_zero, zero_mul, sub_zero] at h ⊢
      exact h
    · simp only [hpN, not_false_eq_true, hdvd, and_self, ↓reduceIte] at h ⊢
      linear_combination h
  have hmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro n hcop
      rcases m with _ | _ | m'
      · simp [hc0]
      · simp [hc1]
      · have hne1 : m' + 2 ≠ 1 := by omega
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        obtain ⟨m₁, hm₁⟩ := hpdvd
        have hm₁_lt : m₁ < m' + 2 := by
          have hp2 : 2 ≤ p := hp.two_le
          have hm₁_pos : 0 < m₁ := by
            by_contra h0
            have hm₁0 : m₁ = 0 := by omega
            rw [hm₁0, mul_zero] at hm₁
            omega
          nlinarith
        have hcop_m₁ : m₁.Coprime n := by
          rw [hm₁] at hcop
          exact (Nat.coprime_mul_iff_left.mp hcop).2
        have hcop_p : p.Coprime n := by
          rw [hm₁] at hcop
          exact (Nat.coprime_mul_iff_left.mp hcop).1
        have hp_ndvd_n : ¬ p ∣ n := by
          intro hpn
          have : p ∣ Nat.gcd p n := Nat.dvd_gcd dvd_rfl hpn
          rw [hcop_p.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have h1 := hrec p hp (m₁ * n)
        have h2 := hrec p hp m₁
        have hih1 : c (m₁ * n) = c m₁ * c n := ih m₁ hm₁_lt n hcop_m₁
        rw [hm₁, mul_assoc]
        by_cases hpm₁ : p ∣ m₁
        · obtain ⟨m₂, hm₂⟩ := hpm₁
          have hm₂_lt : m₂ < m' + 2 := by
            have : m₂ ≤ m₁ := by
              rw [hm₂]
              exact Nat.le_mul_of_pos_left m₂ hp.pos
            omega
          have hcop_m₂ : m₂.Coprime n := by
            rw [hm₂] at hcop_m₁
            exact (Nat.coprime_mul_iff_left.mp hcop_m₁).2
          have hih2 : c (m₂ * n) = c m₂ * c n := ih m₂ hm₂_lt n hcop_m₂
          have hdiv1 : m₁ * n / p = m₂ * n := by
            rw [hm₂, mul_assoc, Nat.mul_div_right _ hp.pos]
          have hdiv2 : m₁ / p = m₂ := by
            rw [hm₂, Nat.mul_div_right _ hp.pos]
          have hdvd1 : p ∣ m₁ * n := by rw [hm₂, mul_assoc]; exact dvd_mul_right p (m₂ * n)
          have hdvd2 : p ∣ m₁ := by rw [hm₂]; exact dvd_mul_right p m₂
          by_cases hpN : p ∣ N
          · simp only [hpN, not_true_eq_false, false_and, ↓reduceIte, add_zero] at h1 h2
            rw [h1, hih1, ← mul_assoc, ← h2]
          · simp only [hpN, not_false_eq_true, hdvd1, hdvd2, and_self, ↓reduceIte,
              hdiv1, hdiv2] at h1 h2
            rw [hih1, hih2] at h1
            linear_combination h1 - c n * h2
        · have hndvd1 : ¬ p ∣ m₁ * n := fun h =>
            (hp.dvd_mul.mp h).elim hpm₁ hp_ndvd_n
          simp only [hpm₁, hndvd1, and_false, ↓reduceIte, add_zero] at h1 h2
          rw [h1, hih1, ← mul_assoc, ← h2]
  exact ⟨g, hc1, hmul, hpp, hprime⟩

private lemma coeff_eq_LFunction_prime_pow
    {E : WeierstrassCurve ℚ} {N : ℕ} {c : ℕ → ℂ}
    (hc1 : c 1 = 1)
    (hrec_E : ∀ (v : HeightOneSpectrum (RingOfIntegers ℚ)) (k : ℕ),
      let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) -
          (if ((E.baseChange (v.adicCompletion ℚ)).minimal
                (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)
            then (p : ℤ) else 0) * E.LFunction (p ^ k))
    (hN_bad : ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
        ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ))
    (hrec_c : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      c (p ^ (k + 2)) =
        c p * c (p ^ (k + 1)) - (if p ∣ N then (0 : ℂ) else (p : ℂ)) * c (p ^ k))
    (hprime : ∀ p : ℕ, p.Prime → c p = (E.LFunction p : ℂ))
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    c (p ^ k) = (E.LFunction (p ^ k) : ℂ) := by
  have hE1 : E.LFunction 1 = 1 := (isMultiplicative_LFunction E).map_one
  let p' : Nat.Primes := ⟨p, hp⟩
  let v : HeightOneSpectrum (RingOfIntegers ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm p'
  have hv_card : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    rw [residueField_card_eq_prime v]
    dsimp [v, p']
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).apply_symm_apply p']
  have hv_bad : p ∣ N ↔
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
    simpa [hv_card] using hN_bad v
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [hc1, hE1]
    | 1 => simpa using hprime p hp
    | m + 2 =>
      have hrec_v := hrec_E v m
      dsimp only at hrec_v
      rw [hv_card] at hrec_v
      rw [hrec_c p hp m, hrec_v]
      push_cast
      rw [hprime p hp, ih (m + 1) (by omega), ih m (by omega)]
      have hif : (if p ∣ N then (0 : ℂ) else (p : ℂ)) =
          (if ((E.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)
            then (p : ℂ) else (0 : ℂ)) := by
        by_cases hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)
        · have hndvd : ¬ p ∣ N := by rw [hv_bad]; exact not_not.mpr hgood
          simp [hgood, hndvd]
        · have hdvd : p ∣ N := hv_bad.mpr hgood
          simp [hgood, hdvd]
      rw [hif]

/-- Unified prime-power Hecke recurrence of `WeierstrassCurve.LFunction` for integral short
Weierstrass curves over `ℚ`. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (v : HeightOneSpectrum (RingOfIntegers ℚ)) (k : ℕ),
      let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) -
          (if ((E.baseChange (v.adicCompletion ℚ)).minimal
                (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)
            then (p : ℤ) else 0) * E.LFunction (p ^ k)

/-- Good-prime modularity for semistable integral short Weierstrass curves (Wiles and
Taylor-Wiles): existence of a level `N > 0` supported on the bad primes of `E` and a nonzero
weight-2 cusp form on `Gamma0 N` matching `T_p` eigenvalues `E.LFunction p` at all good primes. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) ∧
      ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N →
          ∀ τ : ℍ,
            (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              (E.LFunction p : ℂ) * f τ

/-- Good-prime modularity for non-semistable integral short Weierstrass curves
(Breuil-Conrad-Diamond-Taylor): existence of a level `N > 0` supported on the bad primes of `E`
and a nonzero weight-2 cusp form on `Gamma0 N` matching `T_p` eigenvalues `E.LFunction p` at all
good primes. -/
def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∃ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) ∧
      ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N →
          ∀ τ : ℍ,
            (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              (E.LFunction p : ℂ) * f τ

/-- Minimal-level local-global compatibility at bad primes (Atkin-Lehner and Carayol): if `N > 0`
is minimal among levels supported on the bad primes of `E` admitting a nonzero weight-2 cusp form
matching `T_p` eigenvalues `E.LFunction p` at all good primes, then every such eigenform also
matches `U_p` eigenvalues `E.LFunction p` at all bad primes `p ∣ N`. -/
def H4 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ N : ℕ, 0 < N →
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) →
      (∀ M : ℕ, 0 < M → M < N →
        (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ M ↔
            ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) →
        ¬ ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
          g ≠ 0 ∧
          ∀ p : ℕ, p.Prime → ¬ p ∣ M →
            ∀ τ : ℍ,
              (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
                ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
                (E.LFunction p : ℂ) * g τ) →
      ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 →
        (∀ p : ℕ, p.Prime → ¬ p ∣ N →
          ∀ τ : ℍ,
            (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              (E.LFunction p : ℂ) * f τ) →
        ∀ p : ℕ, p.Prime → p ∣ N →
          ∀ τ : ℍ,
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              (E.LFunction p : ℂ) * f τ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1.H1 := by
  intro hrec hsemi hadd hbad A B hAB
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  let P : ℕ → Prop := fun N =>
    0 < N ∧
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) ∧
      ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N →
          ∀ τ : ℍ,
            (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              (E.LFunction p : ℂ) * f τ
  have hPex : ∃ N : ℕ, P N := by
    by_cases h : ∃ v : HeightOneSpectrum (RingOfIntegers ℚ),
        ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)
    · exact hadd A B hAB h
    · push Not at h
      exact hsemi A B hAB h
  let N₀ : ℕ := Nat.find hPex
  have hP0 : P N₀ := Nat.find_spec hPex
  obtain ⟨hN₀_pos, hN₀_bad, f₀, hf₀_ne, hf₀_good⟩ := hP0
  have hmin : ∀ M : ℕ, 0 < M → M < N₀ →
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ M ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) →
      ¬ ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
        g ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ M →
          ∀ τ : ℍ,
            (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              (E.LFunction p : ℂ) * g τ := by
    intro M hM hMlt hMbad hg
    exact Nat.find_min hPex hMlt ⟨hM, hMbad, hg⟩
  have hf₀_bad : ∀ p : ℕ, p.Prime → p ∣ N₀ →
      ∀ τ : ℍ,
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f₀ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
          (E.LFunction p : ℂ) * f₀ τ :=
    hbad A B hAB N₀ hN₀_pos hN₀_bad hmin f₀ hf₀_ne hf₀_good
  have hf₀_all : ∀ p : ℕ, p.Prime → ∀ τ : ℍ,
      (if p ∣ N₀ then 0 else (p : ℂ) * f₀ (ofComplex ((p : ℂ) * (τ : ℂ)))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f₀ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        (E.LFunction p : ℂ) * f₀ τ := by
    intro p hp τ
    by_cases hpN : p ∣ N₀
    · simp only [hpN, ↓reduceIte, zero_add]
      exact hf₀_bad p hp hpN τ
    · simp only [hpN, ↓reduceIte]
      exact hf₀_good p hp hpN τ
  have : NeZero N₀ := ⟨hN₀_pos.ne'⟩
  obtain ⟨g, hg1, hgmul, hgpp, hgprime⟩ :=
    normalized_eigenform_properties f₀ hf₀_ne (fun p => (E.LFunction p : ℂ)) hf₀_all
  refine ⟨N₀, hN₀_pos, g, hg1, hgmul, fun p hp k _ => ?_⟩
  exact coeff_eq_LFunction_prime_pow (c := fun n => (qExpansion 1 g).coeff n)
    hg1 (hrec A B hAB) hN₀_bad hgpp hgprime hp k

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1
