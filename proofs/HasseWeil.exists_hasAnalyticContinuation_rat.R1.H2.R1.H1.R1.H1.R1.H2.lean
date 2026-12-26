import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proves `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1.H2`:
For any `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` and `IsCoprime W.c₄ W.Δ`, its L-function
`(W.baseChange ℚ).LFunction` is multiplicative and satisfies:
- at good primes `¬ ((p : ℤ) ∣ W.Δ)`: `g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - p * g (p ^ k)`,
- at multiplicative primes `(p : ℤ) ∣ W.Δ`: `g (p ^ (k + 1)) = g p * g (p ^ k)`.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H2

open Polynomial IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

private lemma coeff_invOfUnit_one_sub_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) = 1 := by
  set g := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 - PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    omega

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) =
      (-1 : ℤ) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    rw [ih] at hc
    rw [pow_succ]
    linarith

private lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let φ : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
    let g := PowerSeries.invOfUnit φ 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro φ g
  have hφ : φ = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp only [φ]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have hconst : PowerSeries.constantCoeff φ = 1 := by
    rw [hφ]; simp
  have hmul : φ * g = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit φ 1
  have hX2 : ∀ n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * g) = PowerSeries.coeff n g := by
    intro n
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * g) = 0 := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  have hg1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2_1,
      PowerSeries.coeff_one] at hc
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero, hg0, mul_one] at hc
    omega
  refine ⟨hg0, hg1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2 k,
    PowerSeries.coeff_one] at hc
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hc
  linarith

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma LFunction_isMultiplicative_and_primePow (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative ∧
    ∀ (p' : Nat.Primes) (k : ℕ),
      E.LFunction ((p' : ℕ) ^ k) =
        PowerSeries.coeff k
          ((E.baseChange (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletion ℚ)).localPowerSeries
            (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletionIntegers ℚ)) := by
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let g : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let loc : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    ArithmeticFunction.ofPowerSeries (q v) (g v)
  have hloc_eq : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) = loc v := by
    intro v
    unfold WeierstrassCurve.localEulerFactor
    rw [residueField_card_eq_prime v]
  have hL_eq : E.LFunction = ArithmeticFunction.eulerProduct loc := by
    unfold WeierstrassCurve.LFunction
    congr 1; funext v; exact hloc_eq v
  have hg_const : ∀ v, (g v).constantCoeff = 1 := fun v => by
    dsimp [g, WeierstrassCurve.localPowerSeries]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  have hloc_mult : ∀ v, (loc v).IsMultiplicative := fun v =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow (q v)
      (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow (g v) (hg_const v)
  have hL_mult : E.LFunction.IsMultiplicative := by
    rw [hL_eq]
    exact ArithmeticFunction.isMultiplicative_eulerProduct loc hloc_mult
  have hq_inj : Function.Injective q :=
    Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  have hNorth : Northcott q := by
    refine ⟨fun B => ?_⟩
    exact Set.Finite.preimage hq_inj.injOn (Set.finite_Iic B)
  refine ⟨hL_mult, fun p' k => ?_⟩
  set p : ℕ := p'.1
  have hp : p.Prime := p'.2
  let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p'
  have hqv₀ : q v₀ = p := by
    dsimp [q, v₀]
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const (p ^ k)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp htend
  let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ s₀
  have hs_eq : (∏ v ∈ s, loc v) (p ^ k) = E.LFunction (p ^ k) := by
    rw [hL_eq]
    exact hs₀ s (Finset.subset_insert v₀ s₀)
  rw [← hs_eq]
  have hsplit : ∏ v ∈ s, loc v = loc v₀ * ∏ v ∈ s.erase v₀, loc v := by
    rw [← Finset.mul_prod_erase s loc (Finset.mem_insert_self v₀ s₀)]
  have hother : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ t →
      ∀ m : ℕ, m ∣ p ^ k → (∏ v ∈ t, loc v) m = if m = 1 then 1 else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      intro m _
      simp [ArithmeticFunction.one_apply]
    | insert v t' hvt' ih =>
      intro m hm
      have hv_ne : v ≠ v₀ := fun h => ht (h ▸ Finset.mem_insert_self v t')
      have hqv_ne : q v ≠ p := fun h => hv_ne (hq_inj (h.trans hqv₀.symm))
      have hqv_prime : (q v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
      have hv₀_not' : v₀ ∉ t' := fun h => ht (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hvt', ArithmeticFunction.mul_apply]
      have hterm : ∀ d ∈ m.divisorsAntidiagonal,
          loc v d.1 * (∏ w ∈ t', loc w) d.2 =
            if d = (1, 1) ∧ m = 1 then 1 else 0 := by
        intro d hd
        obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
        have hd2_dvd : d.2 ∣ p ^ k := (Dvd.intro_left d.1 hd_mul).trans hm
        rw [ih hv₀_not' d.2 hd2_dvd]
        by_cases hd2 : d.2 = 1
        · rw [if_pos hd2, mul_one]
          have hd1_eq : d.1 = m := by rw [hd2, mul_one] at hd_mul; exact hd_mul
          by_cases hm1 : m = 1
          · subst hm1
            have hd1 : d.1 = 1 := hd1_eq
            have hd_pair : d = (1, 1) := Prod.ext hd1 hd2
            rw [if_pos ⟨hd_pair, rfl⟩, hd1, ArithmeticFunction.ofPowerSeries_apply_one, hg_const]
          · rw [if_neg (fun h => hm1 h.2)]
            rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt, Function.extend_apply']
            · rfl
            · rintro ⟨j, hj⟩
              have hj0 : j ≠ 0 := by
                intro hj0; subst hj0; rw [pow_zero] at hj; exact hm1 (hd1_eq.symm.trans hj.symm)
              have hqv_dvd_m : q v ∣ m := by
                rw [← hd1_eq, ← hj]
                exact dvd_pow_self (q v) hj0
              have hqv_dvd_pk : q v ∣ p ^ k := hqv_dvd_m.trans hm
              have hqv_dvd_p : q v ∣ p := hqv_prime.dvd_of_dvd_pow hqv_dvd_pk
              exact hqv_ne ((Nat.prime_dvd_prime_iff_eq hqv_prime hp).mp hqv_dvd_p)
        · rw [if_neg hd2, mul_zero, if_neg]
          rintro ⟨rfl, _⟩; exact hd2 rfl
      rw [Finset.sum_congr rfl hterm]
      by_cases hm1 : m = 1
      · subst hm1
        rw [if_pos rfl, Finset.sum_eq_single (1, 1)]
        · simp
        · intro d _ hd1; simp [hd1]
        · intro h; exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one 1, one_ne_zero⟩)).elim
      · rw [if_neg hm1]
        exact Finset.sum_eq_zero fun d _ => by simp [hm1]
  rw [hsplit, ArithmeticFunction.mul_apply]
  rw [Finset.sum_eq_single (p ^ k, 1)]
  · rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) 1 (one_dvd _), if_pos rfl, mul_one]
    dsimp [loc]
    rw [hqv₀, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
  · intro d hd hd_ne
    obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have hd2_dvd : d.2 ∣ p ^ k := Dvd.intro_left d.1 hd_mul
    rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) d.2 hd2_dvd]
    by_cases hd2 : d.2 = 1
    · exfalso
      rw [hd2, mul_one] at hd_mul
      exact hd_ne (Prod.ext hd_mul hd2)
    · rw [if_neg hd2, mul_zero]
  · intro h
    exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩)).elim

private lemma valuation_int_lt_one_iff_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    IsDedekindDomain.HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
        (z : v.adicCompletion ℚ) < 1 ↔
      ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ z := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hcast : (z : K) = algebraMap R K (z : R) := by
    simp [map_intCast]
  rw [hcast, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
  change (z : R) ∈ IsLocalRing.maximalIdeal R ↔ ((p : ℕ) : ℤ) ∣ z
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  let e : R ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  have he : e (z : R) = (z : ℤ_[p]) := by
    simp [e, map_intCast]
  have hunit : IsUnit (z : R) ↔ IsUnit (z : ℤ_[p]) := by
    rw [← he]
    exact ⟨fun h => h.map e.toRingHom, fun h => by simpa using h.map e.symm.toRingHom⟩
  rw [hunit, ← mem_nonunits_iff, PadicInt.mem_nonunits, PadicInt.norm_int_lt_one_iff_dvd]

private lemma valuation_int_eq_one_iff_not_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    IsDedekindDomain.HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
        (z : v.adicCompletion ℚ) = 1 ↔
      ¬ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ z := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  have hle : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (z : K) ≤ 1 := by
    have hcast : (z : K) = algebraMap R K (z : R) := by simp [map_intCast]
    rw [hcast]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  rw [← valuation_int_lt_one_iff_dvd v z]
  constructor
  · intro h; exact not_lt_of_ge h.ge
  · intro h; exact le_antisymm hle (not_lt.mp h)

private lemma baseChange_int_eq (W : WeierstrassCurve ℤ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (W.baseChange ℚ).baseChange (v.adicCompletion ℚ) =
      (W.baseChange (v.adicCompletionIntegers ℚ)).baseChange (v.adicCompletion ℚ) := by
  ext <;> simp [WeierstrassCurve.baseChange, map_intCast]

private lemma isIntegral_baseChange_int (W : WeierstrassCurve ℤ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsIntegral (v.adicCompletionIntegers ℚ) :=
  ⟨W.baseChange (v.adicCompletionIntegers ℚ), baseChange_int_eq W v⟩

private lemma minimal_val_Δ_ge_of_isIntegral {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [hW : W.IsIntegral R] :
    IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ ≤
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (W.minimal R).Δ := by
  let C : VariableChange K := (W.exists_isMinimal R).choose
  have hmin : (W.minimal R).IsMinimal R := inferInstance
  have hCinv : (C⁻¹ • W.minimal R).IsIntegral R := by
    change (C⁻¹ • (C • W)).IsIntegral R
    rwa [inv_smul_smul]
  have hmax := hmin.val_Δ_maximal.2 hCinv
  have hle : WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W.minimal R) ≤
      WeierstrassCurve.valuation_Δ_aux R (W.minimal R) := by
    by_contra hlt
    have hgt : WeierstrassCurve.valuation_Δ_aux R (W.minimal R) <
        WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W.minimal R) := not_le.mp hlt
    have h1 := hmax (by simpa using hgt.le)
    exact not_le_of_gt hgt (by simpa using h1)
  have hEq : C⁻¹ • W.minimal R = W := inv_smul_smul C W
  rw [hEq] at hle
  have h1 := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W
  have h2 := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (W.minimal R)
  change (WeierstrassCurve.valuation_Δ_aux R W).1 ≤ (WeierstrassCurve.valuation_Δ_aux R (W.minimal R)).1 at hle
  rwa [h1, h2] at hle

private lemma baseChange_Δ_eq (W : WeierstrassCurve ℤ) (K : Type*) [Field K] [Algebra ℚ K] :
    ((W.baseChange ℚ).baseChange K).Δ = (W.Δ : K) := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]

private lemma baseChange_c₄_eq (W : WeierstrassCurve ℤ) (K : Type*) [Field K] [Algebra ℚ K] :
    ((W.baseChange ℚ).baseChange K).c₄ = (W.c₄ : K) := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]

private lemma good_reduction_of_not_dvd (W : WeierstrassCurve ℤ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hndvd : ¬ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ W.Δ) :
    (((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let WK := (W.baseChange ℚ).baseChange K
  have : WK.IsIntegral R := isIntegral_baseChange_int W v
  have hge := minimal_val_Δ_ge_of_isIntegral (R := R) WK
  have hval1 : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) WK.Δ = 1 := by
    rw [baseChange_Δ_eq]
    exact (valuation_int_eq_one_iff_not_dvd v W.Δ).mpr hndvd
  have hle1 : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (WK.minimal R).Δ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_Δ_eq R (WK.minimal R)]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  refine ⟨le_antisymm hle1 (hval1 ▸ hge)⟩

private lemma mult_reduction_of_dvd (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hcop : IsCoprime W.c₄ W.Δ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hdvd : ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ W.Δ) :
    (((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction
      (v.adicCompletionIntegers ℚ) := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let p : ℕ := Rat.HeightOneSpectrum.primesEquiv v
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hndvd_c4 : ¬ ((p : ℤ) ∣ W.c₄) := by
    intro hc4
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : (p : ℤ) ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hc4 a) (dvd_mul_of_dvd_right hdvd b)
    have h1' : p ∣ 1 := Int.ofNat_dvd.mp h1
    exact hp.not_dvd_one h1'
  let WK := (W.baseChange ℚ).baseChange K
  have : WK.IsIntegral R := isIntegral_baseChange_int W v
  let C : VariableChange K := (WK.exists_isMinimal R).choose
  let val := IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hΔ_lt : val WK.Δ < 1 := by
    rw [baseChange_Δ_eq]
    exact (valuation_int_lt_one_iff_dvd v W.Δ).mpr hdvd
  have hc4_eq : val WK.c₄ = 1 := by
    rw [baseChange_c₄_eq]
    exact (valuation_int_eq_one_iff_not_dvd v W.c₄).mpr hndvd_c4
  have hΔ_ne : WK.Δ ≠ 0 := by
    rw [baseChange_Δ_eq]
    intro hz
    have hq : (W.Δ : ℚ) = 0 := by
      have h1 : algebraMap ℚ K (W.Δ : ℚ) = 0 := by simpa using hz
      exact (algebraMap ℚ K).injective (by simpa using h1)
    exact hΔ (Int.cast_eq_zero.mp hq)
  have hvalΔ_pos : 0 < val WK.Δ := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff val).mpr hΔ_ne
  have hminΔ : (WK.minimal R).Δ = (↑C.u⁻¹ : K) ^ 12 * WK.Δ :=
    WK.variableChange_Δ C
  have hminc4 : (WK.minimal R).c₄ = (↑C.u⁻¹ : K) ^ 4 * WK.c₄ :=
    WK.variableChange_c₄ C
  have hgeΔ : val WK.Δ ≤ val (WK.minimal R).Δ := minimal_val_Δ_ge_of_isIntegral (R := R) WK
  have hlec4 : val (WK.minimal R).c₄ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_c₄_eq R (WK.minimal R)]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hu_le : val (↑C.u⁻¹ : K) ≤ 1 := by
    by_contra hgt
    have h1 : 1 < val (↑C.u⁻¹ : K) := not_le.mp hgt
    have h4 : (1 : WithZero (Multiplicative ℤ)) < val (↑C.u⁻¹ : K) ^ 4 :=
      one_lt_pow₀ h1 (by norm_num)
    have hvalc4 : val (WK.minimal R).c₄ = val (↑C.u⁻¹ : K) ^ 4 := by
      rw [hminc4, map_mul, map_pow, hc4_eq, mul_one]
    exact not_le_of_gt h4 (hvalc4 ▸ hlec4)
  have hu_ge : 1 ≤ val (↑C.u⁻¹ : K) := by
    by_contra hlt
    have h1 : val (↑C.u⁻¹ : K) < 1 := not_le.mp hlt
    have h12 : val (↑C.u⁻¹ : K) ^ 12 < 1 :=
      pow_lt_one₀ zero_le h1 (by norm_num)
    have hvalΔ : val (WK.minimal R).Δ = val (↑C.u⁻¹ : K) ^ 12 * val WK.Δ := by
      rw [hminΔ, map_mul, map_pow]
    have hstrict : val (WK.minimal R).Δ < val WK.Δ := by
      rw [hvalΔ]
      refine lt_of_le_of_ne ?_ ?_
      · calc val (↑C.u⁻¹ : K) ^ 12 * val WK.Δ ≤ 1 * val WK.Δ := by gcongr
          _ = val WK.Δ := one_mul _
      · intro heq
        exact h12.ne (mul_right_cancel₀ hvalΔ_pos.ne' (by simpa [one_mul] using heq))
    exact not_le_of_gt hstrict hgeΔ
  have hu_eq : val (↑C.u⁻¹ : K) = 1 := le_antisymm hu_le hu_ge
  refine ⟨?_, ?_⟩
  · change val (WK.minimal R).Δ < 1
    rw [hminΔ, map_mul, map_pow, hu_eq, one_pow, one_mul]
    exact hΔ_lt
  · change val (WK.minimal R).c₄ = 1
    rw [hminc4, map_mul, map_pow, hu_eq, one_pow, one_mul]
    exact hc4_eq

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H2 in
open Polynomial IsDedekindDomain NumberField WeierstrassCurve in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro W hΔ hcop
  obtain ⟨hmult, hpow⟩ := LFunction_isMultiplicative_and_primePow (W.baseChange ℚ)
  refine ⟨hmult, ?_, ?_⟩
  · intro p hp hndvd k
    let p' : Nat.Primes := ⟨p, hp⟩
    let v : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p'
    have hv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
      dsimp [v]
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
    have hgood := good_reduction_of_not_dvd W v (hv.symm ▸ hndvd)
    have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p :=
      (residueField_card_eq_prime v).trans hv
    have hp1 : (W.baseChange ℚ).LFunction p =
        (W.baseChange ℚ).LFunction ((p' : ℕ) ^ 1) := by simp [p']
    rw [hp1, show p = (p' : ℕ) from rfl, hpow p' (k + 2), hpow p' 1, hpow p' (k + 1), hpow p' k]
    dsimp only [WeierstrassCurve.localPowerSeries, WeierstrassCurve.localPolynomial]
    rw [if_pos hgood, hcard]
    set a : ℤ := (p : ℤ) + 1 -
      (Nat.card ((((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point : ℤ)
    have hrec := coeff_invOfUnit_quad_rec a (p : ℤ)
    rw [hrec.2.1]
    exact hrec.2.2 k
  · intro p hp hdvd k
    let p' : Nat.Primes := ⟨p, hp⟩
    let v : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p'
    have hv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
      dsimp [v]
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
    have hmult_red := mult_reduction_of_dvd W hΔ hcop v (hv.symm ▸ hdvd)
    have hnot_good := hmult_red.not_hasGoodReduction
    have hp1 : (W.baseChange ℚ).LFunction p =
        (W.baseChange ℚ).LFunction ((p' : ℕ) ^ 1) := by simp [p']
    rw [hp1, show p = (p' : ℕ) from rfl, hpow p' (k + 1), hpow p' 1, hpow p' k]
    dsimp only [WeierstrassCurve.localPowerSeries, WeierstrassCurve.localPolynomial]
    rw [if_neg hnot_good]
    split_ifs with hsplit
    · have hcast : ((1 - X : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_sub_X, coeff_invOfUnit_one_sub_X, coeff_invOfUnit_one_sub_X]
      ring
    · have hcast : ((1 + X : ℤ[X]) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_add_X, coeff_invOfUnit_one_add_X, coeff_invOfUnit_one_add_X]
      rw [pow_one, pow_succ']
