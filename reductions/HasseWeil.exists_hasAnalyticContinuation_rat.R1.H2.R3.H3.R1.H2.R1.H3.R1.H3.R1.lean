import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30380e0dd86a6c936e84e3e18d49b35bc87eed35/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30380e0dd86a6c936e84e3e18d49b35bc87eed35/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H3.R1.lean#L30-L102

/-!
# Localising the conductor and primitivity problem

The Euler factors of a globally minimal integral model give the complete
recurrence, including the primes dividing its discriminant. At those
primes the linear coefficient is either zero or a sign.

H1 detects support at the least level and rules out a nonzero eigenvalue
at a repeated factor. H2 replaces a putative lower eigenform by one with
vanishing eigenvalues at repeated factors. H3 compares the sign factors.
The remaining arithmetic input H4 is the conductor lower bound at
additive primes. Together these recover every coefficient at the lower
level, contradicting minimality.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1

open Polynomial Finset BigOperators NumberField IsDedekindDomain
open scoped Classical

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

private lemma coeff_invOfUnit_one (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) =
      if k = 0 then 1 else 0 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul]
  simp [PowerSeries.coeff_one]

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
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hc
    linarith

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) =
      (-1 : ℤ) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, pow_zero]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hc
    rw [pow_succ']
    linarith

private lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let g := PowerSeries.invOfUnit
      (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro g
  have hp : (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have h0 : (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)).constantCoeff = 1 := by
    rw [hp]; simp
  have hmul : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g = 1 := by
    rw [← hp]
    exact PowerSeries.mul_invOfUnit
      (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) 1 h0
  have hc0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  have hc1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    have hsplit : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g =
        g - PowerSeries.C a * (PowerSeries.X * g) +
          PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * g)) := by ring
    rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one] at hc
    simp only [one_ne_zero, ↓reduceIte, mul_zero, add_zero, hc0, mul_one] at hc
    linarith
  refine ⟨hc0, hc1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  have hsplit : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g =
      g - PowerSeries.C a * (PowerSeries.X * g) +
        PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * g)) := by ring
  rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte] at hc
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

private lemma LFunction_place_pow_eq (E : WeierstrassCurve ℚ)
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    E.LFunction ((Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ))) ^ k) =
      PowerSeries.coeff k
        ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) := by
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
  have hq_inj : Function.Injective q :=
    Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  have hNorth : Northcott q := by
    refine ⟨fun B => ?_⟩
    exact Set.Finite.preimage hq_inj.injOn (Set.finite_Iic B)
  rw [residueField_card_eq_prime v₀]
  set p : ℕ := q v₀
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v₀).2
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
      have hqv_ne : q v ≠ p := fun h => hv_ne (hq_inj h)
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
    rw [ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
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

private lemma LFunction_place_pow_rec (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    let p : ℕ := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
    E.LFunction (p ^ (k + 2)) =
      E.LFunction p * E.LFunction (p ^ (k + 1)) -
        (if ((E.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)
          then (p : ℤ) else 0) * E.LFunction (p ^ k) := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let p : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hval := LFunction_place_pow_eq E v
  have h1 : E.LFunction p = PowerSeries.coeff 1 ((E.baseChange K).localPowerSeries R) := by
    simpa [p, R, K] using hval 1
  change E.LFunction (p ^ (k + 2)) =
    E.LFunction p * E.LFunction (p ^ (k + 1)) -
      (if ((E.baseChange K).minimal R).HasGoodReduction R then (p : ℤ) else 0) *
        E.LFunction (p ^ k)
  rw [hval (k + 2), hval (k + 1), hval k, h1]
  change PowerSeries.coeff (k + 2)
      (PowerSeries.invOfUnit (((E.baseChange K).localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) 1) =
    PowerSeries.coeff 1
      (PowerSeries.invOfUnit (((E.baseChange K).localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) 1) *
    PowerSeries.coeff (k + 1)
      (PowerSeries.invOfUnit (((E.baseChange K).localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) 1) -
    (if ((E.baseChange K).minimal R).HasGoodReduction R then (p : ℤ) else 0) *
    PowerSeries.coeff k
      (PowerSeries.invOfUnit (((E.baseChange K).localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) 1)
  unfold WeierstrassCurve.localPolynomial
  split_ifs with hgood hsplit hmult
  · let W' := (E.baseChange K).minimal R
    let a : ℤ := (p : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have hrec := coeff_invOfUnit_quad_rec a (p : ℤ)
    rw [hrec.2.1, hrec.2.2 k]
  · rw [zero_mul, sub_zero]
    have hcast : ((1 - Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
    rw [hcast, coeff_invOfUnit_one_sub_X, coeff_invOfUnit_one_sub_X, coeff_invOfUnit_one_sub_X,
      mul_one]
  · rw [zero_mul, sub_zero]
    have hcast : ((1 + Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
    rw [hcast, coeff_invOfUnit_one_add_X, coeff_invOfUnit_one_add_X, coeff_invOfUnit_one_add_X]
    ring
  · rw [zero_mul, sub_zero]
    have hcast : ((1 : Polynomial ℤ) : PowerSeries ℤ) = 1 := by simp
    rw [hcast, coeff_invOfUnit_one, coeff_invOfUnit_one, coeff_invOfUnit_one]
    simp


open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing IsLocalRing
open IsDedekindDomain.HeightOneSpectrum
open scoped Classical

private lemma globalMinimal_goodReduction_iff (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ))
    (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    let K := v.adicCompletion ℚ
    let R := v.adicCompletionIntegers ℚ
    let Wmin := ((W.baseChange ℚ).baseChange K).minimal R
    let p : ℕ := Nat.card (IsLocalRing.ResidueField R)
    Wmin.HasGoodReduction R ↔ ¬ ((p : ℤ) ∣ W.Δ) := by
  intro K R Wmin p
  let WK : WeierstrassCurve K := (W.baseChange ℚ).baseChange K
  have hWK_min : WK.IsMinimal R := hmin v
  have hWmin_min : Wmin.IsMinimal R := inferInstance
  let C : VariableChange K := (WK.exists_isMinimal R).choose
  have hCW : C • WK = Wmin := rfl
  have hWK_Δ : WK.Δ = algebraMap R K (W.Δ : R) := by
    simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hval_Δ_eq : valuation K (IsDiscreteValuationRing.maximalIdeal R) Wmin.Δ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ := by
    have hle1 : valuation_Δ_aux R Wmin ≤ valuation_Δ_aux R WK := by
      by_cases h : valuation_Δ_aux R WK ≤ valuation_Δ_aux R Wmin
      · simpa only [one_smul, hCW] using
          hWK_min.val_Δ_maximal.2 (show (C • WK).IsIntegral R by rw [hCW]; infer_instance)
            (by simpa only [one_smul, hCW] using h)
      · exact le_of_not_ge h
    have hle2 : valuation_Δ_aux R WK ≤ valuation_Δ_aux R Wmin := by
      have hCinv : C⁻¹ • Wmin = WK := by rw [← hCW, inv_smul_smul]
      by_cases h : valuation_Δ_aux R Wmin ≤ valuation_Δ_aux R WK
      · simpa only [one_smul, hCinv] using
          hWmin_min.val_Δ_maximal.2 (show (C⁻¹ • Wmin).IsIntegral R by rw [hCinv]; infer_instance)
            (by simpa only [one_smul, hCinv] using h)
      · exact le_of_not_ge h
    have heq_aux : (valuation_Δ_aux R Wmin : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R WK : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm hle1 hle2)
    rwa [valuation_Δ_aux_eq_of_isIntegral R Wmin, valuation_Δ_aux_eq_of_isIntegral R WK] at heq_aux
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (q : ℕ).Prime := ⟨q.2⟩
  let e₁ : R ≃+* ℤ_[q] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField R ≃+* ZMod q :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  have hp_eq : p = (q : ℕ) := residueField_card_eq_prime v
  have hdvd_iff_lt : ∀ z : ℤ, ((q : ℕ) : ℤ) ∣ z ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (z : R)) < 1 := by
    intro z
    rw [valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) (z : R)]
    change ((q : ℕ) : ℤ) ∣ z ↔ (z : R) ∈ IsLocalRing.maximalIdeal R
    rw [← IsLocalRing.residue_eq_zero_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd z q]
    constructor
    · intro hz
      apply e.injective
      simpa using hz
    · intro hres
      have h0 : e (IsLocalRing.residue R (z : R)) = 0 := by rw [hres, map_zero]
      simpa using h0
  rw [hp_eq, hasGoodReduction_iff, hval_Δ_eq, hWK_Δ, hdvd_iff_lt W.Δ]
  constructor
  · intro hg hlt; exact hlt.ne hg.2
  · intro hnotlt
    exact ⟨hWmin_min, le_antisymm (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R))
      (le_of_not_gt hnotlt)⟩


private lemma bad_coeff (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hm : ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ))
    (p : ℕ) (hp : p.Prime) (hd : (p : ℤ) ∣ W.Δ) :
    (W.baseChange ℚ).LFunction p = 0 ∨ ((W.baseChange ℚ).LFunction p)^2 = 1 := by
  let E := W.baseChange ℚ
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  have hcard : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [residueField_card_eq_prime v]
    dsimp [v]
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩]
  have he := globalMinimal_goodReduction_iff W hΔ hm v
  dsimp only at he
  rw [hcard] at he
  have hbad : ¬ ((E.baseChange K).minimal R).HasGoodReduction R :=
    fun h => (he.mp h) hd
  have h := LFunction_place_pow_eq E v 1
  rw [pow_one, hcard] at h
  change E.LFunction p = 0 ∨ (E.LFunction p)^2 = 1
  rw [h]
  change PowerSeries.coeff 1
      (PowerSeries.invOfUnit (((E.baseChange K).localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) 1) =
    0 ∨ (PowerSeries.coeff 1
      (PowerSeries.invOfUnit (((E.baseChange K).localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) 1))^2 = 1
  unfold WeierstrassCurve.localPolynomial
  rw [if_neg hbad]
  split_ifs
  · right
    have hcast : ((1 - Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
    rw [hcast, coeff_invOfUnit_one_sub_X, one_pow]
  · right
    have hcast : ((1 + Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
    rw [hcast, coeff_invOfUnit_one_add_X]
    norm_num
  · left
    have hcast : ((1 : Polynomial ℤ) : PowerSeries ℤ) = 1 := by simp
    rw [hcast, coeff_invOfUnit_one]
    simp

private lemma curve_euler (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hm : ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ))
    (N : ℕ) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hf : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = ((W.baseChange ℚ).LFunction n : ℂ)) :
    let a := fun n => (qExpansion 1 f).coeff n
    a 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p * n) + (if (p : ℤ) ∣ W.Δ then 0 else if p ∣ n then (p : ℂ) * a (n / p) else 0) =
        a p * a n := by
  dsimp only
  let E := W.baseChange ℚ
  have hbad (v : HeightOneSpectrum (𝓞 ℚ)) :
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℤ) ∣ W.Δ ↔
        ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
          (v.adicCompletionIntegers ℚ) := by
    have hg := globalMinimal_goodReduction_iff W hΔ hm v
    dsimp only at hg
    rw [hg, not_not]
  have hEmul : E.LFunction.IsMultiplicative :=
    isMultiplicative_LFunction E
  refine ⟨?_, ?_⟩
  · rw [hf 1 le_rfl, hEmul.map_one]
    simp
  · intro p hp n hn
    have hpn_pos : 1 ≤ p * n := Nat.mul_pos hp.pos hn
    rw [hf (p * n) hpn_pos, hf p hp.one_le, hf n hn]
    let k : ℕ := n.factorization p
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m : ℕ := n / p ^ k
    have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpk_dvd) (pow_pos hp.pos k)
    have hp_ndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
    have hcop_pm : p.Coprime m := hp.coprime_iff_not_dvd.mpr hp_ndvd_m
    have hcop_pow : ∀ j : ℕ, (p ^ j).Coprime m := fun j => hcop_pm.pow_left j
    have hpn_eq : p * n = p ^ (k + 1) * m := by
      rw [hn_eq, pow_succ']
      ring
    cases hk : k with
    | zero =>
      rw [hk] at hn_eq hpn_eq
      have hndvd_n : ¬ p ∣ n := by
        simpa [hn_eq] using hp_ndvd_m
      have hm_eq : n = m := by simpa using hn_eq
      have hLpn : E.LFunction (p * n) = E.LFunction p * E.LFunction n := by
        rw [hm_eq]
        exact hEmul.map_mul_of_coprime hcop_pm
      by_cases hpN : (p : ℤ) ∣ W.Δ
      · rw [if_pos hpN, add_zero]
        exact_mod_cast hLpn
      · rw [if_neg hpN, if_neg hndvd_n, add_zero]
        exact_mod_cast hLpn
    | succ r =>
      rw [hk] at hn_eq hpn_eq
      have hpdvd_n : p ∣ n := by
        rw [hn_eq, pow_succ', mul_assoc]
        exact dvd_mul_right p (p ^ r * m)
      have hndiv_eq : n / p = p ^ r * m := by
        rw [hn_eq, pow_succ', mul_assoc, Nat.mul_div_right _ hp.pos]
      have hndiv_pos : 1 ≤ n / p := by
        rw [hndiv_eq]
        exact Nat.mul_pos (pow_pos hp.pos r) hm_pos
      let v : HeightOneSpectrum (𝓞 ℚ) :=
        (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
      have hv_card : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
        rw [residueField_card_eq_prime v]
        dsimp [v]
        rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩]
      have hrec_v :=
        LFunction_place_pow_rec E v r
      dsimp only at hrec_v
      rw [hv_card] at hrec_v
      have hbad_p : (p : ℤ) ∣ W.Δ ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
        simpa [hv_card] using hbad v
      have hLpn : E.LFunction (p * n) = E.LFunction (p ^ (r + 2)) * E.LFunction m := by
        rw [hpn_eq]
        exact hEmul.map_mul_of_coprime (hcop_pow (r + 2))
      have hLn : E.LFunction n = E.LFunction (p ^ (r + 1)) * E.LFunction m := by
        rw [hn_eq]
        exact hEmul.map_mul_of_coprime (hcop_pow (r + 1))
      have hLdiv : E.LFunction (n / p) = E.LFunction (p ^ r) * E.LFunction m := by
        rw [hndiv_eq]
        exact hEmul.map_mul_of_coprime (hcop_pow r)
      by_cases hpN : (p : ℤ) ∣ W.Δ
      · have hngood : ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) :=
          hbad_p.mp hpN
        simp only [hngood, ↓reduceIte, zero_mul, sub_zero] at hrec_v
        rw [if_pos hpN, add_zero]
        have hEq : E.LFunction (p * n) = E.LFunction p * E.LFunction n := by
          rw [hLpn, hLn, hrec_v]; ring
        exact_mod_cast hEq
      · have hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) :=
          not_not.mp (mt hbad_p.mpr hpN)
        simp only [hgood, ↓reduceIte] at hrec_v
        rw [if_neg hpN, if_pos hpdvd_n, hf (n / p) hndiv_pos]
        have hEq : E.LFunction (p * n) + (p : ℤ) * E.LFunction (n / p) =
            E.LFunction p * E.LFunction n := by
          rw [hLpn, hLn, hLdiv, hrec_v]; ring
        exact_mod_cast hEq

-- On indices coprime to M it suffices to compare the two recurrences at primes
-- outside M, including the condition that switches off the second term.
private lemma sup_coprime_induction (N D M : ℕ) (a b : ℕ → ℂ)
    (ha : a 1 = 1) (hb : b 1 = 1)
    (ra : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ)*a (n/q) else 0) = a q * a n)
    (rb : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ D then 0 else if q ∣ n then (q : ℂ)*b (n/q) else 0) = b q * b n)
    (he : ∀ q : ℕ, q.Prime → ¬ q ∣ M → a q = b q ∧ (q ∣ N ↔ q ∣ D)) :
    ∀ n : ℕ, 0 < n → n.Coprime M → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hcop
    by_cases h1 : n = 1
    · subst n
      exact ha.trans hb.symm
    obtain ⟨q, hq, k, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hk : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    have hlt : k < q*k := lt_mul_of_one_lt_left hk hq.one_lt
    obtain ⟨hqM, hkM⟩ := Nat.coprime_mul_iff_left.mp hcop
    obtain ⟨heq, hdvd⟩ := he q hq (hq.coprime_iff_not_dvd.mp hqM)
    have hA := ra q hq k hk
    have hB := rb q hq k hk
    simp only [heq, ih k hlt hk hkM, hdvd] at hA
    by_cases hqk : q ∣ k
    · have he' := ih (k/q) ((Nat.div_le_self k q).trans_lt hlt)
        (Nat.div_pos (Nat.le_of_dvd hk hqk) hq.pos)
        (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hqk) hkM)
      simp only [if_pos hqk, he'] at hA hB
      exact add_right_cancel (hA.trans hB.symm)
    · simp only [if_neg hqk] at hA hB
      exact add_right_cancel (hA.trans hB.symm)

lemma sup_seq (N : ℕ) (a b : ℕ → ℂ) (ha : a 1 = 1) (hb : b 1 = 1)
    (ra : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ)*a (n/q) else 0) = a q * a n)
    (rb : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ)*b (n/q) else 0) = b q * b n)
    (he : ∀ q : ℕ, q.Prime → a q = b q) :
    ∀ n : ℕ, 0 < n → a n = b n := by
  intro n hn
  exact sup_coprime_induction N N 1 a b ha hb ra rb
    (fun q hq _ => ⟨he q hq, Iff.rfl⟩) n hn (Nat.coprime_one_right n)

open Matrix.SpecialLinearGroup

/-- An individual Euler recurrence detects whether the prime divides the least
level. At primes dividing the level more than once the eigenvalue vanishes. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
    let a : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
    a 1 = 1 →
    (∀ M : ℕ, 0 < M → M < N →
      ¬ ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
        ∀ n : ℕ, 0 < n → (qExpansion 1 g).coeff n = a n) →
    ∀ p : ℕ, p.Prime → ∀ δ : ℤ,
    (∀ n : ℕ, 0 < n →
      a (p * n) + (if (p : ℤ) ∣ δ then 0 else if p ∣ n then (p : ℂ) * a (n / p) else 0) =
        a p * a n) →
    (p ∣ N ↔ (p : ℤ) ∣ δ) ∧ (a p ≠ 0 → ¬ p^2 ∣ N)

/-- At a divisor of the original level one can keep every good eigenvalue
and arrange zero eigenvalues at repeated prime factors. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
    let a : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
    a 1 = 1 →
    (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ) * a (n/q) else 0) =
        a q * a n) →
    ∃ D : ℕ, 0 < D ∧ D ∣ N ∧ ∃ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
      let b : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
      b 1 = 1 ∧
      (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
        b (q*n) + (if q ∣ D then 0 else if q ∣ n then (q : ℂ) * b (n/q) else 0) =
          b q * b n) ∧
      (∀ q : ℕ, q.Prime → ¬ q ∣ N → b q = a q) ∧
      (∀ q : ℕ, q.Prime → q^2 ∣ D → b q = 0)

/-- One-prime rigidity at an exactly dividing prime with sign eigenvalue.
Neither form is assumed to be a newform. -/
def H3 : Prop :=
  ∀ N D : ℕ, 0 < N → 0 < D → D ∣ N →
    ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
      (g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2),
    let a : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
    let b : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
    a 1 = 1 → b 1 = 1 →
    (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ) * a (n/q) else 0) =
        a q * a n) →
    (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ D then 0 else if q ∣ n then (q : ℂ) * b (n/q) else 0) =
        b q * b n) →
    (∀ q : ℕ, q.Prime → ¬ q ∣ N → a q = b q) →
    ∀ p : ℕ, p.Prime → p ∣ N → ¬ p^2 ∣ N → (a p)^2 = 1 →
      p ∣ D ∧ a p = b p

/-- The conductor lower bound at additive primes. Only agreement outside a finite set
is required. There is no assumption that the level or the eigenform is minimal. -/
def H4 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ)) →
    ∀ D : ℕ, 0 < D → ∀ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
      let b : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
      b 1 = 1 →
      (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
        b (q*n) + (if q ∣ D then 0 else if q ∣ n then (q : ℂ) * b (n/q) else 0) =
          b q * b n) →
      (∃ S : ℕ, 0 < S ∧ ∀ q : ℕ, q.Prime → ¬ q ∣ S → b q = ((W.baseChange ℚ).LFunction q : ℂ)) →
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → (W.baseChange ℚ).LFunction p = 0 → p^2 ∣ D

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1.H3 := by
  intro hs hx hu hc W hΔ hm N hN f hf hmin
  let a : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
  obtain ⟨ha,he⟩ := curve_euler W hΔ hm N f hf
  have hmin' : ∀ M : ℕ, 0 < M → M < N →
      ¬ ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
        ∀ n : ℕ, 0 < n → (qExpansion 1 g).coeff n = a n := by
    rintro M hM hMN ⟨g,hg⟩
    exact hmin M hM hMN ⟨g, fun n hn => (hg n hn).trans (hf n hn)⟩
  have hspec (p : ℕ) (hp : p.Prime) := hs N hN f ha hmin' p hp W.Δ (he p hp)
  have ra : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ) * a (n/q) else 0) =
        a q * a n := by
    intro q hq n hn
    rw [if_congr (hspec q hq).1 rfl rfl]
    exact he q hq n hn
  refine ⟨fun p hp => (hspec p hp).1, ?_⟩
  intro D hD hd hlt u d hu1 hurec heq
  obtain ⟨M,hM,hMD,g,hb,rb,hgood,hzero⟩ := hx D hD u hu1 hurec
  let b : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
  have hMN := hMD.trans hd
  have hmatch (q : ℕ) (hq : q.Prime) (hn : ¬ q ∣ N) : a q = b q :=
    (hf q hq.one_le).trans ((heq q hq hn).symm.trans
      (hgood q hq (fun h => hn (h.trans hd))).symm)
  have hadd := hc W hΔ hm M hM g hb rb
    ⟨N,hN,fun q hq hn => (hmatch q hq hn).symm.trans (hf q hq.one_le)⟩
  have hall (p : ℕ) (hp : p.Prime) : a p = b p ∧ (p ∣ N ↔ p ∣ M) := by
    by_cases hd' : p ∣ N
    · have hbad := (hspec p hp).1.mp hd'
      have hfac : a p = ((W.baseChange ℚ).LFunction p : ℂ) := hf p hp.one_le
      rcases bad_coeff W hΔ hm p hp hbad with hz | hs'
      · have sq := hadd p hp hbad hz
        have hz' : b p = 0 := hzero p hp sq
        refine ⟨?_, iff_of_true hd' ((dvd_pow_self p (by decide : 2 ≠ 0)).trans sq)⟩
        rw [hfac,hz,hz',Int.cast_zero]
      · have hs'' : (a p)^2 = 1 := by rw [hfac]; exact_mod_cast hs'
        have hn : a p ≠ 0 := fun z => by rw [z,zero_pow (by decide : 2 ≠ 0)] at hs''; exact zero_ne_one hs''
        obtain ⟨hm',eq⟩ := hu N M hN hM hMN f g ha hb ra rb hmatch p hp hd' ((hspec p hp).2 hn) hs''
        exact ⟨eq, iff_of_true hd' hm'⟩
    · exact ⟨hmatch p hp hd', iff_of_false hd' (fun h => hd' (h.trans hMN))⟩
  have rb' : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ) * b (n/q) else 0) =
        b q * b n := by
    intro q hq n hn
    rw [if_congr (hall q hq).2 rfl rfl]
    exact rb q hq n hn
  have heq' := sup_seq N a b ha hb ra rb' (fun p hp => (hall p hp).1)
  exact hmin' M hM ((Nat.le_of_dvd hD hMD).trans_lt hlt) ⟨g,fun n hn => (heq' n hn).symm⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1
