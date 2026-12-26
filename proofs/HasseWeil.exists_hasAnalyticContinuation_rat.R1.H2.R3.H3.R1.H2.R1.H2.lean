import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H1.lean#L25-L281

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H2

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

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H2

open NumberField IsDedekindDomain in
open scoped Classical in
theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1.H2 := by
  intro A B _
  dsimp only
  intro N _ hbad f hf
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hEmul : E.LFunction.IsMultiplicative :=
    OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H2.isMultiplicative_LFunction E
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
      by_cases hpN : p ∣ N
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
        rw [OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H2.residueField_card_eq_prime v]
        dsimp [v]
        rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩]
      have hrec_v :=
        OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H2.LFunction_place_pow_rec E v r
      dsimp only at hrec_v
      rw [hv_card] at hrec_v
      have hbad_p : p ∣ N ↔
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
      by_cases hpN : p ∣ N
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
