import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a51dc7e914b5c91bcc0620e29da9bfbf8e5780a3/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H2.R1.H3.lean

/-!
# Injective specialisation at all sufficiently large primes

The finite subgroup has coordinates integral away from a finite set.
Specialise the chord identities to obtain the group homomorphism. A
local residue map intertwines the given arithmetic Frobenius with the
power map. Finally compare the point count with the Euler coefficient.
-/

namespace GoodPrimePointCount

open IsDedekindDomain NumberField WeierstrassCurve IsDiscreteValuationRing IsLocalRing
open IsDedekindDomain.HeightOneSpectrum Polynomial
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

private lemma coeff_one_invOfUnit_quad (a q : ℤ) :
    (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1).coeff 1 = a := by
  set P : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
  have h0 : P.constantCoeff = 1 := by simp [P]
  have hmul : P * PowerSeries.invOfUnit P 1 = 1 := PowerSeries.mul_invOfUnit P 1 h0
  have hc0 : (PowerSeries.invOfUnit P 1).coeff 0 = 1 := by
    have := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, h0, one_mul] at this
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using this
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one] at hc1
  simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte] at hc1
  have hP0 : P.coeff 0 = 1 := by simp [P]
  have hP1 : P.coeff 1 = -a := by
    simp only [P, Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_one, one_ne_zero, ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    norm_num
  rw [hP0, hP1, hc0] at hc1
  linarith

private lemma eval_LFunction_at_prime (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime)
    (v₀ : HeightOneSpectrum (RingOfIntegers ℚ))
    (hv₀ : Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ)) = p) :
    E.LFunction p =
      (E.baseChange (v₀.adicCompletion ℚ)).localEulerFactor (v₀.adicCompletionIntegers ℚ) p := by
  let F : HeightOneSpectrum (RingOfIntegers ℚ) → ArithmeticFunction ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  have hF1 : ∀ v, F v 1 = 1 := fun v => by
    unfold F WeierstrassCurve.localEulerFactor
    rw [ArithmeticFunction.ofPowerSeries_apply_one, localPowerSeries_constantCoeff]
  have hF_of_gt : ∀ (n : ℕ) (v : HeightOneSpectrum (RingOfIntegers ℚ)),
      n < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) →
      F v n = (1 : ArithmeticFunction ℤ) n := by
    intro n v hlt
    rcases n with _ | _ | m
    · simp
    · simpa using hF1 v
    · have hq1 : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := by omega
      unfold F WeierstrassCurve.localEulerFactor
      rw [ArithmeticFunction.ofPowerSeries_apply hq1, Function.extend_apply', Pi.zero_apply,
        ArithmeticFunction.one_apply_ne (by omega)]
      rintro ⟨k, hk⟩
      rcases k with _ | k
      · simp at hk
      · have hle : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≤
            Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ (k + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero k) _
        omega
  have htend : ∀ n : ℕ, ∀ᶠ v in Filter.cofinite, F v n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    rw [Filter.eventually_cofinite]
    have hfin : {v : HeightOneSpectrum (RingOfIntegers ℚ) |
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≤ n}.Finite := by
      have hsub : {v : HeightOneSpectrum (RingOfIntegers ℚ) |
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≤ n} ⊆
          (fun v : HeightOneSpectrum (RingOfIntegers ℚ) =>
            Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) ⁻¹' Set.Iic n :=
        fun _ hv => hv
      refine (Set.Finite.preimage ?_ (Set.finite_Iic n)).subset hsub
      intro v₁ _ v₂ _ h
      dsimp only at h
      rw [residueField_card_eq_prime v₁, residueField_card_eq_prime v₂] at h
      exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
    refine hfin.subset fun v hv => ?_
    by_contra hnot
    simp only [Set.mem_setOf_eq, not_le] at hnot
    exact hv (hF_of_gt n v hnot)
  have hprod_ev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo F htend p
  rw [Filter.eventually_atTop] at hprod_ev
  obtain ⟨t, ht⟩ := hprod_ev
  let s : Finset (HeightOneSpectrum (RingOfIntegers ℚ)) := insert v₀ t
  have hs_eq : (∏ v ∈ s, F v) p = ArithmeticFunction.eulerProduct F p :=
    ht s (Finset.subset_insert v₀ t)
  change ArithmeticFunction.eulerProduct F p = F v₀ p
  rw [← hs_eq]
  have hne_zero : ∀ v : HeightOneSpectrum (RingOfIntegers ℚ), v ≠ v₀ → F v p = 0 := by
    intro v hv
    have hq_prime : (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime := by
      rw [residueField_card_eq_prime v]; exact (Rat.HeightOneSpectrum.primesEquiv v).2
    have hq_ne : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ p := by
      intro heq; apply hv
      apply Rat.HeightOneSpectrum.primesEquiv.injective; apply Subtype.ext
      rw [← residueField_card_eq_prime v, heq, ← hv₀, residueField_card_eq_prime v₀]
    unfold F WeierstrassCurve.localEulerFactor
    rw [ArithmeticFunction.ofPowerSeries_apply hq_prime.one_lt, Function.extend_apply', Pi.zero_apply]
    rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp at hk; exact hp.ne_one hk.symm
    · simp at hk; exact hq_ne hk
    · have hge : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ 2 ≤ p := by
        rw [← hk]
        exact Nat.pow_le_pow_right hq_prime.pos (by omega)
      have hdvd : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ p := by
        rw [← hk]; exact dvd_pow_self _ (by omega)
      exact hq_ne ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hdvd)
  have hmul_prime : ∀ g h : ArithmeticFunction ℤ, (g * h) p = g 1 * h p + g p * h 1 := by
    intro g h
    have hdiv : Nat.divisorsAntidiagonal p = {(1, p), (p, 1)} := by
      ext ⟨a, b⟩
      simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, hp.ne_zero, and_true]
      constructor
      · rintro ⟨hab, _⟩
        have ha : a ∣ p := ⟨b, hab.symm⟩
        rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl
        · left; exact ⟨rfl, by simpa using hab⟩
        · right; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hab)⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hp.ne_zero]
    rw [ArithmeticFunction.mul_apply, hdiv,
      Finset.sum_pair (by intro hEq; exact hp.ne_one (Prod.mk.inj hEq).1.symm)]
  have hrest : ∀ u : Finset (HeightOneSpectrum (RingOfIntegers ℚ)),
      v₀ ∉ u → (∏ v ∈ u, F v) 1 = 1 ∧ (∏ v ∈ u, F v) p = 0 := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _
      simp [ArithmeticFunction.one_apply_ne hp.ne_one]
    | insert a u ha ih =>
      intro hv0
      have hav0 : a ≠ v₀ := fun h => hv0 (h ▸ Finset.mem_insert_self a u)
      have hv0u : v₀ ∉ u := fun h => hv0 (Finset.mem_insert_of_mem h)
      obtain ⟨ih1, ihp⟩ := ih hv0u
      rw [Finset.prod_insert ha]
      refine ⟨?_, ?_⟩
      · rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
          hF1 a, ih1, one_mul]
      · rw [hmul_prime, hF1 a, ihp, hne_zero a hav0, ih1]
        ring
  have hs_split : s = insert v₀ (s.erase v₀) := (Finset.insert_erase (Finset.mem_insert_self v₀ t)).symm
  rw [hs_split, Finset.prod_insert (Finset.notMem_erase v₀ s), hmul_prime]
  obtain ⟨h1, hp0⟩ := hrest (s.erase v₀) (Finset.notMem_erase v₀ s)
  rw [h1, hp0, hF1 v₀]
  ring

private lemma card_point_map_equiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  have hinj : Function.Injective e.toRingHom := e.injective
  refine Nat.card_congr
    { toFun := fun P =>
        match P with
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) (by
            rw [← W.toAffine.map_nonsingular hinj]
            simpa using h)
      invFun := fun P =>
        match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y) ((W.toAffine.map_nonsingular hinj x y).mpr h)
      left_inv := fun P => by cases P <;> simp
      right_inv := fun P => by cases P <;> simp }

private lemma equation_fwd {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x y : F) (h : (C • W).toAffine.Equation x y) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
  rw [WeierstrassCurve.Affine.equation_iff'] at h ⊢
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val] at h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hmul : (C.u : F) ^ 6 *
      (y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
        (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
          (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
            3 * C.r ^ 2 - 2 * C.s * C.t) * x +
          (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
            C.t ^ 2 - C.r * C.t * W.a₁))) = 0 := by
    rw [h, mul_zero]
  rw [← hmul]
  field_simp [hu]
  ring

private lemma card_point_variableChange_of_isElliptic {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  haveI : (C • W).IsElliptic := inferInstance
  have heq_bwd : ∀ x y : F, W.toAffine.Equation x y →
      (C • W).toAffine.Equation (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r))
        (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
    intro x y h
    have hinv := equation_fwd (C • W) C⁻¹ x y (by rwa [inv_smul_smul])
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    convert hinv using 1 <;>
    · simp only [WeierstrassCurve.VariableChange.inv_def, Units.val_inv_eq_inv_val]
      field_simp [hu]
      ring
  refine Nat.card_congr
    { toFun := fun P =>
        match P with
        | .zero => .zero
        | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
            ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
            (W.toAffine.equation_iff_nonsingular.mp
              (equation_fwd W C x y ((C • W).toAffine.equation_iff_nonsingular.mpr h)))
      invFun := fun P =>
        match P with
        | .zero => .zero
        | .some x y h => .some (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r))
            (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t))
            ((C • W).toAffine.equation_iff_nonsingular.mp
              (heq_bwd x y (W.toAffine.equation_iff_nonsingular.mpr h)))
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, Units.val_inv_eq_inv_val]
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          constructor <;> (field_simp [hu]; ring)
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, Units.val_inv_eq_inv_val]
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          constructor <;> (field_simp [hu]; ring) }

private lemma variableChange_integral_of_integral_val_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (C : VariableChange K)
    [hW : W.IsIntegral R] [hCW : (C • W).IsIntegral R]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) ≤ 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  let val : Valuation K (WithZero (Multiplicative ℤ)) :=
    valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hmem : ∀ a : K, (∃ x : R, algebraMap R K x = a) → val a ≤ 1 := by
    rintro a ⟨x, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) x
  have ha1 : val W.a₁ ≤ 1 := hmem _ ⟨(W.integralModel R).a₁, integralModel_a₁_eq R W⟩
  have ha2 : val W.a₂ ≤ 1 := hmem _ ⟨(W.integralModel R).a₂, integralModel_a₂_eq R W⟩
  have ha3 : val W.a₃ ≤ 1 := hmem _ ⟨(W.integralModel R).a₃, integralModel_a₃_eq R W⟩
  have ha4 : val W.a₄ ≤ 1 := hmem _ ⟨(W.integralModel R).a₄, integralModel_a₄_eq R W⟩
  have ha6 : val W.a₆ ≤ 1 := hmem _ ⟨(W.integralModel R).a₆, integralModel_a₆_eq R W⟩
  have ha1' : val (C • W).a₁ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₁, integralModel_a₁_eq R (C • W)⟩
  have ha2' : val (C • W).a₂ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₂, integralModel_a₂_eq R (C • W)⟩
  have ha3' : val (C • W).a₃ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₃, integralModel_a₃_eq R (C • W)⟩
  have ha4' : val (C • W).a₄ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₄, integralModel_a₄_eq R (C • W)⟩
  have ha6' : val (C • W).a₆ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₆, integralModel_a₆_eq R (C • W)⟩
  have hmul_le : ∀ n : ℕ, ∀ x : K, val x ≤ 1 → val ((C.u : K) ^ n * x) ≤ 1 := by
    intro n x hx; rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one₀ zero_le' hu) hx
  have heq1 : val (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : (C.u : K) * (C • W).a₁ = W.a₁ + 2 * C.s := by
      simp [WeierstrassCurve.variableChange_a₁, ← mul_assoc]
    rw [← h]; simpa using hmul_le 1 _ ha1'
  have heq2 : val (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h : (C.u : K) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
      simp only [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 2 _ ha2'
  have heq3 : val (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : (C.u : K) ^ 3 * (C • W).a₃ = W.a₃ + C.r * W.a₁ + 2 * C.t := by
      simp only [WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 3 _ ha3'
  have heq4 : val (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
      3 * C.r ^ 2 - 2 * C.s * C.t) ≤ 1 := by
    have h : (C.u : K) ^ 4 * (C • W).a₄ = W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
        (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t := by
      simp only [WeierstrassCurve.variableChange_a₄, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 4 _ ha4'
  have heq6 : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h : (C.u : K) ^ 6 * (C • W).a₆ = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
        C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
      simp only [WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 6 _ ha6'
  have h2le : val (2 : K) ≤ 1 := hmem _ ⟨(2 : R), map_ofNat _ 2⟩
  have h3le : val (3 : K) ≤ 1 := hmem _ ⟨(3 : R), map_ofNat _ 3⟩
  have hadd_lt : ∀ {a b c : K}, val a < val c → val b < val c → val (a + b) < val c :=
    fun {a b _} ha hb => (val.map_add a b).trans_lt (max_lt ha hb)
  have hsub_lt : ∀ {a b c : K}, val a < val c → val b < val c → val (a - b) < val c :=
    fun {a b _} ha hb => (val.map_sub a b).trans_lt (max_lt ha hb)
  have hs_le_r : val C.s > 1 → val C.s ^ 2 ≤ val C.r := by
    intro hs; by_contra hlt; push Not at hlt
    have h1 : val (3 * C.r) < val (C.s ^ 2) := by
      rw [map_mul, map_pow]; exact (mul_le_of_le_one_left zero_le' h3le).trans_lt hlt
    have h2 : val (W.a₂ - C.s * W.a₁) < val (C.s ^ 2) := by
      refine hsub_lt (ha2.trans_lt (by rw [map_pow]; exact one_lt_pow₀ hs (by norm_num))) ?_
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha1).trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans hs) hs)
    have hsum : val (W.a₂ - C.s * W.a₁ + 3 * C.r) < val (-(C.s ^ 2)) := by
      rw [Valuation.map_neg]; exact hadd_lt h2 h1
    have hdom : val (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) = val (C.s ^ 2) := by
      rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_right val hsum, Valuation.map_neg]
    rw [hdom, map_pow] at heq2; exact not_lt_of_ge heq2 (one_lt_pow₀ hs (by norm_num))
  have ht_le_r : val C.t > 1 → val C.t ^ 2 ≤ val C.r ^ 3 := by
    intro ht; by_contra hlt; push Not at hlt
    have hr_lt_t : val C.r < val C.t := by
      by_contra hge; push Not at hge
      have h3 : val C.t ^ 3 ≤ val C.r ^ 3 := pow_le_pow_left' hge 3
      have h23 : val C.t ^ 2 < val C.t ^ 3 := pow_lt_pow_right₀ ht (by norm_num)
      exact not_lt_of_ge (h23.le.trans h3) hlt
    have h_a6 : val W.a₆ < val (C.t ^ 2) := ha6.trans_lt (by rw [map_pow]; exact one_lt_pow₀ ht (by norm_num))
    have h_ra4 : val (C.r * W.a₄) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha4).trans_lt
        (hr_lt_t.trans (lt_mul_of_one_lt_right (zero_lt_one.trans ht) ht))
    have h_r2a2 : val (C.r ^ 2 * W.a₂) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_right zero_le' ha2).trans_lt (pow_lt_pow_left₀ hr_lt_t zero_le' (by norm_num))
    have h_r3 : val (C.r ^ 3) < val (C.t ^ 2) := by rw [map_pow, map_pow]; exact hlt
    have h_ta3 : val (C.t * W.a₃) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha3).trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans ht) ht)
    have h_rta1 : val (C.r * C.t * W.a₁) < val (C.t ^ 2) := by
      rw [map_mul, map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha1).trans_lt (mul_lt_mul_of_pos_right hr_lt_t (zero_lt_one.trans ht))
    have hrest : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < val (-(C.t ^ 2)) := by
      rw [Valuation.map_neg]
      exact hsub_lt (hsub_lt (hadd_lt (hadd_lt (hadd_lt h_a6 h_ra4) h_r2a2) h_r3) h_ta3) h_rta1
    have hrew : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ =
        (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.r * C.t * W.a₁) +
          (-(C.t ^ 2)) := by ring
    rw [hrew, Valuation.map_add_eq_of_lt_right val hrest, Valuation.map_neg, map_pow] at heq6
    exact not_lt_of_ge heq6 (one_lt_pow₀ ht (by norm_num))
  have hr : val C.r ≤ 1 := by
    by_contra hr_gt; push Not at hr_gt
    have hs_sq_le : val C.s ^ 2 ≤ val C.r := by
      by_cases hs : val C.s > 1
      · exact hs_le_r hs
      · push Not at hs; exact (pow_le_one₀ zero_le' hs).trans hr_gt.le
    have ht_sq_le : val C.t ^ 2 ≤ val C.r ^ 3 := by
      by_cases ht : val C.t > 1
      · exact ht_le_r ht
      · push Not at ht; exact (pow_le_one₀ zero_le' ht).trans (one_lt_pow₀ hr_gt (by norm_num)).le
    by_cases h3unit : val (3 : K) = 1
    · have h2lt : val (2 : K) < 1 ∨ val (2 : K) = 1 := lt_or_eq_of_le h2le
      have h_2st : val (2 * C.s * C.t) < val (3 * C.r ^ 2) := by
        rw [map_mul, map_mul, map_mul, map_pow, h3unit, one_mul]
        rcases h2lt with h2l | h2e
        · have hst2 : (val C.s * val C.t) ^ 2 ≤ (val C.r ^ 2) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            calc val C.s ^ 2 * val C.t ^ 2 ≤ val C.r * val C.r ^ 3 := mul_le_mul' hs_sq_le ht_sq_le
              _ = val C.r ^ 4 := by rw [← pow_succ']
          have hst : val C.s * val C.t ≤ val C.r ^ 2 := by
            by_contra hgt; push Not at hgt
            exact not_lt_of_ge hst2 (pow_lt_pow_left₀ hgt zero_le' (by norm_num))
          calc val (2 : K) * val C.s * val C.t = val (2 : K) * (val C.s * val C.t) := mul_assoc _ _ _
            _ ≤ val (2 : K) * val C.r ^ 2 := mul_le_mul_of_nonneg_left hst zero_le'
            _ < 1 * val C.r ^ 2 := mul_lt_mul_of_pos_right h2l (pow_pos (zero_lt_one.trans hr_gt) 2)
            _ = val C.r ^ 2 := one_mul _
        · have hs1 : val C.s ≤ 1 := by
            by_contra hs_gt; push Not at hs_gt
            have h2s : val (2 * C.s) = val C.s := by rw [map_mul, h2e, one_mul]
            have hlt_a1 : val W.a₁ < val (2 * C.s) := by rw [h2s]; exact ha1.trans_lt hs_gt
            have hdom : val (W.a₁ + 2 * C.s) = val (2 * C.s) :=
              Valuation.map_add_eq_of_lt_right val hlt_a1
            rw [hdom, h2s] at heq1; exact not_lt_of_ge heq1 hs_gt
          have hst2 : (val C.s * val C.t) ^ 2 < (val C.r ^ 2) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            calc val C.s ^ 2 * val C.t ^ 2 ≤ 1 * val C.r ^ 3 :=
                  mul_le_mul' (pow_le_one₀ zero_le' hs1) ht_sq_le
              _ = val C.r ^ 3 := one_mul _
              _ < val C.r ^ 4 := pow_lt_pow_right₀ hr_gt (by norm_num)
          have hst : val C.s * val C.t < val C.r ^ 2 := by
            by_contra hge; push Not at hge
            exact not_lt_of_ge (pow_le_pow_left' hge 2) hst2
          rw [h2e, one_mul]; exact hst
      have h3r2 : val (3 * C.r ^ 2) = val C.r ^ 2 := by rw [map_mul, map_pow, h3unit, one_mul]
      have hs_lt_r : val C.s < val C.r := by
        by_contra hge; push Not at hge
        have : val C.r ^ 2 ≤ val C.s ^ 2 := pow_le_pow_left' hge 2
        have hlt : val C.r < val C.r ^ 2 := by
          simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)
        exact not_lt_of_ge (this.trans hs_sq_le) hlt
      have ht_lt_r2 : val C.t < val C.r ^ 2 := by
        by_contra hge; push Not at hge
        have : val C.r ^ 4 ≤ val C.t ^ 2 := by have := pow_le_pow_left' hge 2; rwa [← pow_mul] at this
        have hlt : val C.r ^ 3 < val C.r ^ 4 := pow_lt_pow_right₀ hr_gt (by norm_num)
        exact not_lt_of_ge (this.trans ht_sq_le) hlt
      have hrs_lt_r2 : val (C.r * C.s) < val C.r ^ 2 := by
        rw [map_mul, sq]; exact mul_lt_mul_of_pos_left hs_lt_r (zero_lt_one.trans hr_gt)
      have h_a4 : val W.a₄ < val (3 * C.r ^ 2) := by
        rw [h3r2]; exact ha4.trans_lt (one_lt_pow₀ hr_gt (by norm_num))
      have h_sa3 : val (C.s * W.a₃) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha3).trans_lt
          (hs_lt_r.trans (by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)))
      have h_2ra2 : val (2 * C.r * W.a₂) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha2).trans_lt
          ((mul_le_of_le_one_left zero_le' h2le).trans_lt
            (by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)))
      have h_ta1 : val ((C.t + C.r * C.s) * W.a₁) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha1).trans_lt
          ((val.map_add C.t (C.r * C.s)).trans_lt (max_lt ht_lt_r2 hrs_lt_r2))
      have hrest4 : val (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < val (3 * C.r ^ 2) :=
        hsub_lt (hsub_lt (hadd_lt (hsub_lt h_a4 h_sa3) h_2ra2) h_ta1) h_2st
      have hrew4 : W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t =
          (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) +
            3 * C.r ^ 2 := by ring
      rw [hrew4, Valuation.map_add_eq_of_lt_right val hrest4, h3r2] at heq4
      exact not_lt_of_ge heq4 (one_lt_pow₀ hr_gt (by norm_num))
    · have h3lt : val (3 : K) < 1 := lt_of_le_of_ne h3le h3unit
      have h2unit : val (2 : K) = 1 := by
        refine le_antisymm h2le (le_of_not_gt fun h2lt => ?_)
        have h1lt : val (1 : K) < 1 := by
          have : (1 : K) = 3 - 2 := by norm_num
          rw [this]; exact (val.map_sub (3 : K) (2 : K)).trans_lt (max_lt h3lt h2lt)
        exact h1lt.ne (map_one val)
      have ht_le_r1 : val C.t ≤ val C.r := by
        by_contra ht_gt; push Not at ht_gt
        have h2t : val (2 * C.t) = val C.t := by rw [map_mul, h2unit, one_mul]
        have h_a3 : val W.a₃ < val (2 * C.t) := by rw [h2t]; exact ha3.trans_lt (hr_gt.trans ht_gt)
        have h_ra1 : val (C.r * W.a₁) < val (2 * C.t) := by
          rw [h2t, map_mul]; exact (mul_le_of_le_one_right zero_le' ha1).trans_lt ht_gt
        have hrest3 : val (W.a₃ + C.r * W.a₁) < val (2 * C.t) := hadd_lt h_a3 h_ra1
        have hdom3 : val (W.a₃ + C.r * W.a₁ + 2 * C.t) = val (2 * C.t) :=
          Valuation.map_add_eq_of_lt_right val hrest3
        rw [hdom3, h2t] at heq3; exact not_lt_of_ge heq3 (hr_gt.trans ht_gt)
      have hr3 : val (C.r ^ 3) = val C.r ^ 3 := map_pow val C.r 3
      have hr13 : val C.r < val C.r ^ 3 := by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 3)
      have hr23 : val C.r ^ 2 < val C.r ^ 3 := pow_lt_pow_right₀ hr_gt (by norm_num)
      have h_a6 : val W.a₆ < val (C.r ^ 3) := ha6.trans_lt (by rw [hr3]; exact one_lt_pow₀ hr_gt (by norm_num))
      have h_ra4 : val (C.r * W.a₄) < val (C.r ^ 3) := by
        rw [map_mul, hr3]; exact (mul_le_of_le_one_right zero_le' ha4).trans_lt hr13
      have h_r2a2 : val (C.r ^ 2 * W.a₂) < val (C.r ^ 3) := by
        rw [map_mul, map_pow, hr3]; exact (mul_le_of_le_one_right zero_le' ha2).trans_lt hr23
      have h_ta3 : val (C.t * W.a₃) < val (C.r ^ 3) := by
        rw [map_mul, hr3]; exact (mul_le_of_le_one_right zero_le' ha3).trans_lt (ht_le_r1.trans_lt hr13)
      have h_t2 : val (C.t ^ 2) < val (C.r ^ 3) := by
        rw [map_pow, hr3]; exact (pow_le_pow_left' ht_le_r1 2).trans_lt hr23
      have h_rta1 : val (C.r * C.t * W.a₁) < val (C.r ^ 3) := by
        rw [map_mul, map_mul, hr3]
        exact (mul_le_of_le_one_right zero_le' ha1).trans_lt
          ((mul_le_mul_of_nonneg_left ht_le_r1 zero_le').trans_lt (by rwa [← sq]))
      have hrest6 : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) < val (C.r ^ 3) :=
        hsub_lt (hsub_lt (hsub_lt (hadd_lt (hadd_lt h_a6 h_ra4) h_r2a2) h_ta3) h_t2) h_rta1
      have hrew6 : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁ =
          (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁) +
            C.r ^ 3 := by ring
      rw [hrew6, Valuation.map_add_eq_of_lt_right val hrest6, hr3] at heq6
      exact not_lt_of_ge heq6 (one_lt_pow₀ hr_gt (by norm_num))
  have hs : val C.s ≤ 1 := by
    by_contra hs_gt; push Not at hs_gt
    exact not_lt_of_ge ((hs_le_r hs_gt).trans hr) (one_lt_pow₀ hs_gt (by norm_num))
  have ht : val C.t ≤ 1 := by
    by_contra ht_gt; push Not at ht_gt
    exact not_lt_of_ge ((ht_le_r ht_gt).trans (pow_le_one₀ zero_le' hr)) (one_lt_pow₀ ht_gt (by norm_num))
  exact ⟨hr, hs, ht⟩

end GoodPrimePointCount

open WeierstrassCurve

set_option maxHeartbeats 1300000 in
private lemma point_count :
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.Δ) →
      (W.baseChange ℚ).LFunction p =
        (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
  classical
  intro W hΔ p hp hndvd
  let p' : Nat.Primes := ⟨p, hp⟩
  let v₀ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p'
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v₀
  have hqp : (q : ℕ) = p := by
    change ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ))
      ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p') : ℕ) = p
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).apply_symm_apply p']
  let : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hv₀_card : Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ)) = p := by
    rw [GoodPrimePointCount.residueField_card_eq_prime v₀, hqp]
  have hL_eval : (W.baseChange ℚ).LFunction p =
      ((W.baseChange ℚ).baseChange (v₀.adicCompletion ℚ)).localEulerFactor
        (v₀.adicCompletionIntegers ℚ) p :=
    GoodPrimePointCount.eval_LFunction_at_prime (W.baseChange ℚ) hp v₀ hv₀_card
  let R := v₀.adicCompletionIntegers ℚ
  let K := v₀.adicCompletion ℚ
  let WK : WeierstrassCurve K := (W.baseChange ℚ).baseChange K
  let Wmin : WeierstrassCurve K := WK.minimal R
  have hIntWK : WK.IsIntegral R := by
    refine WeierstrassCurve.isIntegral_of_exists_lift R
      ⟨(W.a₁ : R), ?_⟩ ⟨(W.a₂ : R), ?_⟩ ⟨(W.a₃ : R), ?_⟩ ⟨(W.a₄ : R), ?_⟩ ⟨(W.a₆ : R), ?_⟩
    all_goals simp [WK, WeierstrassCurve.baseChange]
  let e₁ : R ≃+* ℤ_[q] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v₀).toRingEquiv
  let e : IsLocalRing.ResidueField R ≃+* ZMod q :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  have hWK_Δ : WK.Δ = algebraMap R K (W.Δ : R) := by
    simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hval_WK : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) WK.Δ = 1 := by
    rw [hWK_Δ]
    refine le_antisymm (IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _)
      (le_of_not_gt fun hlt => ?_)
    have hmem : (W.Δ : R) ∈ IsLocalRing.maximalIdeal R :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
        (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R)).mp hlt
    have hres : IsLocalRing.residue R (W.Δ : R) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    have hz : (W.Δ : ZMod q) = 0 := by
      have h0 : e (IsLocalRing.residue R (W.Δ : R)) = 0 := by rw [hres, map_zero]
      simpa using h0
    have hdvd : ((q : ℕ) : ℤ) ∣ W.Δ := (ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ q).mp hz
    rw [hqp] at hdvd
    exact hndvd hdvd
  let C : WeierstrassCurve.VariableChange K := (WK.exists_isMinimal R).choose
  have hCW : C • WK = Wmin := rfl
  have hWmin_min : Wmin.IsMinimal R := inferInstance
  have hCW_int : (C • WK).IsIntegral R := by rw [hCW]; infer_instance
  have hval_min : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) Wmin.Δ = 1 := by
    have hle : WeierstrassCurve.valuation_Δ_aux R WK ≤ WeierstrassCurve.valuation_Δ_aux R Wmin := by
      have hCinv : C⁻¹ • Wmin = WK := by rw [← hCW, inv_smul_smul]
      by_cases h : WeierstrassCurve.valuation_Δ_aux R Wmin ≤ WeierstrassCurve.valuation_Δ_aux R WK
      · simpa only [one_smul, hCinv] using
          hWmin_min.val_Δ_maximal.2 (show (C⁻¹ • Wmin).IsIntegral R by rw [hCinv]; exact hIntWK)
            (by simpa only [one_smul, hCinv] using h)
      · exact le_of_not_ge h
    have hle' : (WeierstrassCurve.valuation_Δ_aux R WK : WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux R Wmin : WithZero (Multiplicative ℤ)) := hle
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R WK,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R Wmin, hval_WK] at hle'
    exact le_antisymm (by
      rw [← WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R Wmin]
      exact (WeierstrassCurve.valuation_Δ_aux R Wmin).2) hle'
  have hgood : Wmin.HasGoodReduction R := { toIsMinimal := hWmin_min, goodReduction := hval_min }
  have hu_inv_val : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) = 1 := by
    have hmul : (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 12 = 1 := by
      have h := congrArg (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R)) (show Wmin.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * WK.Δ by
          rw [← hCW, WeierstrassCurve.variableChange_Δ])
      rw [hval_min, map_mul, map_pow, hval_WK, mul_one] at h
      exact h.symm
    rcases lt_trichotomy (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) 1 with hlt | heq | hgt
    · exact absurd hmul (pow_lt_one₀ zero_le' hlt (by norm_num)).ne
    · exact heq
    · exact absurd hmul (one_lt_pow₀ hgt (by norm_num)).ne'
  have hu_val : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 := by
    have hprod : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) *
        IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rwa [hu_inv_val, mul_one] at hprod
  have hCrst := GoodPrimePointCount.variableChange_integral_of_integral_val_le_one
    (R := R) WK C hu_val.le
  obtain ⟨uR, huR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu_val.le
  obtain ⟨uInvR, huInvR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu_inv_val.le
  obtain ⟨rR, hrR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hCrst.1
  obtain ⟨sR, hsR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hCrst.2.1
  obtain ⟨tR, htR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hCrst.2.2
  have huUnit : uR * uInvR = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_one, huR, huInvR, Units.mul_inv]
  let uUnit : Rˣ := ⟨uR, uInvR, huUnit, by rw [mul_comm]; exact huUnit⟩
  let CR : WeierstrassCurve.VariableChange R := ⟨uUnit, rR, sR, tR⟩
  let CRes : WeierstrassCurve.VariableChange (IsLocalRing.ResidueField R) :=
    CR.map (IsLocalRing.residue R)
  have hWmin_int_eq : Wmin.integralModel R = CR • (W.map (Int.castRingHom R)) := by
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    have hbase : (Wmin.integralModel R).baseChange K = (CR • (W.map (Int.castRingHom R))).baseChange K := by
      rw [WeierstrassCurve.baseChange_integralModel_eq, WeierstrassCurve.baseChange,
        ← WeierstrassCurve.map_variableChange, ← hCW]
      have hCRK : CR.map (algebraMap R K) = C := by
        apply WeierstrassCurve.VariableChange.ext
        · exact Units.ext huR
        · exact hrR
        · exact hsR
        · exact htR
      have hWK_eq : (W.map (Int.castRingHom R)).map (algebraMap R K) = WK := by
        apply WeierstrassCurve.ext <;> simp [WK, WeierstrassCurve.baseChange]
      rw [hCRK, hWK_eq]
    apply WeierstrassCurve.ext
    · exact hinj (congrArg WeierstrassCurve.a₁ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₂ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₃ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₄ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₆ hbase)
  have hred_eq : Wmin.reduction R = CRes • ((W.map (Int.castRingHom R)).map (IsLocalRing.residue R)) := by
    unfold WeierstrassCurve.reduction
    rw [hWmin_int_eq, ← WeierstrassCurve.map_variableChange]
  have hred_ell : ((W.map (Int.castRingHom R)).map (IsLocalRing.residue R)).IsElliptic := by
    have h1 : (Wmin.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
    rw [hred_eq] at h1
    have h2 : (CRes⁻¹ • (CRes • ((W.map (Int.castRingHom R)).map (IsLocalRing.residue R)))).IsElliptic :=
      inferInstance
    rwa [inv_smul_smul] at h2
  have hcard_eq : Nat.card (Wmin.reduction R).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [hred_eq, GoodPrimePointCount.card_point_variableChange_of_isElliptic]
    let e' : IsLocalRing.ResidueField R ≃+* ZMod p := e.trans (ZMod.ringEquivCongr hqp)
    have hmap : ((W.map (Int.castRingHom R)).map (IsLocalRing.residue R)).map e'.toRingHom =
        W.map (Int.castRingHom (ZMod p)) := by
      apply WeierstrassCurve.ext <;> simp [e', e]
    rw [← GoodPrimePointCount.card_point_map_equiv e', hmap]
  have hpoly : WK.localPolynomial R =
      1 - Polynomial.C ((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) *
        Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
    unfold WeierstrassCurve.localPolynomial
    rw [if_pos hgood, hv₀_card, hcard_eq]
  rw [hL_eval]
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [hpoly, hv₀_card]
  have hofP : ArithmeticFunction.ofPowerSeries p
      (PowerSeries.invOfUnit ((1 - Polynomial.C ((p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) 1) p =
      (PowerSeries.invOfUnit ((1 - Polynomial.C ((p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) 1).coeff 1 := by
    simpa [pow_one] using ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt _ 1
  rw [hofP, GoodPrimePointCount.coeff_one_invOfUnit_quad]

namespace Eventual

open WeierstrassCurve IsDedekindDomain NumberField

/-- A finite subgroup has integral affine coordinates above every sufficiently
large rational prime. Bound the residue characteristics of all exceptional places. -/
theorem integral (L : Type) [Field L] (W : WeierstrassCurve L) [NumberField L]
    [DecidableEq L] (T : AddSubgroup W.toAffine.Point) [Finite T] :
    ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
      ∀ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})),
      ∀ x y : L, ∀ h : W.toAffine.Nonsingular x y,
        Affine.Point.some _ _ h ∈ T → w.valuation L x ≤ 1 ∧ w.valuation L y ≤ 1 := by
  let coords : W.toAffine.Point → L × L
    | .zero => (0, 0)
    | .some x y _ => (x, y)
  let bad (P : T) := HeightOneSpectrum.Support (𝓞 L) (coords P.val).1 ∪
    HeightOneSpectrum.Support (𝓞 L) (coords P.val).2
  have hf : (⋃ P : T, bad P).Finite := Set.finite_iUnion fun P =>
    (HeightOneSpectrum.Support.finite (𝓞 L) (coords P.val).1).union
      (HeightOneSpectrum.Support.finite (𝓞 L) (coords P.val).2)
  let p (w : HeightOneSpectrum (𝓞 L)) := ringChar (𝓞 L ⧸ w.asIdeal)
  obtain ⟨B, hB⟩ := Set.finite_iff_bddAbove.mp (hf.image p)
  refine ⟨B, ?_⟩
  intro q hq hb w hw x y h hm
  have he : p w = q := by
    apply CharP.ringChar_of_prime_eq_zero hq
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal) q, Ideal.Quotient.eq_zero_iff_mem]
    have hx := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(q : ℤ)}) (q : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hx
    exact hx
  let P : T := ⟨Affine.Point.some x y h, hm⟩
  have hg : w ∉ bad P := fun ha =>
    hb.not_ge (hB ⟨w, Set.mem_iUnion.mpr ⟨P, ha⟩, he⟩)
  change ¬ (1 < w.valuation L x ∨ 1 < w.valuation L y) at hg
  simpa only [not_or, not_lt] using hg

end Eventual

namespace ValRes

open NumberField IsDedekindDomain

theorem specialise (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] [Finite (𝓞 L ⧸ w.asIdeal)] :
    let R : Subring L := (w.valuation L).valuationSubring.toSubring
    let σ := arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
    ∃ φ : R →+* AlgebraicClosure (ZMod p), (∀ x : L, IsIntegral R x → x ∈ R) ∧
      ∀ x y : R, (y : L) = σ (x : L) → φ y = φ x ^ p := by
  intro R σ
  have hi (x : L) (hx : IsIntegral R x) : x ∈ R :=
    (Valuation.integer.integers (w.valuation L)).mem_of_integral hx
  suffices h : ∃ φ : R →+* AlgebraicClosure (ZMod p),
      ∀ x y : R, (y : L) = σ (x : L) → φ y = φ x ^ p by
    obtain ⟨φ, hφ⟩ := h
    exact ⟨φ, hi, hφ⟩
  change ∃ φ : (w.valuation L).valuationSubring →+* AlgebraicClosure (ZMod p),
    ∀ x y : (w.valuation L).valuationSubring, (y : L) = σ (x : L) → φ y = φ x ^ p
  rw [← w.valuationSubringAtPrime_eq_valuationSubring (K := L)]
  let V := w.valuationSubringAtPrime L
  let k := 𝓞 L ⧸ w.asIdeal
  letI : Field k := Ideal.Quotient.field w.asIdeal
  let q : 𝓞 L →+* k := Ideal.Quotient.mk w.asIdeal
  have hpm : (p : 𝓞 L) ∈ w.asIdeal := by
    have h := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_natCast] using h
  haveI : CharP k p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast q p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpm
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let ι : k →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  let f : 𝓞 L →+* AlgebraicClosure (ZMod p) := ι.toRingHom.comp q
  have hd (d : w.asIdeal.primeCompl) : IsUnit (f d) := by
    apply isUnit_iff_ne_zero.mpr
    change ι (q d) ≠ 0
    intro h
    have hz : q d = 0 := ι.injective (h.trans (map_zero ι).symm)
    exact d.property (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hp : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = p := by
    rw [← Ideal.over_def w.asIdeal (Ideal.span {(p : ℤ)}),
      Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hf (a : 𝓞 L) : f (σ • a) = f a ^ p := by
    have hσ : IsArithFrobAt ℤ σ w.asIdeal :=
      IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
    have ht := hσ a
    rw [hp] at ht
    change σ • a - a ^ p ∈ w.asIdeal at ht
    have he : q (σ • a) = q (a ^ p) := Ideal.Quotient.eq.mpr ht
    change ι (q (σ • a)) = ι (q a) ^ p
    rw [he, map_pow, map_pow]
  let φ : V →+* AlgebraicClosure (ZMod p) := IsLocalization.lift hd
  let j := algebraMap (𝓞 L) V
  have hj (a : 𝓞 L) : φ (j a) = f a := IsLocalization.lift_eq (S := V) hd a
  refine ⟨φ, ?_⟩
  intro x y hxy
  obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj w.asIdeal.primeCompl x
  change x * j d = j a at h
  have hy : y * j (σ • (d : 𝓞 L)) = j (σ • a) := by
    apply Subtype.ext
    have hL : (x : L) * ((d : 𝓞 L) : L) = (a : L) := congrArg (fun z : V => (z : L)) h
    change (y : L) * σ ((d : 𝓞 L) : L) = σ (a : L)
    rw [hxy, ← map_mul, hL]
  have e₁ := congrArg φ h
  have e₂ := congrArg φ hy
  rw [map_mul, hj, hj] at e₁
  rw [map_mul, hj, hj, hf, hf] at e₂
  apply mul_right_cancel₀ (pow_ne_zero p (hd d).ne_zero)
  rw [e₂, ← mul_pow, e₁]

end ValRes

/-!
# Reduction of integral subgroups on a smooth Weierstrass cubic

The abscissa of the sum gives a monic quadratic for the slope. Two
polynomial identities for this integral slope survive arbitrary reduction.
At coincident abscissae the first identity identifies the ordinates and
the second gives the tangent, since the reduced point is smooth.
-/

namespace IntegralSubgroup

open Polynomial WeierstrassCurve

private def Chord {F : Type} [CommRing F] (E : Affine F) (x z y w m : F) : Prop :=
  m * (x - z) = y - w ∧
  m * (y + w + E.a₁ * z + E.a₃) =
    x ^ 2 + x * z + z ^ 2 + E.a₂ * (x + z) + E.a₄ - E.a₁ * y

section Field
variable {F : Type} [Field F] [DecidableEq F] {E : Affine F} {x z y w : F}

private lemma chord_of_slope (a : E.Nonsingular x y) (b : E.Nonsingular z w)
    (h : ¬ (x = z ∧ y = E.negY z w)) : Chord E x z y w (E.slope x z y w) := by
  by_cases hx : x = z
  · have hy : y ≠ E.negY z w := fun e => h ⟨hx,e⟩
    have he := Affine.Y_eq_of_Y_ne a.1 b.1 hx hy
    subst z w
    rw [Affine.slope_of_Y_ne rfl hy]
    refine ⟨by ring, ?_⟩
    rw [show y + y + E.a₁ * x + E.a₃ = y - E.negY x y by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · have hm : E.slope x z y w * (x - z) = y - w := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    refine ⟨hm, mul_left_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
    have ha := (Affine.equation_iff ..).mp a.1
    have hb := (Affine.equation_iff ..).mp b.1
    linear_combination (y + w + E.a₁ * z + E.a₃) * hm + ha - hb

private lemma slope_of_chord (a : E.Nonsingular x y) {m : F} (h : Chord E x z y w m) :
    ¬ (x = z ∧ y = E.negY z w) ∧ E.slope x z y w = m := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases hx : x = z
  · subst z
    rw [sub_self, mul_zero, eq_comm, sub_eq_zero] at h₁
    subst w
    have hy : y ≠ E.negY x y := by
      intro e
      have hx' := ((Affine.nonsingular_iff ..).mp a).2.resolve_right (not_not.mpr e)
      apply hx'
      rw [Affine.negY] at e
      linear_combination h₂ - m * e
    refine ⟨fun k => hy k.2, ?_⟩
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy), Affine.negY]
    linear_combination -h₂
  · exact ⟨fun k => hx k.1, by
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      exact h₁.symm⟩

end Field

variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {R : Subring K} {φ : R →+* L} {W : Affine R}

private lemma chord_specialises {x z y w m : R}
    (h : Chord (W.map R.subtype) x z y w m) :
    Chord (W.map φ) (φ x) (φ z) (φ y) (φ w) (φ m) := by
  have hr : Chord W x z y w m := by
    constructor
    · apply R.subtype_injective
      simp only [map_mul, map_sub]
      exact h.1
    · apply R.subtype_injective
      simp only [map_mul, map_add, map_sub, map_pow]
      exact h.2
  constructor
  · simpa only [map_mul, map_sub] using congrArg φ hr.1
  · simpa only [map_mul, map_sub, map_add, map_pow] using! congrArg φ hr.2

private lemma slope_mem (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (x z : R) (m : K) (hs : (W.map R.subtype).addX x z m ∈ R) : m ∈ R := by
  let b : R := W.a₂ + x + z + ⟨_, hs⟩
  apply hi
  refine ⟨X ^ 2 + C W.a₁ * X - C b, by monicity!, ?_⟩
  change aeval m (X ^ 2 + C W.a₁ * X - C b) = 0
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change m ^ 2 + (W.a₁ : K) * m - ((W.a₂ : K) + x + z +
    (m ^ 2 + (W.a₁ : K) * m - (W.a₂ : K) - x - z)) = 0
  ring

private def Red (W : Affine R) (φ : R →+* L)
    (P : (W.map R.subtype).Point) (Q : (W.map φ).Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨
    ∃ (x y : R) (a : (W.map R.subtype).Nonsingular x y) (b : (W.map φ).Nonsingular (φ x) (φ y)),
      P = Affine.Point.some _ _ a ∧ Q = Affine.Point.some _ _ b

private lemma red_unique {P : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P Q') : Q = Q' := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩ <;>
    rcases h' with ⟨e,rfl⟩ | ⟨x',y',a',b',e,rfl⟩
  · rfl
  · cases e
  · cases e
  · rw [Affine.Point.some.injEq] at e
    have hx : x = x' := Subtype.ext e.1
    have hy : y = y' := Subtype.ext e.2
    subst x' y'
    rfl

private lemma red_some (hd : (W.map φ).Δ ≠ 0) (x y : R)
    (a : (W.map R.subtype).Nonsingular x y) :
    (W.map φ).Nonsingular (φ x) (φ y) := by
  have he : W.Equation x y := (W.map_equation R.subtype_injective x y).mp a.1
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (he.map φ)

private lemma red_add (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    {P P' : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P' Q')
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      P + P' = Affine.Point.some _ _ a → x ∈ R) :
    Red W φ (P + P') (Q + Q') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩
  · simpa only [zero_add] using h'
  rcases h' with ⟨rfl,rfl⟩ | ⟨z,w,c,d,rfl,rfl⟩
  · rw [add_zero, add_zero]
    exact Or.inr ⟨x,y,a,b,rfl,rfl⟩
  by_cases hv : (x : K) = z ∧ (y : K) = (W.map R.subtype).negY z w
  · have hx : x = z := Subtype.ext hv.1
    have hy : y = W.negY z w := by
      apply R.subtype_injective
      rw [← Affine.map_negY]
      exact hv.2
    exact Or.inl ⟨Affine.Point.add_of_Y_eq hv.1 hv.2,
      Affine.Point.add_of_Y_eq (congrArg φ hx) (by rw [hy, Affine.map_negY])⟩
  let m : K := (W.map R.subtype).slope x z y w
  have hm : m ∈ R := slope_mem hi x z m (W := W) (hc _ _ _ (Affine.Point.add_some hv))
  let r : R := ⟨m,hm⟩
  have ht : Chord (W.map R.subtype) x z y w r := chord_of_slope a c hv
  obtain ⟨hv',he⟩ := slope_of_chord b (chord_specialises (φ := φ) (m := r) ht)
  rw [Affine.Point.add_some hv, Affine.Point.add_some hv']
  have eqK := Affine.nonsingular_add a c hv
  have eqL := Affine.nonsingular_add b d hv'
  have hx : (W.map R.subtype).addX x z m = R.subtype (W.addX x z r) :=
    Affine.map_addX (W' := W) R.subtype x z r
  have hy : (W.map R.subtype).addY x z y m = R.subtype (W.addY x z y r) :=
    Affine.map_addY (W' := W) R.subtype x y z r
  have eK : (W.map R.subtype).Nonsingular (R.subtype (W.addX x z r)) (R.subtype (W.addY x z y r)) :=
    by rw [← hx, ← hy]; exact eqK
  have eL : (W.map φ).Nonsingular (φ (W.addX x z r)) (φ (W.addY x z y r)) := by
    rw [← Affine.map_addX, ← Affine.map_addY, ← he]
    exact eqL
  refine Or.inr ⟨W.addX x z r,W.addY x z y r,eK,eL,?_,?_⟩
  · erw [Affine.Point.some.injEq]
    exact ⟨hx,hy⟩
  · rw [Affine.Point.some.injEq, he, Affine.map_addX, Affine.map_addY]
    exact ⟨rfl,rfl⟩

private theorem lift_points (W : Affine R) (φ : R →+* L)
    (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R) (hd : (W.map φ).Δ ≠ 0)
    (T : AddSubgroup (W.map R.subtype).Point)
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      Affine.Point.some _ _ a ∈ T → x ∈ R ∧ y ∈ R) :
    ∃ r : T →+ (W.map φ).Point, Function.Injective r ∧
      ∀ (P : T) (x y : R) (a : (W.map R.subtype).Nonsingular x y),
        P.val = Affine.Point.some _ _ a →
          ∃ b : (W.map φ).Nonsingular (φ x) (φ y), r P = Affine.Point.some _ _ b := by
  have hred (P : T) : ∃ Q, Red W φ P.val Q := by
    cases he : P.val with
    | zero => exact ⟨0,Or.inl ⟨rfl,rfl⟩⟩
    | some x y a =>
      obtain ⟨hx,hy⟩ := hc x y a (he ▸ P.property)
      have b := red_some hd ⟨x,hx⟩ ⟨y,hy⟩ a
      exact ⟨Affine.Point.some _ _ b, Or.inr ⟨⟨x,hx⟩,⟨y,hy⟩,a,b,rfl,rfl⟩⟩
  choose f hf using hred
  let r : T →+ (W.map φ).Point :=
    { toFun := f
      map_zero' := red_unique (hf 0) (Or.inl ⟨rfl,rfl⟩)
      map_add' := by
        intro P Q
        apply red_unique (hf (P + Q))
        apply red_add hi (hf P) (hf Q)
        intro x y a he
        exact (hc x y a (he ▸ T.add_mem P.property Q.property)).1 }
  refine ⟨r, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero r).mpr
    intro P e
    rcases hf P with ⟨h,_⟩ | ⟨_,_,_,_,_,h⟩
    · exact Subtype.ext h
    · change f P = 0 at e
      rw [h] at e
      cases e
  · intro P x y a he
    have b := red_some hd x y a
    exact ⟨b, red_unique (hf P) (Or.inr ⟨x,y,a,b,he,rfl⟩)⟩

end IntegralSubgroup

open WeierstrassCurve

open IsDedekindDomain NumberField

private lemma reduce (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (R : Subring K) (φ : R →+* L) (hi : ∀ x : K, _root_.IsIntegral R x → x ∈ R)
    (W : WeierstrassCurve ℤ) (U : WeierstrassCurve K) (V : WeierstrassCurve L)
    (hu : U = W.baseChange K) (hv : V = W.baseChange L) (hd : V.Δ ≠ 0)
    (T : AddSubgroup U.toAffine.Point)
    (coords : ∀ x y : K, ∀ h : U.toAffine.Nonsingular x y,
      Affine.Point.some x y h ∈ T → x ∈ R ∧ y ∈ R) :
    ∃ r : T →+ V.toAffine.Point, Function.Injective r ∧
      ∀ (P : T) (x y : R) (h : U.toAffine.Nonsingular (x : K) (y : K)),
        P.val = Affine.Point.some _ _ h →
          ∃ h' : V.toAffine.Nonsingular (φ x) (φ y), r P = Affine.Point.some _ _ h' := by
  subst U V
  have hK : (W.baseChange R).map R.subtype = W.baseChange K := by
    unfold WeierstrassCurve.baseChange
    rw [map_map]
    congr 1
  have hL : (W.baseChange R).map φ = W.baseChange L := by
    unfold WeierstrassCurve.baseChange
    rw [map_map]
    congr 1
    exact Subsingleton.elim _ _
  revert hd T coords
  rw [← hK, ← hL]
  intro S hh hD
  exact IntegralSubgroup.lift_points (W.baseChange R).toAffine φ hi hD S hh

open scoped Classical

set_option maxHeartbeats 1200000 in
private lemma specialise_points :
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    let E := W.baseChange ℚ
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
      (S : AddSubgroup (E.baseChange L).toAffine.Point) [Finite S],
    ∃ B : ℕ, ∀ (q : ℕ) [Fact q.Prime], B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      let σ := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      let V := W.map (Int.castRingHom (ZMod q))
      let K := AlgebraicClosure (ZMod q)
      let F := Affine.Point.map (W' := V.toAffine) (FiniteField.frobeniusAlgHom (ZMod q) K)
      V.Δ ≠ 0 ∧ E.LFunction q = (q : ℤ) + 1 - (Nat.card V.toAffine.Point : ℤ) ∧
      ∃ r : S →+ (V.baseChange K).toAffine.Point, Function.Injective r ∧
        ∀ P Q : S, Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val = Q.val → F (r P) = r Q := by
  classical
  intro W hΔ E L _ _ _ _ T _
  obtain ⟨B,hB⟩ := Eventual.integral L (E.baseChange L) T
  refine ⟨max B W.Δ.natAbs, ?_⟩
  intro p hp hb Q hQ hqQ hfin σ V K F
  have hgood : ¬ (p : ℤ) ∣ W.Δ := by
    intro hd
    have hn : p ∣ W.Δ.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) hn).not_gt (by omega)
  have hne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)) Q
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q,hQ,hne⟩
  letI : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hqQ
  letI : Finite (𝓞 L ⧸ w.asIdeal) := hfin
  let R := (w.valuation L).valuationSubring.toSubring
  have hU : E.baseChange L = W.baseChange L := by
    unfold E WeierstrassCurve.baseChange
    rw [map_map]
    congr 1 <;> exact Subsingleton.elim _ _
  have hV : V.baseChange K = W.baseChange K := by
    unfold V WeierstrassCurve.baseChange
    rw [map_map]
    congr 1 <;> exact Subsingleton.elim _ _
  have hv : V.Δ ≠ 0 := by
    unfold V
    rw [map_Δ]
    exact fun h => hgood ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp h)
  refine ⟨hv,point_count W hΔ p hp.out hgood,?_⟩
  have hd : (V.baseChange K).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).mpr hv
  obtain ⟨φ,hi,hf⟩ := ValRes.specialise p L w
  have hc (x y : L) (h : (E.baseChange L).toAffine.Nonsingular x y)
      (hmem : Affine.Point.some _ _ h ∈ T) : x ∈ R ∧ y ∈ R :=
    hB p hp.out (by omega) w hqQ x y h hmem
  obtain ⟨r,hr,hr'⟩ := reduce L K R φ hi W (E.baseChange L) (V.baseChange K) hU hV hd T hc
  refine ⟨r, hr, ?_⟩
  intro P Y e
  cases eP : P.val with
  | zero =>
    have hP : P = 0 := Subtype.ext eP
    rw [hP] at e
    have hY : Y = 0 := Subtype.ext (e.symm.trans (map_zero _))
    rw [hP, hY, map_zero, map_zero]
  | some x y h =>
    obtain ⟨hx,hy⟩ := hc x y h (eP ▸ P.property)
    rw [eP, Affine.Point.map_some] at e
    have hxy := ((E.toAffine.baseChange_nonsingular σ.toAlgHom.injective ..).mpr h)
    obtain ⟨hx',hy'⟩ := hc (σ x) (σ y) hxy (e.symm ▸ Y.property)
    obtain ⟨a, ha⟩ := hr' P ⟨x,hx⟩ ⟨y,hy⟩ h eP
    obtain ⟨b, hb⟩ := hr' Y ⟨σ x,hx'⟩ ⟨σ y,hy'⟩ hxy e.symm
    unfold F
    erw [ha, hb, Affine.Point.map_some, Affine.Point.some.injEq]
    change (φ ⟨x,hx⟩) ^ Fintype.card (ZMod p) = _ ∧ (φ ⟨y,hy⟩) ^ Fintype.card (ZMod p) = _
    rw [ZMod.card]
    exact ⟨(hf _ _ rfl).symm, (hf _ _ rfl).symm⟩

namespace PrimeFrob

open WeierstrassCurve
open scoped Classical

variable (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve (ZMod p))

private lemma fixed_coordinate {L : Type*} [Field L] [Algebra (ZMod p) L] {x : L}
    (hx : FiniteField.frobeniusAlgHom (ZMod p) L x = x) :
    ∃ a : ZMod p, algebraMap (ZMod p) L a = x := by
  haveI : CharP L p := charP_of_injective_algebraMap' (ZMod p) p
  change x ^ Fintype.card (ZMod p) = x at hx
  rw [ZMod.card] at hx
  have h := (Subfield.mem_bot_iff_pow_eq_self L p).mpr hx
  rw [Subfield.bot_eq_of_zMod_algebra p] at h
  exact RingHom.mem_fieldRange.mp h

private theorem fixed_card :
    let L := AlgebraicClosure (ZMod p)
    let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
    Nat.card {Q : (E.baseChange L).toAffine.Point // F Q = Q} = Nat.card E.toAffine.Point := by
  let L := AlgebraicClosure (ZMod p)
  let φ := FiniteField.frobeniusAlgHom (ZMod p) L
  let F := Affine.Point.map (W' := E.toAffine) φ
  let lift := Affine.Point.baseChange (W' := E.toAffine) (ZMod p) L
  let e : E.toAffine.Point → {Q : (E.baseChange L).toAffine.Point // F Q = Q} :=
    fun P => ⟨lift P, Affine.Point.map_baseChange (W' := E.toAffine) φ P⟩
  dsimp only
  symm
  refine Nat.card_eq_of_bijective e ⟨?_, ?_⟩
  · intro P Q h
    apply Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId (ZMod p) L)
    exact congrArg Subtype.val h
  · rintro ⟨Q, hQ⟩
    cases Q with
    | zero => exact ⟨0, Subtype.ext rfl⟩
    | some x y hxy =>
      change Affine.Point.map (W' := E.toAffine) φ (.some x y hxy) = .some x y hxy at hQ
      rw [Affine.Point.map_some, Affine.Point.some.injEq] at hQ
      obtain ⟨a, rfl⟩ := fixed_coordinate p hQ.1
      obtain ⟨b, rfl⟩ := fixed_coordinate p hQ.2
      have h : E.toAffine.Nonsingular a b :=
        (E.toAffine.map_nonsingular (algebraMap (ZMod p) L).injective a b).mp hxy
      exact ⟨.some a b h, Subtype.ext rfl⟩

end PrimeFrob

open NumberField Ideal WeierstrassCurve

namespace PrimeFrob

open scoped Classical

private lemma card_mul (p : ℕ) [Fact p.Prime] (V : WeierstrassCurve (ZMod p))
    (l : ℕ) [Fact l.Prime]
    (P : (V.baseChange (AlgebraicClosure (ZMod p))).toAffine.Point) (hp : P ≠ 0)
    (ht : l • P = 0) (hf : Affine.Point.map (W' := V.toAffine)
      (FiniteField.frobeniusAlgHom (ZMod p) (AlgebraicClosure (ZMod p))) P = P) :
    l ∣ Nat.card V.toAffine.Point := by
  let K := AlgebraicClosure (ZMod p)
  let F := Affine.Point.map (W' := V.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) K)
  let S : AddSubgroup (V.baseChange K).toAffine.Point :=
    { carrier := {x | F x = x}
      zero_mem' := map_zero F
      add_mem' := fun {a b} ha hb => (map_add F a b).trans (congrArg₂ (· + ·) ha hb)
      neg_mem' := fun {a} ha => (map_neg F a).trans (congrArg Neg.neg ha) }
  let Q : S := ⟨P,hf⟩
  have hq : Q ≠ 0 := fun h => hp (congrArg Subtype.val h)
  have hS : Nat.card S = Nat.card V.toAffine.Point := fixed_card p V
  rw [← hS, ← addOrderOf_eq_prime (show l • Q = 0 from Subtype.ext ht) hq]
  exact addOrderOf_dvd_natCard Q

end PrimeFrob

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro W hd E L _ _ _ _ l _ P hp ht H hfixed
  let M := (E.baseChange L).toAffine.Point
  let a (σ : L ≃ₐ[ℚ] L) : M →+ M := Affine.Point.map (W' := E.toAffine) σ.toAlgHom
  have hmul (σ τ : L ≃ₐ[ℚ] L) (x : M) : a (σ * τ) x = a σ (a τ x) := by
    cases x <;> rfl
  let S := AddSubgroup.closure (Set.range fun σ => a σ P)
  have kill : S ≤ AddSubgroup.torsionBy M l := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨σ, rfl⟩
    apply (AddSubgroup.torsionBy.nsmul_iff (n := l)).mpr
    rw [← map_nsmul, ht, map_zero]
  have hS (x : S) : l • x = 0 :=
    Subtype.ext ((AddSubgroup.torsionBy.nsmul_iff (n := l)).mp (kill x.property))
  haveI hfin : Finite S := AddCommGroup.finite_of_fg_isAddTorsion S fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨l, (Fact.out : l.Prime).pos, hS x⟩
  obtain ⟨B,hB⟩ := specialise_points W hd L S
  refine ⟨B,?_⟩
  intro q hq hb Q hQ hw hf hg
  letI : Fact q.Prime := ⟨hq⟩
  let V := W.map (Int.castRingHom (ZMod q))
  obtain ⟨_, hc, r, hr, fr⟩ := hB q hb Q hQ hw hf
  obtain ⟨g,hg,hc'⟩ := hg
  obtain ⟨σ,hσ⟩ := isConj_iff.mp hc'
  let Y : S := ⟨a σ P, AddSubgroup.subset_closure ⟨σ,rfl⟩⟩
  have hY : r Y ≠ 0 := by
    apply (map_ne_zero_iff r hr).mpr
    intro h
    apply hp
    apply Affine.Point.map_injective (W' := E.toAffine) σ.toAlgHom
    rw [map_zero]
    exact congrArg Subtype.val h
  have fixed : a (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) Y.val = Y.val := by
    change a _ (a σ P) = a σ P
    rw [← hmul, ← hσ, inv_mul_cancel_right, hmul, show a g P = P from hfixed g hg]
  have hdiv := PrimeFrob.card_mul q V l (r Y) hY
    (by rw [← map_nsmul, hS, map_zero]) (fr Y Y fixed)
  have hzero := (ZMod.natCast_eq_zero_iff (Nat.card V.toAffine.Point) l).mpr hdiv
  change ((W.baseChange ℚ).LFunction q : ZMod l) = _
  rw [hc, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
    Int.cast_one, hzero, sub_zero]
