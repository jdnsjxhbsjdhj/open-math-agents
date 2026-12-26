import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/9448319107f21c2f5b84063777122cf2c5f7f230/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H2.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/a056088e899ca5233f292363e59133607fa658f2/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H2.R1.H2.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/d4d6b1d4897cb06a3f097b93169a6c1b5dba7566/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H2.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/244c5f674fb8dd409f90f8647a5e5e488ba245c3/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.lean#L36-L208
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/244c5f674fb8dd409f90f8647a5e5e488ba245c3/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H3.R1.lean#L78-L97
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H1.lean#L34-L228

/-!
# Additive reduction over the inertia field

A point of order five or seven fixed by inertia gives an integral Tate
model with coprime invariants. At an additive prime this improves the
given equation. In the inertia field the rational prime is still one
valuation step. Frobenius therefore lets us descend the three translation
parameters, with precisions two, one and three, to integers.
-/

namespace IntegralDescent

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing Ideal
open scoped Classical WithZero

/-- At an additive prime a globally minimal equation admits no integral
translation followed by division by the rational prime. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ v : HeightOneSpectrum (𝓞 ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ)) →
    ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ → (W.baseChange ℚ).LFunction p = 0 →
    (p : ℤ) ∣ W.c₄ ∧
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (a b c : ℤ) (C : VariableChange L), C.u.val = p → C.r = a → C.s = b → C.t = c →
    (w.valuation L (C • W.baseChange L).a₁ ≤ 1 ∧ w.valuation L (C • W.baseChange L).a₂ ≤ 1 ∧
      w.valuation L (C • W.baseChange L).a₃ ≤ 1 ∧ w.valuation L (C • W.baseChange L).a₄ ≤ 1 ∧
      w.valuation L (C • W.baseChange L).a₆ ≤ 1) → False

/-- The two integral charts of the marked Tate model force improvement
over the field of definition of the fixed point. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ → (p : ℤ) ∣ W.c₄ →
    ∀ l : ℕ, l = 5 ∨ l = 7 → p ≠ l →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (P : ((W.baseChange ℚ).baseChange L).toAffine.Point), P ≠ 0 → l • P = 0 →
    (∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L),
      Affine.Point.map (W' := (W.baseChange ℚ).toAffine) σ.toAlgHom P = P) →
    let D := IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[ℚ] L))
    let v := w.valuation L
    let j := D.val.toRingHom
    ∃ C : VariableChange D, v (j C.u.val) < 1 ∧
      v (j (C • W.baseChange D).a₁) ≤ 1 ∧ v (j (C • W.baseChange D).a₂) ≤ 1 ∧
      v (j (C • W.baseChange D).a₃) ≤ 1 ∧ v (j (C • W.baseChange D).a₄) ≤ 1 ∧
      v (j (C • W.baseChange D).a₆) ≤ 1

/-- Valuation steps and integer approximations in the inertia field. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})],
    let D := IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[ℚ] L))
    let v := w.valuation L
    let j := D.val.toRingHom
    v (p : L) < 1 ∧ (∀ z : D, v (j z) < 1 → v (j z) ≤ v (p : L)) ∧
    ∃ σ : L →+* L, (∀ x : L, v (σ x) = v x) ∧
      (∀ (n : ℕ) (z : D), v (j z) ≤ 1 → v (σ (j z) - j z) ≤ v (p : L) ^ n →
        ∃ a : ℤ, v (j z - a) ≤ v (p : L) ^ n)

/-- Descent of a change of variables by weighted approximation. -/
def H4 : Prop :=
  ∀ (D L : Type) [Field D] [CharZero D] [Field L] [CharZero L]
    (j : D →+* L) (v : Valuation L ℤᵐ⁰) (σ : L →+* L) (p : ℕ) [Fact p.Prime],
    v (p : L) < 1 → (∀ x : L, v (σ x) = v x) →
    (∀ (n : ℕ) (z : D), v (j z) ≤ 1 → v (σ (j z) - j z) ≤ v (p : L) ^ n →
        ∃ a : ℤ, v (j z - a) ≤ v (p : L) ^ n) →
    ∀ (W : WeierstrassCurve ℤ) (C : VariableChange D), v (j C.u.val) ≤ v (p : L) →
    (v (j (C • W.baseChange D).a₁) ≤ 1 ∧ v (j (C • W.baseChange D).a₂) ≤ 1 ∧
      v (j (C • W.baseChange D).a₃) ≤ 1 ∧ v (j (C • W.baseChange D).a₄) ≤ 1 ∧
      v (j (C • W.baseChange D).a₆) ≤ 1) →
    ∃ (a b c : ℤ) (U : VariableChange L), U.u.val = p ∧ U.r = a ∧ U.s = b ∧ U.t = c ∧
      v (U • W.baseChange L).a₁ ≤ 1 ∧ v (U • W.baseChange L).a₂ ≤ 1 ∧
      v (U • W.baseChange L).a₃ ≤ 1 ∧ v (U • W.baseChange L).a₄ ≤ 1 ∧
      v (U • W.baseChange L).a₆ ≤ 1

set_option maxHeartbeats 900000 in
theorem combine : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro minimal tate digits descend W hd hm p _ hp hz l hl hne L _ _ _ _ w _ P hP ht hf
  obtain ⟨hc,block⟩ := minimal W hd hm p hp hz
  obtain ⟨C,hu,hint⟩ := tate W p hp hc l hl hne L w P hP ht hf
  obtain ⟨hsmall,gap,σ,hσ,ha⟩ := digits p L w
  let D := IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[ℚ] L))
  obtain ⟨a,b,c,U,h₁,h₂,h₃,h₄,hi⟩ :=
    descend D L D.val.toRingHom (w.valuation L) σ p hsmall hσ ha W C (gap _ hu) hint
  exact block L w a b c U h₁ h₂ h₃ h₄ hi

end IntegralDescent

namespace IntegralDescent.Barrier

/-!
# The obstruction from a minimal equation

A vanishing prime coefficient rules out multiplicative reduction at a
bad prime. An integral improvement with rational integer translations
would descend coefficient by coefficient to the rational completion,
since a reduced denominator is a unit at every prime over p exactly
when it is prime to p.
-/

namespace MinimalBarrier

open IsDedekindDomain NumberField WeierstrassCurve IsDiscreteValuationRing
open scoped Classical WithZero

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

private lemma LFunction_place_pow_eq (E : WeierstrassCurve ℚ)
    (v₀ : HeightOneSpectrum (RingOfIntegers ℚ)) (k : ℕ) :
    E.LFunction ((Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ))) ^ k) =
      PowerSeries.coeff k
        ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) := by
  let q : HeightOneSpectrum (RingOfIntegers ℚ) → ℕ :=
    fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let g : HeightOneSpectrum (RingOfIntegers ℚ) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let loc : HeightOneSpectrum (RingOfIntegers ℚ) → ArithmeticFunction ℤ := fun v =>
    ArithmeticFunction.ofPowerSeries (q v) (g v)
  have hloc_eq : ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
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
    Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).injective
  have hNorth : Northcott q := by
    refine ⟨fun B => ?_⟩
    exact Set.Finite.preimage hq_inj.injOn (Set.finite_Iic B)
  rw [residueField_card_eq_prime v₀]
  set p : ℕ := q v₀
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v₀).2
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const (p ^ k)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp htend
  let s : Finset (HeightOneSpectrum (RingOfIntegers ℚ)) := insert v₀ s₀
  have hs_eq : (∏ v ∈ s, loc v) (p ^ k) = E.LFunction (p ^ k) := by
    rw [hL_eq]
    exact hs₀ s (Finset.subset_insert v₀ s₀)
  rw [← hs_eq]
  have hsplit : ∏ v ∈ s, loc v = loc v₀ * ∏ v ∈ s.erase v₀, loc v := by
    rw [← Finset.mul_prod_erase s loc (Finset.mem_insert_self v₀ s₀)]
  have hother : ∀ (t : Finset (HeightOneSpectrum (RingOfIntegers ℚ))), v₀ ∉ t →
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

private lemma LFunction_sq_eq_one_of_hasMultiplicativeReduction (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (RingOfIntegers ℚ))
    (hmult : ((E.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ)) :
    (E.LFunction (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) : ℂ) ^ 2 = 1 := by
  have hval : E.LFunction (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) =
      PowerSeries.coeff 1
        ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
    simpa using LFunction_place_pow_eq E v 1
  rw [hval]
  unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  have hngood := hmult.not_hasGoodReduction
  simp only [hngood, hmult, ↓reduceIte]
  split_ifs with hsplit
  · have hcast : ((1 - Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) = 1 - PowerSeries.X := by
      simp
    rw [hcast, coeff_invOfUnit_one_sub_X]
    norm_num
  · have hcast : ((1 + Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) = 1 + PowerSeries.X := by
      simp
    rw [hcast, coeff_invOfUnit_one_add_X]
    norm_num

private lemma prime_mem (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ z ↔
      (z : v.adicCompletionIntegers ℚ) ∈ (maximalIdeal (v.adicCompletionIntegers ℚ)).asIdeal := by
  let R := v.adicCompletionIntegers ℚ
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (q : ℕ).Prime := ⟨q.2⟩
  let e₁ : R ≃+* ℤ_[q] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField R ≃+* ZMod q :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  change ((q : ℕ) : ℤ) ∣ z ↔ (z : R) ∈ IsLocalRing.maximalIdeal R
  rw [← IsLocalRing.residue_eq_zero_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd z q]
  constructor
  · intro hz
    apply e.injective
    simpa using hz
  · intro hz
    have he : e (IsLocalRing.residue R (z : R)) = 0 := by rw [hz, map_zero]
    simpa using he

private lemma rat_bound {R : Type} [CommRing R] [IsDedekindDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℚ K]
    (v : HeightOneSpectrum R) (x : ℚ) :
    v.valuation K (algebraMap ℚ K x) ≤ 1 ↔ (x.den : R) ∉ v.asIdeal := by
  have hd : (x.den : R) ≠ 0 := by
    intro h
    have hh := congrArg (algebraMap R K) h
    rw [map_natCast, map_zero] at hh
    haveI : CharZero K := algebraRat.charZero K
    exact (Nat.cast_ne_zero.mpr x.den_ne_zero) hh
  have hc : IsCoprime (x.den : R) (x.num : R) := by
    simpa only [Int.cast_natCast] using (x.isCoprime_num_den.symm.intCast (R := R))
  have hx : algebraMap ℚ K x =
      algebraMap R K (x.num : R) / algebraMap R K (x.den : R) := by
    simpa only [map_div₀, map_intCast, map_natCast] using
      congrArg (algebraMap ℚ K) x.num_div_den.symm
  rw [hx]
  exact v.valuation_div_le_one_iff K (x.num : R) hd
    (Ideal.IsPrime.notMem_of_isCoprime_of_mem hc)

section Minimal

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

private lemma scale_bound (E : WeierstrassCurve K) (hd : E.Δ ≠ 0) (hm : E.IsMinimal R)
    (C : VariableChange K) (hi : (C • E).IsIntegral R) :
    (maximalIdeal R).valuation K ((C.u⁻¹ : Kˣ) : K) ≤ 1 := by
  haveI : E.IsMinimal R := hm
  haveI : (C • E).IsIntegral R := hi
  have h : valuation_Δ_aux R (C • E) ≤ valuation_Δ_aux R ((1 : VariableChange K) • E) :=
    le_of_not_gt fun ht => ht.not_ge (hm.val_Δ_maximal.2 hi ht.le)
  rw [one_smul] at h
  have hv := Subtype.coe_le_coe.mpr h
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul, map_pow] at hv
  have hd' : 0 < (maximalIdeal R).valuation K E.Δ :=
    lt_of_le_of_ne zero_le (((maximalIdeal R).valuation K).ne_zero_iff.mpr hd).symm
  exact le_of_not_gt fun hu => hv.not_gt (lt_mul_of_one_lt_left hd' (one_lt_pow₀ hu (by decide)))

private lemma minimal_values (E : WeierstrassCurve K) (hd : E.Δ ≠ 0) (hm : E.IsMinimal R) :
    let v := (maximalIdeal R).valuation K
    v (E.minimal R).Δ = v E.Δ ∧ v (E.minimal R).c₄ = v E.c₄ := by
  intro v
  let C := (E.exists_isMinimal R).choose
  haveI : E.IsMinimal R := hm
  haveI hm' : (C • E).IsMinimal R := (E.exists_isMinimal R).choose_spec
  have hd' : (C • E).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) hd
  have h₁ := scale_bound E hd hm C (by infer_instance)
  have h₂ := scale_bound (C • E) hd' hm' C⁻¹ (by rw [inv_smul_smul]; infer_instance)
  change v (((C.u⁻¹)⁻¹ : Kˣ) : K) ≤ 1 at h₂
  rw [inv_inv] at h₂
  have hu : v ((C.u⁻¹ : Kˣ) : K) = 1 := by
    refine le_antisymm h₁ ?_
    calc
      1 = v ((C.u⁻¹ : Kˣ) : K) * v C.u.val := by rw [← map_mul, Units.inv_mul, map_one]
      _ ≤ v ((C.u⁻¹ : Kˣ) : K) := mul_le_of_le_one_right zero_le h₂
  change v (C • E).Δ = v E.Δ ∧ v (C • E).c₄ = v E.c₄
  constructor
  · rw [variableChange_Δ, map_mul, map_pow, hu, one_pow, one_mul]
  · rw [variableChange_c₄, map_mul, map_pow, hu, one_pow, one_mul]

end Minimal

set_option maxHeartbeats 800000 in
theorem barrier (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0)
    (hm : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ))
    (p : ℕ) [Fact p.Prime] (hp : (p : ℤ) ∣ W.Δ) (hz : (W.baseChange ℚ).LFunction p = 0) :
    (p : ℤ) ∣ W.c₄ ∧
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))
      [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (a b c : ℤ) (C : VariableChange L),
      C.u.val = p → C.r = a → C.s = b → C.t = c →
      (w.valuation L (C • W.baseChange L).a₁ ≤ 1 ∧ w.valuation L (C • W.baseChange L).a₂ ≤ 1 ∧
       w.valuation L (C • W.baseChange L).a₃ ≤ 1 ∧ w.valuation L (C • W.baseChange L).a₄ ≤ 1 ∧
       w.valuation L (C • W.baseChange L).a₆ ≤ 1) → False := by
  have hprime := (Fact.out : p.Prime)
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hprime⟩
  have hv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
    exact congrArg (fun z : Nat.Primes => z.val)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hprime⟩)
  let F := v.adicCompletion ℚ
  let R := v.adicCompletionIntegers ℚ
  let E := (W.baseChange ℚ).baseChange F
  let ν := (maximalIdeal R).valuation F
  have hmem (z : ℤ) : (p : ℤ) ∣ z ↔ (z : R) ∈ (maximalIdeal R).asIdeal := by
    simpa only [hv] using prime_mem v z
  have he : E.IsMinimal R := hm v
  have hn : E.Δ ≠ 0 := by
    have hq : E.Δ = algebraMap ℚ F (W.Δ : ℚ) := by
      simp [E, WeierstrassCurve.baseChange, map_Δ]
    rw [hq]
    exact (map_ne_zero_iff _ (algebraMap ℚ F).injective).mpr (by exact_mod_cast hd)
  constructor
  · by_contra hc
    have hbad : ν E.Δ < 1 := by
      have hD : E.Δ = algebraMap R F (W.Δ : R) := by
        simp [E, WeierstrassCurve.baseChange, map_Δ]
      rw [hD]
      exact ((maximalIdeal R).valuation_lt_one_iff_mem (K := F) _).mpr ((hmem W.Δ).mp hp)
    have hunit : ν E.c₄ = 1 := by
      have h4 : E.c₄ = algebraMap R F (W.c₄ : R) := by
        simp [E, WeierstrassCurve.baseChange, map_c₄]
      rw [h4]
      exact ((maximalIdeal R).valuation_eq_one_iff_notMem (K := F)).mpr ((hmem W.c₄).not.mp hc)
    obtain ⟨hD, h4⟩ := minimal_values E hn he
    have hmul : (E.minimal R).HasMultiplicativeReduction R :=
      ⟨hD.trans_lt hbad, h4.trans hunit⟩
    have h := LFunction_sq_eq_one_of_hasMultiplicativeReduction (W.baseChange ℚ) v hmul
    rw [residueField_card_eq_prime, hv, hz] at h
    norm_num at h
  · intro L _ _ _ w _ a b c C hu hr hs ht hb
    let Q : VariableChange ℚ :=
      ⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hprime.ne_zero), a, b, c⟩
    have hQ : Q.map (algebraMap ℚ L) = C := by
      apply VariableChange.ext
      · apply Units.ext
        change algebraMap ℚ L (p : ℚ) = C.u.val
        rw [map_natCast, hu]
      · change algebraMap ℚ L (a : ℚ) = C.r
        rw [map_intCast, hr]
      · change algebraMap ℚ L (b : ℚ) = C.s
        rw [map_intCast, hs]
      · change algebraMap ℚ L (c : ℚ) = C.t
        rw [map_intCast, ht]
    have hW : (W.baseChange ℚ).map (algebraMap ℚ L) = W.baseChange L := by
      ext <;> simp [WeierstrassCurve.baseChange]
    let X := Q • W.baseChange ℚ
    have hX : X.map (algebraMap ℚ L) = C • W.baseChange L := by
      unfold X
      rw [← map_variableChange, hQ, hW]
    rw [← hX] at hb
    have lift_coeff (x : ℚ) (hx : w.valuation L (algebraMap ℚ L x) ≤ 1) :
        ∃ r : R, algebraMap R F r = algebraMap ℚ F x := by
      apply exists_lift_of_le_one
      rw [rat_bound F (maximalIdeal R)]
      intro hden
      apply (rat_bound L w x).mp hx
      have hdiv : (p : ℤ) ∣ (x.den : ℤ) :=
        (hmem _).mpr (by simpa only [Int.cast_natCast] using hden)
      have hh := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (x.den : ℤ)).mp
        (Ideal.mem_span_singleton.mpr hdiv)
      simpa only [map_natCast] using hh
    let T := Q.map (algebraMap ℚ F)
    have hint : (T • E).IsIntegral R := by
      change (Q.map (algebraMap ℚ F) • (W.baseChange ℚ).map (algebraMap ℚ F)).IsIntegral R
      rw [map_variableChange]
      obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hb
      exact isIntegral_of_exists_lift R (W := X.map (algebraMap ℚ F))
        (lift_coeff X.a₁ h₁) (lift_coeff X.a₂ h₂) (lift_coeff X.a₃ h₃)
        (lift_coeff X.a₄ h₄) (lift_coeff X.a₆ h₆)
    have htiny : ν T.u.val < 1 := by
      have hT : T.u.val = algebraMap R F ((p : ℤ) : R) := by
        change algebraMap ℚ F (p : ℚ) = _
        rw [map_natCast, map_intCast, Int.cast_natCast]
      rw [hT]
      exact ((maximalIdeal R).valuation_lt_one_iff_mem (K := F) _).mpr
        ((hmem (p : ℤ)).mp (dvd_refl _))
    have bad := mul_lt_one_of_nonneg_of_lt_one_right (scale_bound E hn he T hint) zero_le htiny
    change ν ((T.u⁻¹ : Fˣ) : F) * ν T.u.val < 1 at bad
    rw [← map_mul, Units.inv_mul, map_one] at bad
    exact lt_irrefl _ bad

end MinimalBarrier

theorem prove : IntegralDescent.H1 := MinimalBarrier.barrier

end IntegralDescent.Barrier

namespace IntegralDescent.Improvetate

-- The point map is adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.

namespace TateNormal

open WeierstrassCurve

noncomputable section

section Transport

variable {K : Type} [Field K] (C : VariableChange K) (W : WeierstrassCurve K)

private def ptX (x : K) : K := (↑C.u⁻¹ : K) ^ 2 * (x - C.r)

private def ptY (x y : K) : K := (↑C.u⁻¹ : K) ^ 3 * (y - C.s * x + (C.s * C.r - C.t))

private lemma ptX_injective : Function.Injective (ptX C) := by
  intro x y he
  unfold ptX at he
  have h := mul_left_cancel₀ (pow_ne_zero 2 C.u⁻¹.ne_zero) he
  linear_combination h

private lemma ptY_injective (x : K) : Function.Injective (ptY C x) := by
  intro y z he
  unfold ptY at he
  have h := mul_left_cancel₀ (pow_ne_zero 3 C.u⁻¹.ne_zero) he
  linear_combination h

private lemma negY_pt (x y : K) :
    (C • W).toAffine.negY (ptX C x) (ptY C x y) = ptY C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, ptX, ptY, variableChange_a₁, variableChange_a₃]
  ring

private lemma addX_pt (x₁ x₂ ℓ : K) :
    (C • W).toAffine.addX (ptX C x₁) (ptX C x₂) (↑C.u⁻¹ * (ℓ - C.s)) =
      ptX C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, ptX, variableChange_a₁, variableChange_a₂]
  ring

private lemma addY_pt (x₁ x₂ y₁ ℓ : K) :
    (C • W).toAffine.addY (ptX C x₁) (ptX C x₂) (ptY C x₁ y₁) (↑C.u⁻¹ * (ℓ - C.s)) =
      ptY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, ptX, ptY, variableChange_a₁,
    variableChange_a₂, variableChange_a₃]
  ring

private lemma evalEval_polynomial_pt (x y : K) :
    (C • W).toAffine.polynomial.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆]
  ring

private lemma evalEval_polynomialX_pt (x y : K) :
    (C • W).toAffine.polynomialX.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 4 * (W.toAffine.polynomialX.evalEval x y
        + C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₂, variableChange_a₄]
  ring

private lemma evalEval_polynomialY_pt (x y : K) :
    (C • W).toAffine.polynomialY.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₃]
  ring

private lemma equation_pt_iff (x y : K) :
    (C • W).toAffine.Equation (ptX C x) (ptY C x y) ↔ W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, evalEval_polynomial_pt,
    (C.u⁻¹.isUnit.pow 6).mul_right_eq_zero]

private lemma nonsingular_pt_iff (x y : K) :
    (C • W).toAffine.Nonsingular (ptX C x) (ptY C x y) ↔ W.toAffine.Nonsingular x y := by
  rw [Affine.Nonsingular, Affine.Nonsingular, equation_pt_iff, evalEval_polynomialX_pt,
    evalEval_polynomialY_pt]
  simp only [ne_eq, (C.u⁻¹.isUnit.pow 4).mul_right_eq_zero, (C.u⁻¹.isUnit.pow 3).mul_right_eq_zero]
  refine and_congr_right fun _ => ?_
  by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
  · simp only [hY, mul_zero, add_zero, not_true_eq_false, or_false]
  · simp only [hY, not_false_eq_true, or_true]

variable [DecidableEq K]

private lemma slope_pt {x₁ x₂ y₁ y₂ : K} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (ptX C x₁) (ptX C x₂) (ptY C x₁ y₁) (ptY C x₂ y₂) =
      ↑C.u⁻¹ * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
  have hu' : (↑C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    obtain rfl : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : ptY C x₁ y₁ ≠ (C • W).toAffine.negY (ptX C x₁) (ptY C x₁ y₁) := by
      rw [negY_pt]
      exact fun h => hy (ptY_injective C x₁ h)
    have hB : W.toAffine.polynomialY.evalEval x₁ y₁ ≠ 0 := by
      rw [Affine.evalEval_polynomialY]
      intro h
      apply hy
      simp only [Affine.negY]
      linear_combination h
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl hy', Affine.slope_of_Y_ne_eq_evalEval rfl hy,
      evalEval_polynomialX_pt, evalEval_polynomialY_pt]
    field_simp <;> ring
  · have hx' : ptX C x₁ ≠ ptX C x₂ := fun h => hx (ptX_injective C h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hden : ptX C x₁ - ptX C x₂ = ↑C.u⁻¹ ^ 2 * (x₁ - x₂) := by simp only [ptX]; ring
    have hnum : ptY C x₁ y₁ - ptY C x₂ y₂ = ↑C.u⁻¹ ^ 3 * ((y₁ - y₂) - C.s * (x₁ - x₂)) := by
      simp only [ptY]; ring
    rw [hden, hnum]
    field_simp <;> ring

private def pointFun : W.toAffine.Point → (C • W).toAffine.Point
  | 0 => 0
  | .some x y h => .some (ptX C x) (ptY C x y) ((nonsingular_pt_iff C W x y).mpr h)

private def pointMap : W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := pointFun C W
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · rcases hxy with ⟨rfl, rfl⟩
        rw [Affine.Point.add_of_Y_eq rfl rfl]
        simp only [pointFun]
        exact (Affine.Point.add_of_Y_eq rfl (negY_pt C W x₁ y₂).symm).symm
      · have hxy' : ¬(ptX C x₁ = ptX C x₂ ∧ ptY C x₁ y₁ =
            (C • W).toAffine.negY (ptX C x₂) (ptY C x₂ y₂)) := by
          rintro ⟨hx, hy⟩
          obtain rfl := ptX_injective C hx
          rw [negY_pt] at hy
          exact hxy ⟨rfl, ptY_injective C x₁ hy⟩
        rw [Affine.Point.add_some hxy]
        simp only [pointFun]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq,
          slope_pt C W h₁.1 h₂.1 hxy, addX_pt, addY_pt]
        exact ⟨rfl, rfl⟩

private lemma transport_origin {x y : K} (h : W.toAffine.Nonsingular x y)
    (hr : C.r = x) (ht : C.t = y) (l : ℕ) (hp : l • Affine.Point.some x y h = 0) :
    ∃ h' : (C • W).toAffine.Nonsingular 0 0, l • Affine.Point.some _ _ h' = 0 := by
  have hx : ptX C x = 0 := by rw [ptX, hr, sub_self, mul_zero]
  have hy : ptY C x y = 0 := by rw [ptY, hr, ht]; ring
  have he : l • pointMap C W (Affine.Point.some _ _ h) = 0 := by
    rw [← map_nsmul, hp, map_zero]
  have him : ∃ h' : (C • W).toAffine.Nonsingular (ptX C x) (ptY C x y),
      l • Affine.Point.some _ _ h' = 0 := ⟨(nonsingular_pt_iff C W x y).mpr h, he⟩
  rwa [hx, hy] at him

end Transport

-- The tangent at P is not vertical, and it meets the cubic again
-- at a point whose abscissa differs from that of P.
private lemma tangent_data {K : Type} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) {x y : K} (h : W.toAffine.Nonsingular x y)
    (h₂ : (2 : ℕ) • Affine.Point.some _ _ h ≠ 0)
    (h₃ : (3 : ℕ) • Affine.Point.some _ _ h ≠ 0) :
    let m := W.toAffine.slope x x y y
    let B := W.a₂ - m * W.a₁ + 3 * x - m ^ 2
    let D := W.a₃ + x * W.a₁ + 2 * y
    B ≠ 0 ∧ D ≠ 0 ∧ m * D = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
  intro m B D
  have hy : y ≠ W.toAffine.negY x y := by
    intro he
    apply h₂
    rw [two_smul]
    exact Affine.Point.add_self_of_Y_eq he
  have hD : D ≠ 0 := by
    intro he
    apply hy
    unfold D at he
    unfold Affine.negY
    linear_combination he
  have hB : B ≠ 0 := by
    intro he
    have hx : W.toAffine.addX x x m = x := by
      unfold B at he
      unfold Affine.addX
      linear_combination -he
    have hs := Affine.nonsingular_add h h (fun hxy => hy hxy.2)
    have htwo := Affine.Point.add_self_of_Y_ne (h₁ := h) hy
    rcases (Affine.Point.X_eq_iff (h₁ := hs) (h₂ := h)).mp hx with heq | heq
    · have hh := htwo.trans heq
      exact Affine.Point.some_ne_zero h (add_left_cancel (hh.trans (add_zero _).symm))
    · apply h₃
      rw [show (3 : ℕ) = 2 + 1 by decide, add_smul, one_smul, two_smul,
        htwo.trans heq, neg_add_cancel]
  refine ⟨hB, hD, ?_⟩
  have hd : D = y - W.toAffine.negY x y := by unfold D Affine.negY; ring
  unfold m
  rw [Affine.slope_of_Y_ne rfl hy, ← hd, div_mul_cancel₀ _ hD]

theorem normal (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve K) (l : ℕ) (hl : l = 5 ∨ l = 7)
    (P : W.toAffine.Point) (hne : P ≠ 0) (ht : l • P = 0) :
    ∃ (C : VariableChange K) (b c : K), b ≠ 0 ∧
      C • W = ⟨1 - c, -b, -b, 0, 0⟩ ∧
      ∃ h : (C • W).toAffine.Nonsingular 0 0, l • Affine.Point.some _ _ h = 0 := by
  letI : Fact l.Prime := ⟨by rcases hl with rfl | rfl <;> decide⟩
  have ho : addOrderOf P = l := addOrderOf_eq_prime ht hne
  have small (n : ℕ) (hn : 0 < n) (hnl : n < l) : n • P ≠ 0 := by
    intro he
    have hd : addOrderOf P ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
    rw [ho] at hd
    exact hnl.not_ge (Nat.le_of_dvd hn hd)
  have h₂ := small 2 (by decide) (by omega)
  have h₃ := small 3 (by decide) (by omega)
  cases P with
  | zero => exact (hne rfl).elim
  | some x y h =>
    let m := W.toAffine.slope x x y y
    let B := W.a₂ - m * W.a₁ + 3 * x - m ^ 2
    let D := W.a₃ + x * W.a₁ + 2 * y
    obtain ⟨hB, hD, hm⟩ : B ≠ 0 ∧ D ≠ 0 ∧
        m * D = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y :=
      tangent_data W h h₂ h₃
    let u := Units.mk0 (D / B) (div_ne_zero hD hB)
    let C : VariableChange K := ⟨u, x, m, y⟩
    have hu : (u : K) * B = D := div_mul_cancel₀ _ hB
    have ha₂ : (C • W).a₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 u⁻¹.ne_zero) hB
    have ha₃ : (C • W).a₃ = (C • W).a₂ := by
      change (↑u⁻¹ : K) ^ 3 * D = (↑u⁻¹ : K) ^ 2 * B
      rw [← hu]
      linear_combination (↑u⁻¹ : K) ^ 2 * B * u.inv_mul
    have ha₄ : (C • W).a₄ = 0 := by
      rw [variableChange_a₄]
      refine mul_eq_zero.mpr (Or.inr ?_)
      dsimp only [C]
      unfold D at hm
      linear_combination -hm
    have ha₆ : (C • W).a₆ = 0 := by
      rw [variableChange_a₆]
      refine mul_eq_zero.mpr (Or.inr ?_)
      dsimp only [C]
      have he := (Affine.equation_iff ..).mp h.1
      linear_combination -he
    refine ⟨C, -(C • W).a₂, 1 - (C • W).a₁, neg_ne_zero.mpr ha₂, ?_,
      transport_origin C W h rfl rfl l ht⟩
    ext <;> simp only [sub_sub_cancel, neg_neg, ha₃, ha₄, ha₆]

end
end TateNormal

open WeierstrassCurve

namespace TateOrder

private lemma add_coordinates {K : Type} [Field K] [DecidableEq K]
    {E : WeierstrassCurve.Affine K} {x₁ y₁ x₂ y₂ X Y : K}
    (h₁ : E.Nonsingular x₁ y₁) (h₂ : E.Nonsingular x₂ y₂) (m : K)
    (hn : ¬(x₁ = x₂ ∧ y₁ = E.negY x₂ y₂)) (hs : E.slope x₁ x₂ y₁ y₂ = m)
    (hx : E.addX x₁ x₂ m = X) (hy : E.addY x₁ x₂ y₁ m = Y) :
    ∃ h : E.Nonsingular X Y,
      Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂ = Affine.Point.some _ _ h := by
  subst X
  subst Y
  subst m
  exact ⟨Affine.nonsingular_add h₁ h₂ hn, Affine.Point.add_some hn⟩

/-- The order of the marked point determines the parameters in Tate normal form. -/
theorem parameter (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve K) (b c : K) (hb : b ≠ 0) (he : W = ⟨1-c, -b, -b, 0, 0⟩)
    (l : ℕ) (hl : l = 5 ∨ l = 7) (h : W.toAffine.Nonsingular 0 0)
    (ht : l • Affine.Point.some _ _ h = 0) :
    ∃ t : K, W = if l = 5 then (⟨1-t, -t, -t, 0, 0⟩ : WeierstrassCurve K)
      else ⟨1-(t^2-t), -(t^3-t^2), -(t^3-t^2), 0, 0⟩ := by
  let P := Affine.Point.some _ _ h
  change l • P = 0 at ht
  have two : ∃ h₂ : W.toAffine.Nonsingular b (b*c), (2 : ℕ) • P = Affine.Point.some _ _ h₂ := by
    have hy : (0 : K) ≠ W.toAffine.negY 0 0 := by
      simpa [Affine.negY, toAffine, he] using hb.symm
    rw [two_smul]
    refine add_coordinates h h 0 (fun u => hy u.2) ?_ ?_ ?_
    · rw [Affine.slope_of_Y_ne rfl hy]
      simp [toAffine, he]
    · simp [Affine.addX, toAffine, he]
    · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, toAffine, he]
      ring
  obtain ⟨h₂, e₂⟩ := two
  have three : ∃ h₃ : W.toAffine.Nonsingular c (b-c), (3 : ℕ) • P = Affine.Point.some _ _ h₃ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_smul, one_smul, e₂]
    refine add_coordinates h₂ h c (fun u => hb u.1) ?_ ?_ ?_
    · rw [Affine.slope_of_X_ne hb, sub_zero, sub_zero]
      field_simp [hb] <;> ring
    · simp only [Affine.addX, toAffine, he]
      ring
    · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, toAffine, he]
      ring
  obtain ⟨h₃, e₃⟩ := three
  rcases hl with rfl | rfl
  · rw [show (5 : ℕ) = 2 + 3 from rfl, add_smul, e₂, e₃] at ht
    have e := eq_neg_of_add_eq_zero_left ht
    rw [Affine.Point.neg_some, Affine.Point.some.injEq] at e
    exact ⟨b, by rw [if_pos rfl, he, e.1]⟩
  · rw [show (7 : ℕ) = 3 + 1 + 3 from rfl, add_smul, add_smul, one_smul, e₃] at ht
    have e := eq_neg_of_add_eq_zero_left ht
    change Affine.Point.some _ _ h₃ + Affine.Point.some _ _ h = -Affine.Point.some _ _ h₃ at e
    have hc : c ≠ 0 := by
      intro hc
      have hy : b - c = W.toAffine.negY 0 0 := by simp [Affine.negY, toAffine, he, hc]
      rw [Affine.Point.add_of_Y_eq hc hy] at e
      exact (neg_ne_zero.mpr (Affine.Point.some_ne_zero h₃)) e.symm
    have hn : ¬(c = 0 ∧ b - c = W.toAffine.negY 0 0) := fun u => hc u.1
    rw [Affine.Point.add_some hn, Affine.Point.neg_some, Affine.Point.some.injEq] at e
    have eq := e.1
    let t := b / c
    have ht' : t * c = b := div_mul_cancel₀ _ hc
    have hs : (b-c) / c = t - 1 := by rw [sub_div, div_self hc]
    rw [Affine.slope_of_X_ne hc, sub_zero, sub_zero, hs] at eq
    simp only [Affine.addX, toAffine, he] at eq
    have ec : t^2 - t = c := by linear_combination eq + ht'
    have eb : t^3 - t^2 = b := by linear_combination t * ec + ht'
    exact ⟨t, by rw [if_neg (by decide : (7 : ℕ) ≠ 5), ec, eb, he]⟩

end TateOrder

namespace IntegralTate

open WeierstrassCurve IsLocalRing

private def five {R : Type} [CommRing R] (t : R) : WeierstrassCurve R :=
  ⟨1-t,-t,-t,0,0⟩

private def seven {R : Type} [CommRing R] (t : R) : WeierstrassCurve R :=
  ⟨1-(t^2-t),-(t^3-t^2),-(t^3-t^2),0,0⟩

private def fiveInv {R : Type} [CommRing R] (s : R) : WeierstrassCurve R :=
  ⟨s-1,-s,-s^2,0,0⟩

private def sevenInv {R : Type} [CommRing R] (s : R) : WeierstrassCurve R :=
  ⟨s^2-1+s,-(1-s)*s,-(1-s)*s^3,0,0⟩

section Roots
variable {F : Type} [Field F]

private lemma five_no_common_root (h : (5 : F) ≠ 0) (t : F) (hc : (five t).c₄ = 0) :
    (five t).Δ ≠ 0 := by
  have hd : (five t).Δ = t ^ 5 * (t ^ 2 - 11*t - 1) := by
    simp only [five,Δ,b₂,b₄,b₆,b₈]
    ring
  rw [hd]
  apply mul_ne_zero
  · apply pow_ne_zero
    intro ht
    subst t
    simp [five,c₄,b₂,b₄] at hc
  · intro ht
    apply h
    simp only [five,c₄,b₂,b₄] at hc
    linear_combination (122 - 11*t) * hc + (11*t^3 - 133*t^2 + 166*t + 117) * ht

private lemma seven_no_common_root (h : (7 : F) ≠ 0) (t : F) (hc : (seven t).c₄ = 0) :
    (seven t).Δ ≠ 0 := by
  have hd : (seven t).Δ = t ^ 7 * (t-1) ^ 7 * (t^3 - 8*t^2 + 5*t + 1) := by
    simp only [seven,Δ,b₂,b₄,b₆,b₈]
    ring
  rw [hd]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) ?_
  · intro ht
    subst t
    simp [seven,c₄,b₂,b₄] at hc
  · intro ht
    rw [sub_eq_zero.mp ht] at hc
    simp [seven,c₄,b₂,b₄] at hc
  · intro ht
    apply pow_ne_zero 2 h
    simp only [seven,c₄,b₂,b₄] at hc
    linear_combination (-444*t^2+3005*t+1710)*hc +
      (444*t^7-4781*t^6+12530*t^5-6853*t^4-693*t^3+6776*t^2-1540*t-1661)*ht

end Roots

variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]

private lemma coprime_of_units {a b : R} (h : IsUnit a ∨ IsUnit b) : IsCoprime a b := by
  rcases h with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · exact ⟨↑u⁻¹,0,by simp⟩
  · exact ⟨0,↑u⁻¹,by simp⟩

private lemma coprime_of_reduction (A : WeierstrassCurve R)
    (h : (A.map (residue R)).c₄ = 0 → (A.map (residue R)).Δ ≠ 0) : IsCoprime A.c₄ A.Δ := by
  rw [map_c₄,map_Δ] at h
  apply coprime_of_units
  rw [← residue_ne_zero_iff_isUnit,← residue_ne_zero_iff_isUnit]
  by_cases hc : residue R A.c₄ = 0
  · exact Or.inr (h hc)
  · exact Or.inl hc

private lemma parameters (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (t : K) :
    (∃ r : R, algebraMap R K r = t) ∨
      ∃ s : R, algebraMap R K s = t⁻¹ ∧ residue R s = 0 ∧ t ≠ 0 := by
  by_cases ht : ∃ r : R, algebraMap R K r = t
  · exact Or.inl ht
  right
  have hn : t ≠ 0 := fun h => ht ⟨0, by rw [h,map_zero]⟩
  have h1 : ¬ ValuationRing.valuation R K t ≤ 1 := fun h =>
    ht ((ValuationRing.mem_integer_iff R K t).mp ((Valuation.mem_integer_iff _ _).mpr h))
  have h2 := ((ValuationRing.valuation R K).val_le_one_or_val_inv_le_one t).resolve_left h1
  obtain ⟨s,hs⟩ := (ValuationRing.mem_integer_iff R K t⁻¹).mp
    ((Valuation.mem_integer_iff _ _).mpr h2)
  refine ⟨s,hs,?_,hn⟩
  by_contra hu
  obtain ⟨u,hu'⟩ := (residue_ne_zero_iff_isUnit s).mp hu
  apply ht
  refine ⟨↑u⁻¹,?_⟩
  have he : algebraMap R K (↑u⁻¹ : R) * t⁻¹ = 1 := by
    rw [← hs,← hu',← map_mul,Units.inv_mul,map_one]
  exact mul_right_cancel₀ (inv_ne_zero hn) (he.trans (mul_inv_cancel₀ hn).symm)

private lemma chart_five (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (t : K) (h : (5 : ResidueField R) ≠ 0) :
    ∃ (D : VariableChange K) (A : WeierstrassCurve R),
      D • five t = A.baseChange K ∧ IsCoprime A.c₄ A.Δ := by
  rcases parameters R K t with ⟨r,rfl⟩|⟨s,hs,hs₀,ht⟩
  · refine ⟨1,five r,?_,coprime_of_reduction _ ?_⟩
    · simp [five,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    · have hm : (five r).map (residue R) = five (residue R r) := by
        simp [five,WeierstrassCurve.map]
      rw [hm]
      exact five_no_common_root h _
  · let D : VariableChange K := ⟨Units.mk0 t ht,0,0,0⟩
    refine ⟨D,fiveInv s,?_,coprime_of_reduction _ ?_⟩
    · ext <;> simp [D,variableChange_def,Units.val_inv_eq_inv_val,five,fiveInv,
        WeierstrassCurve.baseChange,hs] <;> field_simp <;> ring
    · simp [fiveInv,c₄,b₂,b₄,hs₀]

private lemma chart_seven (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (t : K) (h : (7 : ResidueField R) ≠ 0) :
    ∃ (D : VariableChange K) (A : WeierstrassCurve R),
      D • seven t = A.baseChange K ∧ IsCoprime A.c₄ A.Δ := by
  rcases parameters R K t with ⟨r,rfl⟩|⟨s,hs,hs₀,ht⟩
  · refine ⟨1,seven r,?_,coprime_of_reduction _ ?_⟩
    · simp [seven,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    · have hm : (seven r).map (residue R) = seven (residue R r) := by
        simp [seven,WeierstrassCurve.map]
      rw [hm]
      exact seven_no_common_root h _
  · let D : VariableChange K := ⟨Units.mk0 (t^2) (pow_ne_zero _ ht),0,0,0⟩
    refine ⟨D,sevenInv s,?_,coprime_of_reduction _ ?_⟩
    · ext <;> simp [D,variableChange_def,Units.val_inv_eq_inv_val,seven,sevenInv,
        WeierstrassCurve.baseChange,hs] <;> field_simp <;> ring
    · simp [sevenInv,c₄,b₂,b₄,hs₀]

end IntegralTate

namespace TateImprove

open NumberField IsDedekindDomain WeierstrassCurve
open scoped WithZero

private lemma fixed_preimage (E : WeierstrassCurve ℚ) {L : Type}
    [Field L] [CharZero L] [DecidableEq L] (H : Subgroup (L ≃ₐ[ℚ] L))
    (P : (E.baseChange L).toAffine.Point)
    (hf : ∀ σ ∈ H, Affine.Point.map (W' := E.toAffine) σ.toAlgHom P = P) :
    P ∈ (Affine.Point.map (W' := E.toAffine) (IntermediateField.fixedField H).val.toRingHom.toRatAlgHom).range := by
  rcases P with (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  · have hxy (σ : L ≃ₐ[ℚ] L) (hσ : σ ∈ H) : σ x = x ∧ σ y = y := by
      have he := hf σ hσ
      rw [Affine.Point.map_some, Affine.Point.some.injEq] at he
      exact he
    let D := IntermediateField.fixedField H
    let a : D := ⟨x, (IntermediateField.mem_fixedField_iff H x).mpr fun σ hs => (hxy σ hs).1⟩
    let b : D := ⟨y, (IntermediateField.mem_fixedField_iff H y).mpr fun σ hs => (hxy σ hs).2⟩
    have hd : (E.baseChange D).toAffine.Nonsingular a b :=
      (E.toAffine.baseChange_nonsingular D.val.toRingHom.toRatAlgHom.injective a b).mp h
    exact ⟨.some a b hd, rfl⟩

/-- The inclusion of the fixed field reflects the order of the marked point. -/
private lemma descend (W : WeierstrassCurve ℤ) {L : Type} [Field L] [CharZero L]
    [DecidableEq L] (H : Subgroup (L ≃ₐ[ℚ] L)) (l : ℕ)
    (P : ((W.baseChange ℚ).baseChange L).toAffine.Point) (hp : P ≠ 0) (ht : l • P = 0)
    (hf : ∀ σ ∈ H, Affine.Point.map (W' := (W.baseChange ℚ).toAffine) σ.toAlgHom P = P) :
    let D := IntermediateField.fixedField H
    ∃ Q : (W.baseChange D).toAffine.Point, Q ≠ 0 ∧ l • Q = 0 := by
  intro D
  have hb : (W.baseChange ℚ).baseChange D = W.baseChange D := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg W.map (Subsingleton.elim _ _)
  rw [← hb]
  obtain ⟨Q, he⟩ := fixed_preimage (W.baseChange ℚ) H P hf
  refine ⟨Q, ?_, ?_⟩
  · intro hQ
    apply hp
    rw [← he, hQ, map_zero]
  · apply Affine.Point.map_injective (W' := (W.baseChange ℚ).toAffine)
      D.val.toRingHom.toRatAlgHom
    rw [map_nsmul, he, ht, map_zero]

private lemma chart (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (v : Valuation K ℤᵐ⁰) (W : WeierstrassCurve K) (l : ℕ) (hl : l = 5 ∨ l = 7)
    (hu : (l : IsLocalRing.ResidueField v.valuationSubring) ≠ 0)
    (P : W.toAffine.Point) (hp : P ≠ 0) (ht : l • P = 0) :
    ∃ (C : VariableChange K) (A : WeierstrassCurve v.valuationSubring),
      C • W = A.baseChange K ∧ IsCoprime A.c₄ A.Δ := by
  obtain ⟨C,b,c,hb,he,h,ho⟩ := TateNormal.normal K W l hl P hp ht
  obtain ⟨t,ht'⟩ := TateOrder.parameter K (C • W) b c hb he l hl h ho
  have aux : ∃ (U : VariableChange K) (A : WeierstrassCurve v.valuationSubring),
      U • (C • W) = A.baseChange K ∧ IsCoprime A.c₄ A.Δ := by
    rw [ht']
    rcases hl with rfl | rfl
    · rw [if_pos rfl]
      exact IntegralTate.chart_five v.valuationSubring K t
        (by simpa only [Nat.cast_ofNat] using hu)
    · rw [if_neg (by decide : (7 : ℕ) ≠ 5)]
      exact IntegralTate.chart_seven v.valuationSubring K t
        (by simpa only [Nat.cast_ofNat] using hu)
  obtain ⟨U,A,ha,hcop⟩ := aux
  exact ⟨U*C, A, (mul_smul U C W).trans ha, hcop⟩

/-- A scale of valuation at least one would leave both invariants in the
maximal ideal, contradicting the coprimality on the integral chart. -/
private lemma strict_scale (W : WeierstrassCurve ℤ) (p : ℕ) (hd : (p : ℤ) ∣ W.Δ)
    (hc : (p : ℤ) ∣ W.c₄) {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    (hp : v (p : K) < 1) (C : VariableChange K) (A : WeierstrassCurve v.valuationSubring)
    (he : C • W.baseChange K = A.baseChange K) (hcop : IsCoprime A.c₄ A.Δ) :
    v C.u.val < 1 := by
  let R := v.valuationSubring
  have small (x : ℤ) (hx : (p : ℤ) ∣ x) : v (algebraMap ℤ K x) < 1 := by
    obtain ⟨n,rfl⟩ := hx
    have hn : v (algebraMap ℤ K n) ≤ 1 := by
      rw [IsScalarTower.algebraMap_apply ℤ R K n]
      exact (algebraMap ℤ R n).property
    rw [map_mul, map_natCast, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hn) hp
  by_contra h
  have hu : v (↑(C.u⁻¹) : K) ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, Valuation.map_inv]
    exact inv_le_one_of_one_le₀ (not_lt.mp h)
  have hc' : v (A.baseChange K).c₄ < 1 := by
    rw [← he]
    simp only [variableChange_c₄, Units.val_pow_eq_pow_val, Valuation.map_mul,
      Valuation.map_pow, WeierstrassCurve.baseChange, map_c₄]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)) (small _ hc)
  have hd' : v (A.baseChange K).Δ < 1 := by
    rw [← he]
    simp only [variableChange_Δ, Units.val_pow_eq_pow_val, Valuation.map_mul,
      Valuation.map_pow, WeierstrassCurve.baseChange, map_Δ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)) (small _ hd)
  rw [WeierstrassCurve.baseChange, map_c₄] at hc'
  rw [WeierstrassCurve.baseChange, map_Δ] at hd'
  have vanishes (x : R) (hx : v (algebraMap R K x) < 1) : IsLocalRing.residue R x = 0 :=
    (IsLocalRing.residue_eq_zero_iff (R := R) x).mpr
      ((Valuation.mem_maximalIdeal_iff (v := v)).mpr hx)
  have bad := hcop.map (IsLocalRing.residue R)
  rw [vanishes A.c₄ hc', vanishes A.Δ hd'] at bad
  exact not_isCoprime_zero_zero bad

/-- Prime-to-residue-characteristic torsion of order five or seven fixed by
inertia gives an improved integral equation over the inertia field. -/
theorem improve (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hd : (p : ℤ) ∣ W.Δ) (hc : (p : ℤ) ∣ W.c₄) (l : ℕ) (hl : l = 5 ∨ l = 7)
    (hne : p ≠ l) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (P : ((W.baseChange ℚ).baseChange L).toAffine.Point) (hp : P ≠ 0) (ht : l • P = 0)
    (hf : ∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L),
      Affine.Point.map (W' := (W.baseChange ℚ).toAffine) σ.toAlgHom P = P) :
    let D := IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[ℚ] L))
    let v := w.valuation L
    let j := D.val.toRingHom
    ∃ C : VariableChange D, v (j C.u.val) < 1 ∧
      v (j (C • W.baseChange D).a₁) ≤ 1 ∧ v (j (C • W.baseChange D).a₂) ≤ 1 ∧
      v (j (C • W.baseChange D).a₃) ≤ 1 ∧ v (j (C • W.baseChange D).a₄) ≤ 1 ∧
      v (j (C • W.baseChange D).a₆) ≤ 1 := by
  intro D v j
  let q := v.comap j
  let R := q.valuationSubring
  have hq : q (p : D) < 1 := by
    have hm := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hm
    have h := (w.valuation_lt_one_iff_mem (K := L) (p : 𝓞 L)).mpr hm
    simpa only [q, v, Valuation.comap_apply, map_natCast] using h
  haveI : CharP (IsLocalRing.ResidueField R) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast (IsLocalRing.residue R), IsLocalRing.residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff (v := q)).mpr
    change q (algebraMap R D (p : R)) < 1
    rwa [map_natCast]
  have hprime : l.Prime := by rcases hl with rfl | rfl <;> decide
  have hu := CharP.cast_ne_zero_of_ne_of_prime (IsLocalRing.ResidueField R) hprime hne
  obtain ⟨Q,hQ,ho⟩ := descend W (w.asIdeal.inertia (L ≃ₐ[ℚ] L)) l P hp ht hf
  obtain ⟨C,A,he,hcop⟩ := chart D q (W.baseChange D) l hl hu Q hQ ho
  refine ⟨C, strict_scale W p hd hc q hq C A he hcop, ?_⟩
  rw [he]
  exact ⟨A.a₁.property, A.a₂.property, A.a₃.property, A.a₄.property, A.a₆.property⟩

end TateImprove

theorem prove : IntegralDescent.H2 := TateImprove.improve

end IntegralDescent.Improvetate

namespace IntegralDescent.Arithmeticdigits

namespace InertiaGap

open NumberField IsDedekindDomain
open scoped WithZero

private lemma inertia_card (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (G : Type) [Group G] [Finite G] [MulSemiringAction G L]
    [IsGaloisGroup G K L] (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    Nat.card (Q.inertia G) = Q.ramificationIdx (𝓞 K) := by
  haveI : IsGaloisGroup G (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 L) K L
  haveI : Finite ((𝓞 K) ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact (Ideal.card_inertia_eq_ramificationIdxIn (G := G) v.asIdeal Q).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q G)

/-- Inertia has the full ramification index over its own fixed field. -/
private lemma same_index (u : HeightOneSpectrum ℤ) (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver u.asIdeal] :
    let D := IntermediateField.fixedField (Q.inertia (L ≃ₐ[ℚ] L))
    ∃ q : HeightOneSpectrum (𝓞 D), Q.LiesOver q.asIdeal ∧
      Q.ramificationIdx (𝓞 D) = Q.ramificationIdx ℤ := by
  intro D
  let H := Q.inertia (L ≃ₐ[ℚ] L)
  haveI : IsGaloisGroup H D L := IsGaloisGroup.subgroup (L ≃ₐ[ℚ] L) ℚ L H
  let r := Q.under (𝓞 D)
  haveI hQ : Q.LiesOver r := ⟨rfl⟩
  haveI hr : r.LiesOver u.asIdeal := Ideal.LiesOver.tower_bot Q r u.asIdeal
  let q : HeightOneSpectrum (𝓞 D) :=
    ⟨r, Ideal.isPrime_of_liesOver Q r, Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot r⟩
  haveI : Q.LiesOver q.asIdeal := hQ
  refine ⟨q, hQ, ?_⟩
  calc
    _ = Nat.card (Q.inertia H) := (inertia_card D L H q Q).symm
    _ = Nat.card H := Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (show H ≤ H from le_rfl)).toEquiv
    _ = _ := by
      haveI : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
        IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
      haveI : Finite (ℤ ⧸ u.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient u.ne_bot
      exact (Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) u.asIdeal Q).trans
        (Ideal.ramificationIdxIn_eq_ramificationIdx u.asIdeal Q (L ≃ₐ[ℚ] L))

private lemma step_down (a : ℤᵐ⁰) (ha : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | h
  · exact zero_le
  have ht : WithZero.log a < 0 :=
    (WithZero.log_lt_iff_lt_exp h).mpr (by simpa using ha)
  exact (WithZero.log_le_iff_le_exp h).mp (by omega)

/-- The prime is a uniformiser on the inertia field, even when the original
valuation on L is ramified. -/
theorem gap (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    let v := w.valuation L
    let D := IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[ℚ] L))
    v (p : L) < 1 ∧ ∀ z : D, v (z : L) < 1 → v (z : L) ≤ v (p : L) := by
  intro v D
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  let u : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp,
      Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero⟩
  haveI : w.asIdeal.LiesOver u.asIdeal :=
    inferInstanceAs (w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
  obtain ⟨q, hq, he⟩ := same_index u L w.asIdeal
  have hvp : v (p : L) = WithZero.exp (-1 : ℤ) ^ w.asIdeal.ramificationIdx ℤ := by
    have h := HeightOneSpectrum.intValuation_liesOver u w (p : ℤ)
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ u.ne_bot,
      u.intValuation_singleton hp.ne_zero rfl, ← w.valuation_of_algebraMap (K := L)] at h
    simpa only [v, map_natCast] using h.symm
  have hne := (w.asIdeal.ramificationIdx_pos ℤ).ne'
  rw [hvp]
  constructor
  · apply pow_lt_one₀ zero_le _ hne
    simpa using WithZero.exp_lt_exp.mpr (show (-1 : ℤ) < 0 by decide)
  · intro z hz
    have hz' : v (z : L) = q.valuation D z ^ w.asIdeal.ramificationIdx ℤ := by
      have h := HeightOneSpectrum.valuation_liesOver L q w z
      rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ q.ne_bot, he] at h
      exact h.symm
    rw [hz'] at hz ⊢
    exact pow_le_pow_left₀ zero_le (step_down _ ((pow_lt_one_iff_of_nonneg zero_le hne).mp hz)) _

end InertiaGap

namespace FrobValuation

open NumberField IsDedekindDomain
open scoped Pointwise

/-- An automorphism fixing a prime preserves membership in every power of
that prime, hence preserves the normalised valuation on the domain. -/
private lemma int_value {R G : Type} [CommRing R] [IsDedekindDomain R] [Group G]
    [MulSemiringAction G R] (w : HeightOneSpectrum R) (τ : G)
    (ht : τ • w.asIdeal = w.asIdeal) (x : R) :
    w.intValuation (τ • x) = w.intValuation x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have hy : τ • x ≠ 0 := by
    intro h
    apply hx
    simpa using congrArg (fun y : R => τ⁻¹ • y) h
  have hm (n : ℕ) :
      w.intValuation (τ • x) ≤ WithZero.exp (-(n : ℤ)) ↔
        w.intValuation x ≤ WithZero.exp (-(n : ℤ)) := by
    rw [w.intValuation_le_pow_iff_mem, w.intValuation_le_pow_iff_mem]
    simpa only [smul_pow', ht] using
      (Ideal.smul_mem_pointwise_smul_iff (a := τ) (S := w.asIdeal ^ n) (x := x))
  apply le_antisymm
  · rw [w.intValuation_eq_exp_neg_multiplicity hx]
    exact (hm _).mpr (w.intValuation_eq_exp_neg_multiplicity hx).le
  · rw [w.intValuation_eq_exp_neg_multiplicity hy]
    exact (hm _).mp (w.intValuation_eq_exp_neg_multiplicity hy).le

theorem exists_frob (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) [Fact p.Prime] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    let v := w.valuation L
    ∃ σ : L →+* L, (∀ x : L, v (σ x) = v x) ∧
      (∀ z : L, v z ≤ 1 → v (σ z - z ^ p) < 1) := by
  intro v
  haveI : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let τ := arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
  have hτ : IsArithFrobAt ℤ τ w.asIdeal :=
    IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
  have ht : τ • w.asIdeal = w.asIdeal :=
    MulAction.mem_stabilizer_iff.mp (IsArithFrobAt.mem_stabilizer hτ)
  let σ : L →+* L := τ.toAlgHom.toRingHom
  let ι := algebraMap (𝓞 L) L
  have hσ (x : 𝓞 L) : σ (ι x) = ι (τ • x) := rfl
  have hint (x : 𝓞 L) : v (σ (ι x)) = v (ι x) := by
    rw [hσ]
    exact (w.valuation_of_algebraMap (K := L) (τ • x)).trans
      ((int_value w τ ht x).trans (w.valuation_of_algebraMap (K := L) x).symm)
  have hv (x : L) : v (σ x) = v x := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 L) x
    change v (σ (ι a / ι b)) = v (ι a / ι b)
    rw [map_div₀, v.map_div, v.map_div, hint, hint]
  refine ⟨σ, hv, ?_⟩
  have hp : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = p := by
    rw [← Ideal.over_def w.asIdeal (Ideal.span {(p : ℤ)}),
      Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hc (x : 𝓞 L) : v (σ (ι x) - ι x ^ p) < 1 := by
    have hf := hτ x
    rw [hp] at hf
    change τ • x - x ^ p ∈ w.asIdeal at hf
    rw [hσ, ← map_pow, ← map_sub]
    exact (w.valuation_lt_one_iff_mem (K := L) _).mpr hf
  intro z hz
  obtain ⟨a, ⟨d, hd⟩, ha⟩ := w.exists_primeCompl_mul_eq_of_integer z hz
  change z * ι d = ι a at ha
  have hunit : v (ι d) = 1 := (w.valuation_eq_one_iff_notMem (K := L)).mpr hd
  have hsmall : v (z ^ p * (σ (ι d) - ι d ^ p)) < 1 := by
    rw [v.map_mul, v.map_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one₀ zero_le hz) zero_le (hc d)
  have h := v.map_sub_lt (hc a) hsmall
  rw [← ha, map_mul, mul_pow, mul_sub, sub_sub_sub_cancel_right, ← sub_mul,
    v.map_mul, hv, hunit, mul_one] at h
  exact h

end FrobValuation

namespace FrobDigits

open scoped WithZero

private lemma digit {L : Type} [Field L] (v : Valuation L ℤᵐ⁰)
    (p : ℕ) [Fact p.Prime] (hp : v (p : L) < 1)
    (x : L) (hx : v x ≤ 1) (hf : v (x ^ p - x) < 1) :
    ∃ a : ℤ, v (x - a) < 1 := by
  let k := IsLocalRing.ResidueField v.valuationSubring
  let ρ : v.valuationSubring →+* k := IsLocalRing.residue v.valuationSubring
  let y : v.valuationSubring := ⟨x, hx⟩
  have h₀ (t : v.valuationSubring) : ρ t = 0 ↔ v (algebraMap v.valuationSubring L t) < 1 :=
    (IsLocalRing.residue_eq_zero_iff t).trans v.mem_maximalIdeal_iff
  haveI : CharP k p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast ρ p, h₀, map_natCast]
    exact hp
  have hy : ρ y ^ p = ρ y := by
    rw [← sub_eq_zero, ← map_pow ρ y p, ← map_sub, h₀, map_sub, map_pow]
    exact hf
  obtain ⟨a, ha⟩ := (mem_bot_iff_intCast p k).mp
    ((Subfield.mem_bot_iff_pow_eq_self k p).mpr hy)
  have h : ρ (y - a) = 0 := by rw [map_sub, map_intCast, ha, sub_self]
  rw [h₀, map_sub, map_intCast] at h
  exact ⟨a, h⟩

/-- Subtraction of an integer digit and division by the rational prime stay
inside the smaller field, even when the endomorphism is only defined upstairs. -/
theorem approx (D L : Type) [Field D] [CharZero D] [Field L] [CharZero L]
    (j : D →+* L) (v : Valuation L ℤᵐ⁰) (σ : L →+* L) (p : ℕ) [Fact p.Prime]
    (hp : v (p : L) < 1)
    (gap : ∀ z : D, v (j z) < 1 → v (j z) ≤ v (p : L))
    (fr : ∀ z : L, v z ≤ 1 → v (σ z - z ^ p) < 1)
    (n : ℕ) (z : D) (hz : v (j z) ≤ 1)
    (h : v (σ (j z) - j z) ≤ v (p : L) ^ n) :
    ∃ a : ℤ, v (j z - a) ≤ v (p : L) ^ n := by
  have hp₀ : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpv : 0 < v (p : L) := v.pos_iff.mpr hp₀
  induction n generalizing z with
  | zero => exact ⟨0, by simpa using hz⟩
  | succ n ih =>
    have ht := h.trans_lt (pow_lt_one₀ hpv.le hp (Nat.succ_ne_zero n))
    have hf := v.map_sub_lt ht (fr _ hz)
    rw [sub_sub_sub_cancel_left] at hf
    obtain ⟨a, ha⟩ := digit v p hp (j z) hz hf
    let y := (z - (a : D)) / (p : D)
    have hy : j y = (j z - a) / (p : L) := by
      simp only [y, map_div₀, map_sub, map_intCast, map_natCast]
    have hy₁ : v (j y) ≤ 1 := by
      rw [hy, v.map_div, div_le_one₀ hpv]
      have hd : v (j (z - a)) < 1 := by rw [map_sub, map_intCast]; exact ha
      simpa only [map_sub, map_intCast] using gap _ hd
    have hy₂ : v (σ (j y) - j y) ≤ v (p : L) ^ n := by
      rw [hy, map_div₀ σ, map_sub σ, map_intCast σ, map_natCast σ, ← sub_div,
        sub_sub_sub_cancel_right, v.map_div, div_le_iff₀ hpv]
      rwa [pow_succ] at h
    obtain ⟨b, hb⟩ := ih y hy₁ hy₂
    refine ⟨a + b * (p : ℤ), ?_⟩
    have he : j z - ((a + b * (p : ℤ) : ℤ) : L) = (j y - b) * (p : L) := by
      rw [hy, sub_mul, div_mul_cancel₀ _ hp₀]
      push_cast
      ring
    rw [he, map_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right hb hpv.le

end FrobDigits

theorem prove : IntegralDescent.H3 := by
  intro p _ L _ _ _ w _
  obtain ⟨hp,gap⟩ := InertiaGap.gap p L w
  obtain ⟨σ,he,hf⟩ := FrobValuation.exists_frob L p w
  let D := IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[ℚ] L))
  exact ⟨hp,gap,σ,he,FrobDigits.approx D L D.val.toRingHom (w.valuation L) σ p hp gap hf⟩

end IntegralDescent.Arithmeticdigits

namespace IntegralDescent.Descendchange

/-!
# Weighted descent of integral changes of variables

First decrease the scale to the rational prime. Comparing the resulting
model to its Frobenius conjugate gives bounds for the three differences.
The last difference includes a cross term. Subtracting the product of
the integral approximation to the slope and the abscissa puts it into
the required form.
-/

namespace UnramifiedBounds

open WeierstrassCurve
open scoped WithZero

section

variable {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)

private lemma prod_le {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [v.map_mul]
  exact mul_le_one₀ hx zero_le hy

private lemma power_le {x : K} (hx : v x ≤ 1) (n : ℕ) : v (x ^ n) ≤ 1 := by
  rw [v.map_pow]
  exact pow_le_one₀ zero_le hx

private lemma invariants (W : WeierstrassCurve K)
    (h : v W.a₁ ≤ 1 ∧ v W.a₂ ≤ 1 ∧ v W.a₃ ≤ 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1) :
    v W.b₄ ≤ 1 ∧ v W.b₆ ≤ 1 ∧ v W.b₈ ≤ 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  have two : v (2 : K) ≤ 1 := ofNat_mem v.integer 2
  have four : v (4 : K) ≤ 1 := ofNat_mem v.integer 4
  refine ⟨?_, ?_, ?_⟩
  · rw [b₄]
    exact v.map_add_le (prod_le v two h₄) (prod_le v h₁ h₃)
  · rw [b₆]
    exact v.map_add_le (power_le v h₃ 2) (prod_le v four h₆)
  · rw [b₈]
    have hsum := v.map_add_le (prod_le v (power_le v h₁ 2) h₆)
      (prod_le v (prod_le v four h₂) h₆)
    have hdiff := v.map_sub_le hsum (prod_le v (prod_le v h₁ h₃) h₄)
    exact v.map_sub_le (v.map_add_le hdiff (prod_le v h₂ (power_le v h₃ 2))) (power_le v h₄ 2)

private lemma quartic {x a b c : K} (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (h : x ^ 4 = a * x ^ 2 + b * x + c) : v x ≤ 1 := by
  by_contra! hx
  have hlt : v (a * x ^ 2 + b * x + c) < v x ^ 4 := by
    apply v.map_add_lt
    · apply v.map_add_lt
      · rw [v.map_mul, v.map_pow]
        exact mul_lt_of_le_one_of_lt ha (pow_lt_pow_right₀ hx (by decide : 2 < 4))
      · rw [v.map_mul]
        exact mul_lt_of_le_one_of_lt hb (lt_self_pow₀ hx (by decide : 1 < 4))
    · exact hc.trans_lt (one_lt_pow₀ hx (by decide : (4 : ℕ) ≠ 0))
  rw [← h, v.map_pow] at hlt
  exact lt_irrefl _ hlt

private lemma quadratic {x a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (h : x ^ 2 = b - a * x) : v x ≤ 1 := by
  by_contra! hx
  have hlt : v (b - a * x) < v x ^ 2 := by
    apply v.map_sub_lt
    · exact hb.trans_lt (one_lt_pow₀ hx (by decide : (2 : ℕ) ≠ 0))
    · rw [v.map_mul]
      exact mul_lt_of_le_one_of_lt ha (lt_self_pow₀ hx (by decide : 1 < 2))
  rw [← h, v.map_pow] at hlt
  exact lt_irrefl _ hlt

end

/-- A change of variables of unit scale between integral equations has integral
translation parameters, including in residue characteristics two and three. -/
theorem bounds (K : Type) [Field K] (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (C : VariableChange K) (hu : v C.u.val ≤ 1)
    (h : v E.a₁ ≤ 1 ∧ v E.a₂ ≤ 1 ∧ v E.a₃ ≤ 1 ∧ v E.a₄ ≤ 1 ∧ v E.a₆ ≤ 1)
    (h' : v (C • E).a₁ ≤ 1 ∧ v (C • E).a₂ ≤ 1 ∧ v (C • E).a₃ ≤ 1 ∧
      v (C • E).a₄ ≤ 1 ∧ v (C • E).a₆ ≤ 1) :
    v C.r ≤ 1 ∧ v C.s ≤ 1 ∧ v C.t ≤ 1 := by
  obtain ⟨hb₄, hb₆, hb₈⟩ := invariants v E h
  obtain ⟨_, hb₆', hb₈'⟩ := invariants v (C • E) h'
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  obtain ⟨_, h₂', _, _, h₆'⟩ := h'
  have cancel (n : ℕ) (x : K) : C.u.val ^ n * ((C.u⁻¹).val ^ n * x) = x := by
    rw [← mul_assoc, ← mul_pow, C.u.mul_inv, one_pow, one_mul]
  -- Subtract the transformed b₈ equation from r times the b₆ equation.
  -- The cubic terms cancel and the coefficient of r⁴ is 4 - 3.
  have hr : v C.r ≤ 1 := by
    have two : v (2 : K) ≤ 1 := ofNat_mem v.integer 2
    have hb := v.map_add_le (prod_le v two hb₆) (prod_le v (power_le v hu 6) hb₆')
    have hc := v.map_sub_le hb₈ (prod_le v (power_le v hu 8) hb₈')
    apply quartic v hb₄ hb hc
    simp only [variableChange_b₆, variableChange_b₈, Units.val_pow_eq_pow_val, cancel]
    ring
  have hs : v C.s ≤ 1 := by
    have three : v (3 : K) ≤ 1 := ofNat_mem v.integer 3
    have hb := v.map_sub_le (v.map_add_le h₂ (prod_le v three hr))
      (prod_le v (power_le v hu 2) h₂')
    apply quadratic v h₁ hb
    simp only [variableChange_a₂, Units.val_pow_eq_pow_val, cancel]
    ring
  refine ⟨hr, hs, ?_⟩
  have ha := v.map_add_le h₃ (prod_le v hr h₁)
  have hsum := v.map_add_le (v.map_add_le h₆ (prod_le v hr h₄))
    (prod_le v (power_le v hr 2) h₂)
  have hb := v.map_sub_le (v.map_add_le hsum (power_le v hr 3))
    (prod_le v (power_le v hu 6) h₆')
  apply quadratic v ha hb
  simp only [variableChange_a₆, Units.val_pow_eq_pow_val, cancel]
  ring

end UnramifiedBounds

namespace DigitImprove

open scoped WithZero

/-- After approximating the shear to first order, the shifted translation
has an ordinary third-order Frobenius congruence. -/
theorem improve (D L : Type) [Field D] [CharZero D] [Field L] [CharZero L]
    (j : D →+* L) (v : Valuation L ℤᵐ⁰) (σ : L →+* L) (p : ℕ) [Fact p.Prime]
    (hp : v (p : L) < 1)
    (approx : ∀ (n : ℕ) (z : D), v (j z) ≤ 1 →
      v (σ (j z) - j z) ≤ v (p : L) ^ n → ∃ a : ℤ, v (j z - a) ≤ v (p : L) ^ n)
    (r s t : D) (hr : v (j r) ≤ 1) (hs : v (j s) ≤ 1) (ht : v (j t) ≤ 1)
    (fr : v (σ (j r) - j r) ≤ v (p : L) ^ 2)
    (fs : v (σ (j s) - j s) ≤ v (p : L))
    (ft : v (σ (j t) - j t - j s * (σ (j r) - j r)) ≤ v (p : L) ^ 3) :
    ∃ a b c : ℤ, v ((a : L) - j r) ≤ v (p : L) ^ 2 ∧
      v ((b : L) - j s) ≤ v (p : L) ∧
      v ((c : L) - j t - j s * ((a : L) - j r)) ≤ v (p : L) ^ 3 := by
  obtain ⟨a, ha⟩ := approx 2 r hr fr
  obtain ⟨b, hb⟩ := approx 1 s hs (by simpa only [pow_one] using fs)
  rw [pow_one] at hb
  have hb₁ : v (b : L) ≤ 1 := by
    have h := v.map_sub_le hs (hb.trans hp.le)
    rwa [sub_sub_cancel] at h
  have correction (x : L) (hx : v x ≤ v (p : L) ^ 2) :
      v ((j s - b) * x) ≤ v (p : L) ^ 3 := by
    rw [v.map_mul, pow_succ' _ 2]
    exact mul_le_mul hb hx zero_le zero_le
  let z := t - (b : D) * r
  have hz : j z = j t - (b : L) * j r := by
    simp only [z, map_sub, map_mul, map_intCast]
  have hz₁ : v (j z) ≤ 1 := by
    rw [hz]
    apply v.map_sub_le ht
    rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le hb₁).trans hr
  have hz₂ : v (σ (j z) - j z) ≤ v (p : L) ^ 3 := by
    have he : σ (j z) - j z = (σ (j t) - j t - j s * (σ (j r) - j r)) +
        (j s - b) * (σ (j r) - j r) := by
      rw [hz, map_sub σ, map_mul σ, map_intCast σ]
      ring
    rw [he]
    exact v.map_add_le ft (correction _ fr)
  obtain ⟨c, hc⟩ := approx 3 z hz₁ hz₂
  refine ⟨a, b, c + b * a, ?_, ?_, ?_⟩
  · rwa [v.map_sub_swap]
  · rwa [v.map_sub_swap]
  · have he : ((c + b * a : ℤ) : L) - j t - j s * ((a : L) - j r) =
        (j s - b) * (j r - a) - (j z - c) := by
      rw [hz, Int.cast_add, Int.cast_mul]
      ring
    rw [he]
    exact v.map_sub_le (correction _ ha) hc

end DigitImprove

namespace WeightedChange

open WeierstrassCurve
open scoped WithZero

private lemma integral_change (K : Type) [Field K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K) (C : VariableChange K)
    (h : v E.a₁ ≤ 1 ∧ v E.a₂ ≤ 1 ∧ v E.a₃ ≤ 1 ∧ v E.a₄ ≤ 1 ∧ v E.a₆ ≤ 1)
    (hi : v (C.u⁻¹ : Kˣ).val ≤ 1) (hc : v C.r ≤ 1 ∧ v C.s ≤ 1 ∧ v C.t ≤ 1) :
    v (C • E).a₁ ≤ 1 ∧ v (C • E).a₂ ≤ 1 ∧ v (C • E).a₃ ≤ 1 ∧
    v (C • E).a₄ ≤ 1 ∧ v (C • E).a₆ ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₆⟩ := h
  obtain ⟨hr,hs,ht⟩ := hc
  have htwo : v (2 : K) ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact v.map_add_le (map_one v).le (map_one v).le
  have hthree : v (3 : K) ≤ 1 := by
    rw [show (3 : K) = 2+1 by norm_num]
    exact v.map_add_le htwo (map_one v).le
  have prod {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x*y) ≤ 1 := by
    rw [Valuation.map_mul]
    exact mul_le_one₀ hx zero_le hy
  have power {x : K} {n : ℕ} (hx : v x ≤ 1) : v (x^n) ≤ 1 := by
    rw [Valuation.map_pow]
    exact pow_le_one₀ zero_le hx
  simp only [variableChange_def]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    repeat' first | assumption | apply v.map_add_le | apply v.map_sub_le | apply prod | apply power

private def bounded {L : Type} [Field L] (v : Valuation L ℤᵐ⁰) (E : WeierstrassCurve L) : Prop :=
  v E.a₁ ≤ 1 ∧ v E.a₂ ≤ 1 ∧ v E.a₃ ≤ 1 ∧ v E.a₄ ≤ 1 ∧ v E.a₆ ≤ 1

section
variable {L : Type} [Field L] (v : Valuation L ℤᵐ⁰)

private lemma translate (C Y : VariableChange L) :
    (v (C * Y⁻¹).r ≤ 1 ∧ v (C * Y⁻¹).s ≤ 1 ∧ v (C * Y⁻¹).t ≤ 1) ↔
    (v (C.r - Y.r) ≤ v Y.u.val ^ 2 ∧ v (C.s - Y.s) ≤ v Y.u.val ∧
     v (C.t - Y.t - Y.s * (C.r - Y.r)) ≤ v Y.u.val ^ 3) := by
  have h : 0 < v Y.u.val := v.pos_iff.mpr Y.u.ne_zero
  have hr : (C * Y⁻¹).r = (C.r - Y.r) / Y.u.val ^ 2 := by
    simp only [VariableChange.mul_def, VariableChange.inv_def, Units.val_inv_eq_inv_val,
      div_eq_mul_inv, ← inv_pow]
    ring
  have hs : (C * Y⁻¹).s = (C.s - Y.s) / Y.u.val := by
    simp only [VariableChange.mul_def, VariableChange.inv_def, Units.val_inv_eq_inv_val,
      div_eq_mul_inv]
    ring
  have ht : (C * Y⁻¹).t = (C.t - Y.t - Y.s * (C.r - Y.r)) / Y.u.val ^ 3 := by
    simp only [VariableChange.mul_def, VariableChange.inv_def, Units.val_inv_eq_inv_val,
      div_eq_mul_inv, ← inv_pow]
    ring
  rw [hr, hs, ht, v.map_div, v.map_div, v.map_div, v.map_pow, v.map_pow,
    div_le_one₀ (pow_pos h 2), div_le_one₀ h, div_le_one₀ (pow_pos h 3)]

private lemma compare_integral (E : WeierstrassCurve L) (C Y : VariableChange L)
    (h : bounded v (Y • E)) (hu : v Y.u.val ≤ v C.u.val)
    (hr : v (C.r - Y.r) ≤ v Y.u.val ^ 2) (hs : v (C.s - Y.s) ≤ v Y.u.val)
    (ht : v (C.t - Y.t - Y.s * (C.r - Y.r)) ≤ v Y.u.val ^ 3) :
    bounded v (C • E) := by
  have hi : v ((C * Y⁻¹).u⁻¹ : Lˣ).val ≤ 1 := by
    change v ((C.u * Y.u⁻¹)⁻¹ : Lˣ).val ≤ 1
    rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      ← div_eq_mul_inv, v.map_div]
    exact (div_le_one₀ (v.pos_iff.mpr C.u.ne_zero)).mpr hu
  have h0 := integral_change L v (Y • E) (C * Y⁻¹) h hi
    ((translate v C Y).mpr ⟨hr, hs, ht⟩)
  rw [mul_smul, inv_smul_smul] at h0
  exact h0

private lemma compare_frob (σ : L →+* L) (hσ : ∀ x : L, v (σ x) = v x)
    (E : WeierstrassCurve L) (C : VariableChange L)
    (fix : E.map σ = E) (h : bounded v (C • E)) :
    v (σ C.r - C.r) ≤ v C.u.val ^ 2 ∧ v (σ C.s - C.s) ≤ v C.u.val ∧
    v (σ C.t - C.t - C.s * (σ C.r - C.r)) ≤ v C.u.val ^ 3 := by
  let Z := C.map σ * C⁻¹
  have hu : v Z.u.val ≤ 1 := by
    change v (σ C.u.val * (C.u⁻¹ : Lˣ).val) ≤ 1
    rw [Units.val_inv_eq_inv_val, ← div_eq_mul_inv, v.map_div, hσ]
    exact (div_le_one₀ (v.pos_iff.mpr C.u.ne_zero)).mpr le_rfl
  apply (translate v (C.map σ) C).mp
  apply UnramifiedBounds.bounds L v (C • E) Z hu h
  rw [show Z • C • E = (C • E).map σ by
    unfold Z
    rw [mul_smul, inv_smul_smul, ← map_variableChange, fix]]
  unfold bounded at h
  simpa only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, hσ] using h
end

end WeightedChange

open WeierstrassCurve WeightedChange

set_option maxHeartbeats 1000000 in
theorem prove : IntegralDescent.H4 := by
  intro D L _ _ _ _ j v σ p _ hp hσ approx W C hu h
  let E := W.baseChange L
  let Y := C.map j
  let u : Lˣ := Units.mk0 (p : L) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let X : VariableChange L := ⟨u, j C.r, j C.s, j C.t⟩
  have mapW : (W.baseChange D).map j = E := by
    ext <;> simp [E, WeierstrassCurve.map, WeierstrassCurve.baseChange]
  have hY : bounded v (Y • E) := by
    unfold Y
    rw [← mapW, map_variableChange]
    exact h
  have hX : bounded v (X • E) := by
    apply compare_integral v E X Y hY hu
    · change v (j C.r - j C.r) ≤ _
      rw [sub_self, map_zero]
      exact zero_le
    · change v (j C.s - j C.s) ≤ _
      rw [sub_self, map_zero]
      exact zero_le
    · change v (j C.t - j C.t - j C.s * (j C.r - j C.r)) ≤ _
      rw [sub_self, sub_self, mul_zero, sub_zero, map_zero]
      exact zero_le
  have hE : bounded v E := by
    have integer (z : ℤ) : v (z : L) ≤ 1 := by
      change (z : L) ∈ v.valuationSubring
      exact intCast_mem _ _
    simpa only [bounded, E, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃,
      map_a₄, map_a₆, algebraMap_int_eq, Int.coe_castRingHom] using
      (show v (W.a₁ : L) ≤ 1 ∧ v (W.a₂ : L) ≤ 1 ∧ v (W.a₃ : L) ≤ 1 ∧
        v (W.a₄ : L) ≤ 1 ∧ v (W.a₆ : L) ≤ 1 from
        ⟨integer _, integer _, integer _, integer _, integer _⟩)
  obtain ⟨hr,hs,ht⟩ := UnramifiedBounds.bounds L v E X hp.le hE hX
  have fix : E.map σ = E := by
    ext <;> simp [E, WeierstrassCurve.map, WeierstrassCurve.baseChange]
  obtain ⟨fr,fs,ft⟩ := compare_frob v σ hσ E X fix hX
  obtain ⟨a,b,c,ha,hb,hc⟩ := DigitImprove.improve D L j v σ p hp approx
    C.r C.s C.t hr hs ht fr fs ft
  let U : VariableChange L := ⟨u, a, b, c⟩
  exact ⟨a,b,c,U,rfl,rfl,rfl,rfl,compare_integral v E U X hX le_rfl ha hb hc⟩

end IntegralDescent.Descendchange

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 :=
  IntegralDescent.combine
    IntegralDescent.Barrier.prove
    IntegralDescent.Improvetate.prove
    IntegralDescent.Arithmeticdigits.prove
    IntegralDescent.Descendchange.prove
