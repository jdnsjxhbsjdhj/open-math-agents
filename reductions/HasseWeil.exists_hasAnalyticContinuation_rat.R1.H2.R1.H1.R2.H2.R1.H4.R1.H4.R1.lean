import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.ZMod.Basic

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H1.lean#L25-L228

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1.H4`
(minimal-level local-global compatibility at all bad primes `p ∣ N`) to three independent
pillars:

1. `H1`: Atkin-Lehner level-lowering of `U_p` at repeated primes (`p^2 ∣ N`): for any
   `f ∈ S₂(Γ₀(N))`, `U_p f` lies in `S₂(Γ₀(N / p))` and preserves `T_q`-eigenvalues for all
   primes `q ∤ N`.
2. `H2`: Carayol additive conductor exponent: any level `N > 0` admitting a nonzero good-prime
   weight-2 cusp eigenform for `E` satisfies `p^2 ∣ N` at every additive-reduction prime `p`.
3. `H3`: Minimal-level local-global compatibility at multiplicative primes (`U_p f = E.LFunction p * f`).

Unconditionally in `main`, we prove `E.LFunction p = 0` at every additive place `v` of `E`,
and combine `H1` and `H2` with the minimality hypothesis of `N` applied to `M = N / p` (which
has identical prime support to `N` when `p^2 ∣ N`) to deduce `U_p f = 0 = E.LFunction p * f`
at all additive primes.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1_H4_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

private lemma coeff_invOfUnit_one (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) =
      if k = 0 then 1 else 0 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul]
  simp [PowerSeries.coeff_one]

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

private lemma LFunction_eq_zero_of_hasAdditiveReduction (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (RingOfIntegers ℚ))
    (hadd : ((E.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) :
    E.LFunction (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) = 0 := by
  have hval : E.LFunction (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) =
      PowerSeries.coeff 1
        ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
    simpa using LFunction_place_pow_eq E v 1
  rw [hval]
  unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  have hngood := hadd.not_hasGoodReduction
  have hnmult := hadd.not_hasMultiplicativeReduction
  have hnsplit : ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasSplitMultiplicativeReduction
        (v.adicCompletionIntegers ℚ) := fun h => hnmult h.toHasMultiplicativeReduction
  simp only [hngood, hnsplit, hnmult, ↓reduceIte]
  have hcast : ((1 : Polynomial ℤ) : PowerSeries ℤ) = 1 := by simp
  rw [hcast, coeff_invOfUnit_one]
  simp

/-- Atkin-Lehner level-lowering of `U_p` at repeated primes (`p^2 ∣ N`): for any `f ∈ S₂(Γ₀(N))`,
`U_p f` defines a weight-2 cusp form on `Γ₀(N / p)` preserving `T_q`-eigenvalues for all `q ∤ N`. -/
def H1 : Prop :=
  ∀ (N p : ℕ), 0 < N → p.Prime → p ^ 2 ∣ N →
    ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2),
      ∃ g : CuspForm ((Gamma0 (N / p)).map (mapGL ℝ)) 2,
        (∀ τ : ℍ,
          g τ = ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
            f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ∧
        (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ μ : ℂ,
          (∀ τ : ℍ,
            (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
              ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q,
                f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) = μ * f τ) →
          ∀ τ : ℍ,
            (q : ℂ) * g (ofComplex ((q : ℂ) * (τ : ℂ))) +
              ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q,
                g (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) = μ * g τ)

/-- Carayol additive conductor exponent: any positive level `N` admitting a nonzero good-prime
weight-2 cusp eigenform for `E` is divisible by `p^2` at every prime `p` of additive reduction. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ N : ℕ, 0 < N →
      (∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ) →
      ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ) →
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ 2 ∣ N

/-- Minimal-level local-global compatibility at multiplicative primes (Atkin-Lehner and Carayol). -/
def H3 : Prop :=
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
          ∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ τ : ℍ,
            (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              (E.LFunction p : ℂ) * g τ) →
      ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 →
        (∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ) →
        ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
          ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) →
          let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
          ∀ τ : ℍ,
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              (E.LFunction p : ℂ) * f τ

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1.H4 := by
  intro hlow haddexp hmult A B hAB _
  dsimp only
  intro N hN hNbad hNmin f hf_ne hf_good p hp hpN τ
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  let v : HeightOneSpectrum (RingOfIntegers ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp⟩
  have hv_card : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    rw [residueField_card_eq_prime v]
    dsimp [v]
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).apply_symm_apply ⟨p, hp⟩]
  rcases WeierstrassCurve.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (R := v.adicCompletionIntegers ℚ)
      (W := (E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)) with
    hgood | hmul | hadd
  · exfalso
    exact ((hNbad v).mp (hv_card ▸ hpN)) hgood
  · have h := hmult A B hAB N hN hNbad hNmin f hf_ne hf_good v hmul
    dsimp only at h
    rw [hv_card] at h
    exact h τ
  · have hp2 : p ^ 2 ∣ N := by
      have h := haddexp A B hAB N hN ⟨f, hf_ne, hf_good⟩ v hadd
      rwa [hv_card] at h
    obtain ⟨g, hg_eq, hg_hecke⟩ := hlow N p hN hp hp2 f
    have hM_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
    have hM_lt : N / p < N := Nat.div_lt_self hN hp.one_lt
    have hp_dvd_M : p ∣ N / p := by
      obtain ⟨k, hk⟩ := hp2
      refine ⟨k, ?_⟩
      rw [hk, sq, mul_assoc, Nat.mul_div_right _ hp.pos]
    have hM_dvd_iff : ∀ q : ℕ, q.Prime → (q ∣ N / p ↔ q ∣ N) := by
      intro q hq
      constructor
      · exact fun hqM => hqM.trans (Nat.div_dvd_of_dvd hpN)
      · intro hqN
        have hN_eq : p * (N / p) = N := Nat.mul_div_cancel' hpN
        rw [← hN_eq] at hqN
        rcases hq.dvd_mul.mp hqN with hqp | hqM
        · have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          rwa [hqe]
        · exact hqM
    have hM_bad : ∀ w : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) ∣ N / p ↔
          ¬ ((E.baseChange (w.adicCompletion ℚ)).minimal
            (w.adicCompletionIntegers ℚ)).HasGoodReduction (w.adicCompletionIntegers ℚ) := by
      intro w
      have hq_prime : (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))).Prime := by
        rw [residueField_card_eq_prime w]
        exact (Rat.HeightOneSpectrum.primesEquiv w).2
      rw [hM_dvd_iff _ hq_prime]
      exact hNbad w
    have hg_zero : g = 0 := by
      by_contra hg_ne
      apply hNmin (N / p) hM_pos hM_lt hM_bad
      refine ⟨g, hg_ne, fun q hq hqM => ?_⟩
      have hqN : ¬ q ∣ N := mt (hM_dvd_iff q hq).mpr hqM
      exact hg_hecke q hq hqN (E.LFunction q : ℂ) (hf_good q hq hqN)
    have hLp : E.LFunction p = 0 := by
      have h := LFunction_eq_zero_of_hasAdditiveReduction E v hadd
      rwa [hv_card] at h
    have hval0 : g τ = 0 := by rw [hg_zero]; rfl
    rw [← hg_eq τ, hval0, hLp]
    simp

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1_H4_R1
