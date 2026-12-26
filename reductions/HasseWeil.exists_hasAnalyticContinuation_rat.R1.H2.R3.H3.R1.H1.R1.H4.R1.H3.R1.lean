import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.ZMod.Basic

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H1.lean#L34-L228

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1.H3`
(minimal-level local-global compatibility at multiplicative primes `U_p f = E.LFunction p * f`)
to four independent pillars:

1. `H1`: Atkin-Lehner involution `W_p` and trace-`U_p` identity at exact primes `p ∥ N`:
   for `W_p = !![p*x, y; N, p]` with `p*x - (N/p)*y = 1`, `g = f ∣[2] W_p ∈ S₂(Γ₀(N))`,
   the trace `h = f + U_p g` lies in `S₂(Γ₀(N / p))`, and `h` preserves `T_q`-eigenvalues for
   all primes `q ∤ N`.
2. `H2`: Carayol multiplicative conductor exponent: at a minimal level `N` for `E`, every
   multiplicative place `v` satisfies `¬ p^2 ∣ N`.
3. `H3`: Carayol conductor-level minimality at multiplicative primes: if `N > 0` matches the
   bad primes of `E` and `p ∥ N` is multiplicative, no nonzero weight-2 cusp form on `Γ₀(N / p)`
   matches `E.LFunction q` at all good primes `q ∤ N`.
4. `H4`: Carayol local root-number sign at multiplicative primes: `f ∣[2] W_p = -(E.LFunction p) * f`.

Unconditionally in `main`, we prove `p.Prime`, `p ∣ N`, `p.Coprime (N / p)` (yielding Bézout
witnesses `p * x - (N / p) * y = 1`), and `(E.LFunction p : ℂ)^2 = 1` at every multiplicative
place `v` of `E`, deducing `U_p f = (E.LFunction p) * f` from `H1`, `H2`, `H3`, and `H4`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup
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

/-- Atkin-Lehner involution and trace-`U_p` identity at exact primes `p ∥ N`: for `W_p =
!![p*x, y; N, p]` with `p*x - (N/p)*y = 1`, `g = f ∣[2] W_p ∈ S₂(Γ₀(N))`, the trace
`h = f + U_p g` lies in `S₂(Γ₀(N / p))`, and `h` preserves `T_q`-eigenvalues for all `q ∤ N`. -/
def H1 : Prop :=
  ∀ (N p : ℕ), 0 < N → p.Prime → p ∣ N → ¬ p ^ 2 ∣ N →
    ∀ (x y : ℤ), (p : ℤ) * x - ((N / p : ℕ) : ℤ) * y = 1 →
    ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2),
      ∃ (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
        (h : CuspForm ((Gamma0 (N / p)).map (mapGL ℝ)) 2),
        (∀ τ : ℍ,
          g τ = (p : ℂ) * (((N : ℂ) * (τ : ℂ) + (p : ℂ)) ^ 2)⁻¹ *
            f (ofComplex ((((p : ℂ) * (x : ℂ)) * (τ : ℂ) + (y : ℂ)) /
              ((N : ℂ) * (τ : ℂ) + (p : ℂ))))) ∧
        (∀ τ : ℍ,
          h τ = f τ + ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
            g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ∧
        (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ μ : ℂ,
          (∀ τ : ℍ,
            (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
              ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q,
                f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) = μ * f τ) →
          ∀ τ : ℍ,
            (q : ℂ) * h (ofComplex ((q : ℂ) * (τ : ℂ))) +
              ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q,
                h (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) = μ * h τ)

/-- Carayol multiplicative conductor exponent: at a minimal level `N` for `E`, every
multiplicative place `v` has residue characteristic `p` with `¬ p^2 ∣ N`. -/
def H2 : Prop :=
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
      (∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ) →
      ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) →
        ¬ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ 2 ∣ N

/-- Carayol conductor-level minimality at multiplicative primes: if `N > 0` matches the bad
primes of `E` and `p ∥ N` at a multiplicative place `v`, no nonzero weight-2 cusp form on
`Γ₀(N / p)` matches `E.LFunction q` at all good primes `q ∤ N`. -/
def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ N : ℕ, 0 < N →
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) →
      ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) →
        let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
        ¬ p ^ 2 ∣ N →
        ∀ h : CuspForm ((Gamma0 (N / p)).map (mapGL ℝ)) 2,
          (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
            (q : ℂ) * h (ofComplex ((q : ℂ) * (τ : ℂ))) +
              ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q, h (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
              (E.LFunction q : ℂ) * h τ) →
          h = 0

/-- Carayol local root-number sign at multiplicative primes: for a minimal-level good-prime
eigenform `f ∈ S₂(Γ₀(N))` and a multiplicative place `v` with `p ∥ N`, `f ∣[2] W_p =
-(E.LFunction p) * f`. -/
def H4 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ N : ℕ, 0 < N →
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) →
      ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 →
        (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
          (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
            ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
            (E.LFunction q : ℂ) * f τ) →
        ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
          ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) →
          let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
          ¬ p ^ 2 ∣ N →
          ∀ (x y : ℤ), (p : ℤ) * x - ((N / p : ℕ) : ℤ) * y = 1 →
          ∀ τ : ℍ,
            (p : ℂ) * (((N : ℂ) * (τ : ℂ) + (p : ℂ)) ^ 2)⁻¹ *
              f (ofComplex ((((p : ℂ) * (x : ℂ)) * (τ : ℂ) + (y : ℂ)) /
                ((N : ℂ) * (τ : ℂ) + (p : ℂ)))) =
              -(E.LFunction p : ℂ) * f τ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1.H3 := by
  intro hatkin hexp hold hsign A B hAB
  dsimp only
  intro N hN hNbad hNmin f hf_ne hf_good v hmult
  intro τ
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  let p : ℕ := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  have hp : p.Prime := by
    dsimp [p]
    rw [residueField_card_eq_prime v]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2
  have hpN : p ∣ N := (hNbad v).mpr hmult.not_hasGoodReduction
  have hp2_ndvd : ¬ p ^ 2 ∣ N :=
    hexp A B hAB N hN hNbad hNmin ⟨f, hf_ne, hf_good⟩ v hmult
  have hp_ndvd_M : ¬ p ∣ N / p := by
    intro hdvd
    apply hp2_ndvd
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    rw [sq, mul_assoc, ← hk, Nat.mul_div_cancel' hpN]
  have hcop : p.Coprime (N / p) := hp.coprime_iff_not_dvd.mpr hp_ndvd_M
  let x : ℤ := Nat.gcdA p (N / p)
  let y : ℤ := -Nat.gcdB p (N / p)
  have hbez : (p : ℤ) * x - ((N / p : ℕ) : ℤ) * y = 1 := by
    have hgcd := Nat.gcd_eq_gcd_ab p (N / p)
    rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
    dsimp [x, y]
    rw [mul_neg, sub_neg_eq_add]
    exact hgcd.symm
  obtain ⟨g, h, hg_eq, hh_eq, hh_hecke⟩ := hatkin N p hN hp hpN hp2_ndvd x y hbez f
  have hh_zero : h = 0 :=
    hold A B hAB N hN hNbad v hmult hp2_ndvd h fun q hq hqN =>
      hh_hecke q hq hqN (E.LFunction q : ℂ) (hf_good q hq hqN)
  have hg_sign : ∀ z : ℍ, g z = -(E.LFunction p : ℂ) * f z := fun z =>
    (hg_eq z).trans (hsign A B hAB N hN hNbad f hf_ne hf_good v hmult hp2_ndvd x y hbez z)
  have h0 : (0 : ℂ) = f τ + ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
      (-(E.LFunction p : ℂ) * f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
    have hτ : h τ = 0 := by rw [hh_zero]; rfl
    rw [← hτ, hh_eq τ]
    congr 2
    refine Finset.sum_congr rfl fun j _ => hg_sign _
  rw [← Finset.mul_sum] at h0
  have hsq : (E.LFunction p : ℂ) ^ 2 = 1 :=
    LFunction_sq_eq_one_of_hasMultiplicativeReduction E v hmult
  set U : ℂ := ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))
  have hrel : f τ - (E.LFunction p : ℂ) * U = 0 := by
    dsimp [U]
    linear_combination -h0
  linear_combination (E.LFunction p : ℂ) * (-hrel) + U * (-hsq)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1
