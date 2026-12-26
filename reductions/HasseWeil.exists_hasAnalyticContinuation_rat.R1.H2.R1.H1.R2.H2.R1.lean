import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.ZMod.Basic

-- Credit: @bigdegenenergy

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2.H2`
(rapid decay as `u -> atTop` of `sum_n E.LFunction n * exp (-2 * pi * n / u)`)
to four independent arithmetic pillars:

1. `H1`: Invariance of `WeierstrassCurve.LFunction` under admissible `VariableChange ℚ`.
2. `H2`: Unified prime-power Hecke recurrence of `WeierstrassCurve.LFunction` over `ℚ`:
   `a(p^(k+2)) = a(p) * a(p^(k+1)) - (if good at v then p else 0) * a(p^k)`.
3. `H3`: Semistable modularity at primes (Wiles / Taylor-Wiles) for reduced integral short
   Weierstrass curves `y^2 = x^3 + A x + B`.
4. `H4`: Non-semistable modularity at primes (Breuil-Conrad-Diamond-Taylor) for reduced integral
   short Weierstrass curves `y^2 = x^3 + A x + B`.

Unconditionally in `main`, we prove:
- every elliptic curve over `ℚ` admits a `VariableChange ℚ` to a reduced integral short
  Weierstrass curve `⟨0, 0, 0, A, B⟩` with `4 * A^3 + 27 * B^2 ≠ 0` and no prime `p` dividing
  both `A` to the 4th power and `B` to the 6th power;
- `WeierstrassCurve.LFunction` is multiplicative;
- prime agreement together with multiplicativity and matching prime-power recurrences implies
  equality of all Fourier coefficients `(qExpansion 1 f).coeff n = E.LFunction n` for `n : ℕ`;
- `ModularForm.hasSum_qExpansion`, `ModularForm.weakFEPair`, and `CuspForm.isStrongFEPair`
  identify the real-axis exponential series with `f (I * t)` and establish rapid decay
  `f (I / u) =O[atTop] (u ^ r)` for every `r : ℝ`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1

open Filter Asymptotics Complex Real UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField WeierstrassCurve Matrix.SpecialLinearGroup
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

private lemma exists_short_integral_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (C : VariableChange ℚ) (A B : ℤ),
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      C • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
  let r₁ : ℚ := -W.b₂ / 12
  let s₁ : ℚ := -W.a₁ / 2
  let t₁ : ℚ := -(W.a₃ + r₁ * W.a₁) / 2
  let C₁ : VariableChange ℚ := ⟨1, r₁, s₁, t₁⟩
  let W₁ : WeierstrassCurve ℚ := C₁ • W
  have ha1 : W₁.a₁ = 0 := by
    change (C₁ • W).a₁ = 0
    simp only [WeierstrassCurve.variableChange_a₁, C₁, s₁, inv_one, Units.val_one]
    ring
  have ha2 : W₁.a₂ = 0 := by
    change (C₁ • W).a₂ = 0
    simp only [WeierstrassCurve.variableChange_a₂, C₁, r₁, s₁, WeierstrassCurve.b₂,
      inv_one, Units.val_one]
    ring
  have ha3 : W₁.a₃ = 0 := by
    change (C₁ • W).a₃ = 0
    simp only [WeierstrassCurve.variableChange_a₃, C₁, r₁, t₁, inv_one, Units.val_one]
    ring
  let d : ℕ := W₁.a₄.den * W₁.a₆.den
  have hd_pos : 0 < d := Nat.mul_pos W₁.a₄.pos W₁.a₆.pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := (Units.mk0 (d : ℚ) hd_ne)⁻¹
  let C₂ : VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hu_inv : ((C₂.u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by
    simp [C₂, u]
  let A : ℤ := (d : ℤ) ^ 3 * (W₁.a₄.num * (W₁.a₆.den : ℤ))
  let B : ℤ := (d : ℤ) ^ 5 * (W₁.a₆.num * (W₁.a₄.den : ℤ))
  have hA : (d : ℚ) ^ 4 * W₁.a₄ = (A : ℚ) := by
    have h4 : (W₁.a₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₄.pos.ne'
    have hrat : W₁.a₄ = (W₁.a₄.num : ℚ) / (W₁.a₄.den : ℚ) := (Rat.num_div_den W₁.a₄).symm
    rw [hrat]
    simp only [A, d]
    push_cast
    field_simp [h4]
  have hB : (d : ℚ) ^ 6 * W₁.a₆ = (B : ℚ) := by
    have h6 : (W₁.a₆.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₆.pos.ne'
    have hrat : W₁.a₆ = (W₁.a₆.num : ℚ) / (W₁.a₆.den : ℚ) := (Rat.num_div_den W₁.a₆).symm
    rw [hrat]
    simp only [B, d]
    push_cast
    field_simp [h6]
  have heq : (C₂ * C₁) • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
    rw [mul_smul]
    change C₂ • W₁ = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ext
    · simp [WeierstrassCurve.variableChange_a₁, C₂, ha1]
    · simp [WeierstrassCurve.variableChange_a₂, C₂, ha1, ha2]
    · simp [WeierstrassCurve.variableChange_a₃, C₂, ha1, ha3]
    · simp only [WeierstrassCurve.variableChange_a₄, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hA
    · simp only [WeierstrassCurve.variableChange_a₆, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hB
  have hΔ : ((C₂ * C₁) • W).Δ ≠ 0 := ((C₂ * C₁) • W).isUnit_Δ.ne_zero
  have hΔ_eq : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ)).Δ =
      -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [heq, hΔ_eq] at hΔ
  have hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro hzero
    apply hΔ
    have hq : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hzero
    rw [hq, mul_zero]
  exact ⟨C₂ * C₁, A, B, hAB, heq⟩

private lemma reduce_short_integral_model :
    ∀ (m : ℕ) (A B : ℤ), (4 * A ^ 3 + 27 * B ^ 2).natAbs = m → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      ∃ (C : VariableChange ℚ) (A' B' : ℤ),
        4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A' ∧ (p : ℤ) ^ 6 ∣ B')) ∧
        C • (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ) =
          ⟨0, 0, 0, (A' : ℚ), (B' : ℚ)⟩ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A B hm hne
    by_cases hred : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)
    · exact ⟨1, A, B, hne, hred, one_smul _ _⟩
    · push Not at hred
      obtain ⟨p, hp, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := hred
      have hdisc : 4 * A ^ 3 + 27 * B ^ 2 = (p : ℤ) ^ 12 * (4 * A₁ ^ 3 + 27 * B₁ ^ 2) := by
        rw [hA₁, hB₁]
        ring
      have hne₁ : 4 * A₁ ^ 3 + 27 * B₁ ^ 2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hdisc
        exact hne hdisc
      have hlt : (4 * A₁ ^ 3 + 27 * B₁ ^ 2).natAbs < m := by
        rw [← hm, hdisc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hpos₁ : 0 < (4 * A₁ ^ 3 + 27 * B₁ ^ 2).natAbs := Int.natAbs_pos.mpr hne₁
        have hp12 : 1 < p ^ 12 := one_lt_pow₀ hp.one_lt (by norm_num)
        exact lt_mul_of_one_lt_left hpos₁ hp12
      obtain ⟨C', A', B', hne', hred', hC'⟩ := ih _ hlt A₁ B₁ rfl hne₁
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      let C₀ : VariableChange ℚ := ⟨Units.mk0 (p : ℚ) hp_ne, 0, 0, 0⟩
      have hC₀ : C₀ • (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ) =
          ⟨0, 0, 0, (A₁ : ℚ), (B₁ : ℚ)⟩ := by
        ext
        · simp [WeierstrassCurve.variableChange_a₁, C₀]
        · simp [WeierstrassCurve.variableChange_a₂, C₀]
        · simp [WeierstrassCurve.variableChange_a₃, C₀]
        · simp only [WeierstrassCurve.variableChange_a₄, C₀, Units.val_inv_eq_inv_val,
            Units.val_mk0, mul_zero, add_zero, sub_zero]
          have hAq : (A : ℚ) = (p : ℚ) ^ 4 * (A₁ : ℚ) := by exact_mod_cast hA₁
          rw [hAq]
          field_simp [hp_ne]
          ring
        · simp only [WeierstrassCurve.variableChange_a₆, C₀, Units.val_inv_eq_inv_val,
            Units.val_mk0, mul_zero, add_zero, zero_mul, sub_zero]
          have hBq : (B : ℚ) = (p : ℚ) ^ 6 * (B₁ : ℚ) := by exact_mod_cast hB₁
          rw [hBq]
          field_simp [hp_ne]
          ring
      refine ⟨C' * C₀, A', B', hne', hred', ?_⟩
      rw [mul_smul, hC₀, hC']

private lemma exists_reduced_short_integral_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (C : VariableChange ℚ) (A B : ℤ),
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) ∧
      C • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
  obtain ⟨C₁, A₁, B₁, hne₁, hC₁⟩ := exists_short_integral_model W
  obtain ⟨C₂, A, B, hne, hred, hC₂⟩ := reduce_short_integral_model _ A₁ B₁ rfl hne₁
  refine ⟨C₂ * C₁, A, B, hne, hred, ?_⟩
  rw [mul_smul, hC₁, hC₂]

private lemma coeff_eq_LFunction_prime_pow
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} {c : ℕ → ℂ}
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

private lemma coeff_eq_LFunction_pos
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {c : ℕ → ℂ}
    (hc1 : c 1 = 1)
    (hcmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n)
    (hpp : ∀ p : ℕ, p.Prime → ∀ k : ℕ, c (p ^ k) = (E.LFunction (p ^ k) : ℂ))
    {n : ℕ} (hn : 0 < n) :
    c n = (E.LFunction n : ℂ) := by
  have hEmul : E.LFunction.IsMultiplicative := isMultiplicative_LFunction E
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd hn (lt_irrefl 0)
  | one => simp [hc1, hEmul.map_one]
  | prime_pow p k hp _ => exact hpp p hp k
  | coprime a b ha hb hcop iha ihb =>
    rw [hcmul a b hcop, hEmul.map_mul_of_coprime hcop, Int.cast_mul,
      iha (by omega), ihb (by omega)]

private lemma theta_eq_cuspForm_ofComplex_I_mul
    {E : WeierstrassCurve ℚ} {N : ℕ} [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (E.LFunction n : ℂ) * ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)) =
      f (ofComplex (Complex.I * t)) := by
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hh : 0 < Γ.strictWidthInfty := Γ.strictWidthInfty_pos
  have hΓ : Γ.strictWidthInfty ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  have hwidth : Γ.strictWidthInfty = 1 := strictWidthInfty_Gamma0 N
  have hsum := ModularForm.hasSum_qExpansion f hh hΓ (ofComplex (Complex.I * t))
  rw [hwidth] at hsum
  have hc0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [qExpansion_coeff_zero zero_lt_one
      (ModularFormClass.analyticAt_cuspFunction_zero f (hwidth ▸ hh) (hwidth ▸ hΓ))
      (SlashInvariantFormClass.periodic_comp_ofComplex f (hwidth ▸ hΓ))]
    exact (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero
  have hterm : ∀ n : ℕ,
      (qExpansion 1 f).coeff n *
        (Function.Periodic.qParam (1 : ℝ) (ofComplex (Complex.I * t))) ^ n =
      (E.LFunction n : ℂ) * ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0]
    · rw [hcoeff n hn]
      congr 1
      have him : 0 < (Complex.I * (t : ℂ)).im := by simp [ht]
      rw [Function.Periodic.qParam, ofComplex_apply_of_im_pos him,
        ← Complex.exp_nat_mul, Complex.ofReal_exp]
      congr 1
      simp only [Complex.ofReal_one, div_one]
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (2 * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ)) * hI2
  exact (hsum.congr_fun fun n => (hterm n).symm).tsum_eq

private lemma cuspForm_inv_isBigO
    {N : ℕ} [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (r : ℝ) :
    (fun u : ℝ => f (ofComplex (Complex.I * (1 / u)))) =O[Filter.atTop]
      (fun u : ℝ => u ^ r) := by
  let P := ModularForm.weakFEPair (two_pos : (0 : ℤ) < 2) f
  have hS : IsStrongFEPair P := CuspForm.isStrongFEPair (two_pos : (0 : ℤ) < 2) f
  have hg : P.g =O[Filter.atTop] (fun u : ℝ => u ^ (r - 2)) := by
    simpa [hS.hg₀] using P.hg_top (r - 2)
  have hpow : (fun u : ℝ => P.ε * (((u : ℝ) ^ (2 : ℝ) : ℝ) : ℂ)) =O[Filter.atTop]
      (fun u : ℝ => u ^ (2 : ℝ)) := by
    refine IsBigO.of_bound ‖P.ε‖ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [norm_mul, Complex.norm_real]
  have hmul := hpow.mul hg
  have hfeq : (fun u : ℝ => f (ofComplex (Complex.I * (1 / u)))) =ᶠ[Filter.atTop]
      (fun u : ℝ => (P.ε * (((u : ℝ) ^ (2 : ℝ) : ℝ) : ℂ)) * P.g u) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have h := P.h_feq u hu
    simpa [P, smul_eq_mul] using h
  refine hmul.congr' hfeq.symm ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [← Real.rpow_add hu]
  ring_nf

/-- `WeierstrassCurve.LFunction` over `ℚ` is invariant under admissible `VariableChange ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : VariableChange ℚ),
    (C • E).LFunction = E.LFunction

/-- Unified prime-power Hecke recurrence of `WeierstrassCurve.LFunction` over `ℚ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (v : HeightOneSpectrum (RingOfIntegers ℚ)) (k : ℕ),
    let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
    E.LFunction (p ^ (k + 2)) =
      E.LFunction p * E.LFunction (p ^ (k + 1)) -
        (if ((E.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)
          then (p : ℤ) else 0) * E.LFunction (p ^ k)

/-- Semistable modularity at primes (Wiles / Taylor-Wiles) for reduced integral short
Weierstrass curves. -/
def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) →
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
        let c : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
        c 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ,
          c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (if p ∣ N then (0 : ℂ) else p) * c (p ^ k)) ∧
        (∀ p : ℕ, p.Prime → c p = E.LFunction p)

/-- Non-semistable modularity at primes (Breuil-Conrad-Diamond-Taylor) for reduced integral short
Weierstrass curves. -/
def H4 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) →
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
        let c : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
        c 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ,
          c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (if p ∣ N then (0 : ℂ) else p) * c (p ^ k)) ∧
        (∀ p : ℕ, p.Prime → c p = E.LFunction p)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2.H2 := by
  intro hvar hrec hsemi hadd E hE r
  obtain ⟨C, A, B, hAB, hred, hCE⟩ := exists_reduced_short_integral_model E
  let E₀ : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hE₀_ell : E₀.IsElliptic := by
    have : (C • E).IsElliptic := inferInstance
    rwa [hCE] at this
  have hL_eq : E.LFunction = E₀.LFunction := by
    have h := hvar E C
    rw [hCE] at h
    exact h.symm
  obtain ⟨N, hN_pos, hN_bad, f, hf1, hfmul, hfrec, hfprime⟩ :
      ∃ N : ℕ, 0 < N ∧
        (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
            ¬ ((E₀.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) ∧
        ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
          let c : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
          c 1 = 1 ∧
          (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
          (∀ p : ℕ, p.Prime → ∀ k : ℕ,
            c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (if p ∣ N then (0 : ℂ) else p) * c (p ^ k)) ∧
          (∀ p : ℕ, p.Prime → c p = E₀.LFunction p) := by
    by_cases h : ∃ v : HeightOneSpectrum (RingOfIntegers ℚ),
        ((E₀.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)
    · exact hadd A B hAB hred h
    · push Not at h
      exact hsemi A B hAB hred h
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hpp : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      (qExpansion 1 f).coeff (p ^ k) = (E₀.LFunction (p ^ k) : ℂ) := fun p hp k =>
    coeff_eq_LFunction_prime_pow (c := fun n => (qExpansion 1 f).coeff n)
      hf1 (hrec E₀) hN_bad hfrec hfprime hp k
  have hcoeff : ∀ n : ℕ, 1 ≤ n →
      (qExpansion 1 f).coeff n = (E₀.LFunction n : ℂ) := fun n hn =>
    coeff_eq_LFunction_pos (c := fun n => (qExpansion 1 f).coeff n) hf1 hfmul hpp hn
  have htheta : (fun u : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
        ((Real.exp (-2 * Real.pi * (n : ℝ) * (1 / u)) : ℝ) : ℂ)) =ᶠ[Filter.atTop]
      (fun u : ℝ => f (ofComplex (Complex.I * ((1 / u : ℝ) : ℂ)))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [hL_eq]
    exact theta_eq_cuspForm_ofComplex_I_mul f hcoeff (one_div_pos.mpr hu)
  have hcusp : (fun u : ℝ => f (ofComplex (Complex.I * ((1 / u : ℝ) : ℂ)))) =O[Filter.atTop]
      (fun u : ℝ => u ^ r) := by
    simpa [Complex.ofReal_div, Complex.ofReal_one] using cuspForm_inv_isBigO f r
  exact hcusp.congr' htheta.symm EventuallyEq.rfl

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1
