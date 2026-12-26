import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Finite.Basic

-- Credit: @bigdegenenergy

/-!
Reduces the Fricke involution theta-series functional equation for rational short Weierstrass
elliptic curves to three independent pillars:

1. `H1`: Modularity at prime powers for integral short Weierstrass elliptic curves `y² = x³ + A x + B`.
2. `H2`: Atkin-Lehner Fricke eigenform property at minimal level `N` for elliptic-curve cusp forms.
3. `H3`: Fricke involution eigenvalue (`±1`) and theta-series functional equation along the positive
   imaginary axis for any Fricke-eigenform weight-2 cusp form on `Γ₀(N)` with nonzero first
   Fourier coefficient.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1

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
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun _ ↦
    isMultiplicative_localEulerFactor _

private lemma eq_of_multiplicative_of_prime_pow {c g : ℕ → ℂ}
    (hc1 : c 1 = 1) (hg1 : g 1 = 1)
    (hcmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n)
    (hgmul : ∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n)
    (hpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → c (p ^ k) = g (p ^ k)) :
    ∀ n : ℕ, 1 ≤ n → c n = g n := by
  intro n hn
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero => simpa using hc1.trans hg1.symm
    | succ k => exact hpow p hp (k + 1) (Nat.succ_pos k)
  | coprime a b ha hb hcop iha ihb =>
    rw [hcmul a b hcop, hgmul a b hcop, iha (by omega), ihb (by omega)]

/-- Modularity at prime powers for integral short Weierstrass elliptic curves:
every elliptic curve `y² = x³ + A x + B` over `ℚ` admits a normalized multiplicative
weight-2 cusp form on `Γ₀(N)` matching `E.LFunction` at all prime powers `p ^ k` (`k ≥ 1`). -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ (N : ℕ), 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Atkin-Lehner Fricke eigenform property at minimal level: for every integral short
Weierstrass elliptic curve `E`, if `N > 0` is minimal such that there exists a weight-2
cusp form `f` on `Γ₀(N)` whose q-expansion matches `E.LFunction`, then `f` is an
eigenform of the Fricke involution `τ ↦ -1 / (N * τ)` in weight 2. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (N : ℕ), 0 < N →
      ∀ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
        (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
        (∀ M : ℕ, 0 < M → M < N →
          ¬ ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
            ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 g).coeff n = (E.LFunction n : ℂ)) →
        ∃ lam : ℂ, ∀ τ : UpperHalfPlane,
          f (UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * (τ : ℂ)))) =
            lam * (N : ℂ) * (τ : ℂ) ^ 2 * f τ

/-- Fricke involution eigenvalue and theta-series bridge: any weight-2 cusp form on `Γ₀(N)`
with nonzero first Fourier coefficient that is an eigenform of the Fricke involution
satisfies the Fricke theta-series functional equation along the positive imaginary axis
with sign `±1`. -/
def H3 : Prop :=
  ∀ (N : ℕ), 0 < N →
    ∀ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (lam : ℂ),
      (UpperHalfPlane.qExpansion 1 f).coeff 1 ≠ 0 →
      (∀ τ : UpperHalfPlane,
        f (UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * (τ : ℂ)))) =
          lam * (N : ℂ) * (τ : ℂ) ^ 2 * f τ) →
      ∃ w : ℤ, (w = 1 ∨ w = -1) ∧
        ∀ t : ℝ, 0 < t →
          (∑' n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n *
            Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * t⁻¹ / Real.sqrt (N : ℝ)))) =
          ((w : ℂ) * ((t : ℂ) ^ 2)) *
            (∑' n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n *
              Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * t / Real.sqrt (N : ℝ))))

theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3.H3 := by
  classical
  intro hmod hfricke hbridge A B hAB
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hEmul : E.LFunction.IsMultiplicative := isMultiplicative_LFunction E
  let P : ℕ → Prop := fun N =>
    0 < N ∧ ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)
  have hPex : ∃ N : ℕ, P N := by
    obtain ⟨N, hN, f, hf1, hfmul, hfpow⟩ := hmod A B hAB
    refine ⟨N, hN, f, ?_⟩
    exact eq_of_multiplicative_of_prime_pow hf1
      (by exact_mod_cast hEmul.map_one)
      hfmul
      (fun m n hmn => by exact_mod_cast hEmul.map_mul_of_coprime hmn)
      hfpow
  let N₀ : ℕ := Nat.find hPex
  have hP0 : P N₀ := Nat.find_spec hPex
  obtain ⟨hN₀, f₀, hf₀⟩ := hP0
  have hmin : ∀ M : ℕ, 0 < M → M < N₀ →
      ¬ ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 g).coeff n = (E.LFunction n : ℂ) := by
    intro M hM hMlt hg
    exact Nat.find_min hPex hMlt ⟨hM, hg⟩
  obtain ⟨lam, hlam⟩ := hfricke A B hAB N₀ hN₀ f₀ hf₀ hmin
  have hf₀1 : (UpperHalfPlane.qExpansion 1 f₀).coeff 1 ≠ 0 := by
    rw [hf₀ 1 le_rfl]
    have hE1 : E.LFunction 1 = 1 := hEmul.map_one
    rw [hE1]
    norm_num
  obtain ⟨w, hw, hfeq⟩ := hbridge N₀ hN₀ f₀ lam hf₀1 hlam
  have h1mem : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N₀).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0 N₀]
    exact AddSubgroup.mem_zmultiples 1
  have hf₀0 : (UpperHalfPlane.qExpansion 1 f₀).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f₀ one_pos h1mem
  have hcoeff_all : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f₀).coeff n = (E.LFunction n : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hf₀0]
    · exact hf₀ n hn
  refine ⟨N₀, w, hN₀, hw, fun t ht => ?_⟩
  have hraw := hfeq t ht
  have hlhs : (∑' n : ℕ, (UpperHalfPlane.qExpansion 1 f₀).coeff n *
      Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * t⁻¹ / Real.sqrt (N₀ : ℝ)))) =
      (∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * t⁻¹ / Real.sqrt (N₀ : ℝ)))) :=
    tsum_congr fun n => by rw [hcoeff_all n]
  have hrhs : (∑' n : ℕ, (UpperHalfPlane.qExpansion 1 f₀).coeff n *
      Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * t / Real.sqrt (N₀ : ℝ)))) =
      (∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * t / Real.sqrt (N₀ : ℝ)))) :=
    tsum_congr fun n => by rw [hcoeff_all n]
  rw [hlhs, hrhs] at hraw
  exact hraw

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1
