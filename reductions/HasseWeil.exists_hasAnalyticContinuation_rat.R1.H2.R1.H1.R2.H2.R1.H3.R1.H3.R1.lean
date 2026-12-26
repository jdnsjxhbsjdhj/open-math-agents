import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.lean

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1.H3`
(good-prime modularity for reduced semistable integral short Weierstrass curves with a rational
3-isogeny) to four independent pillars:

1. `H1`: Invariance of `WeierstrassCurve.LFunction`, `HasGoodReduction`, and `HasAdditiveReduction`
   under admissible `VariableChange ℚ`.
2. `H2`: Existence of a globally minimal semistable integral model `W : WeierstrassCurve ℤ`
   (`W.Δ ≠ 0`, `IsCoprime W.c₄ W.Δ`) isomorphic over `ℚ` to any locally semistable elliptic curve.
3. `H3`: Good-prime `LFunction` point-count formula for any integral `W : WeierstrassCurve ℤ`
   with `W.Δ ≠ 0`: `(W.baseChange ℚ).LFunction p = p + 1 - Nat.card W(ZMod p)` for `p ∤ W.Δ`.
4. `H4`: Pure good-prime modularity for globally minimal semistable integral curves
   `W : WeierstrassCurve ℤ` with a rational root of `Ψ₃` (Wiles 3-5 switch + Taylor-Wiles).

Unconditionally in `main`, we prove:
- exact transformation of `Ψ₃` under `VariableChange ℚ`;
- local minimality and exact good-reduction criterion `HasGoodReduction ↔ ¬ (p : ℤ) ∣ W.Δ`
  for globally minimal semistable `W : WeierstrassCurve ℤ`;
- good reduction of `⟨0, 0, 0, A, B⟩` at all primes `p ∤ 2 * |4A³ + 27B²|`;
- exact equality of the explicit squarefree conductor `N` of `⟨0, 0, 0, A, B⟩` with
  `∏ p ∈ W.Δ.natAbs.primeFactors, p`, transporting the cusp form across `N` via `CuspForm.copy`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H3_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing IsLocalRing
open IsDedekindDomain.HeightOneSpectrum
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

private lemma psi3_eval_short (A B : ℤ) (x : ℚ) :
    ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).Ψ₃).eval x =
      3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 := by
  simp [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma psi3_variableChange_eval (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) (x : ℚ) :
    ((C • W).Ψ₃).eval ((C.u⁻¹ : ℚˣ) ^ 2 * (x - C.r)) =
      ((C.u⁻¹ : ℚˣ) : ℚ) ^ 8 * (W.Ψ₃).eval x := by
  simp only [WeierstrassCurve.Ψ₃, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat,
    WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆, WeierstrassCurve.variableChange_b₈]
  ring

private lemma exists_psi3_root_variableChange_iff (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) :
    (∃ x : ℚ, ((C • W).Ψ₃).eval x = 0) ↔ (∃ x : ℚ, (W.Ψ₃).eval x = 0) := by
  constructor
  · rintro ⟨y, hy⟩
    have hinv := psi3_variableChange_eval (C • W) C⁻¹ y
    rw [inv_smul_smul, hy, mul_zero] at hinv
    exact ⟨((C⁻¹.u⁻¹ : ℚˣ) : ℚ) ^ 2 * (y - C⁻¹.r), hinv⟩
  · rintro ⟨x, hx⟩
    have hfwd := psi3_variableChange_eval W C x
    rw [hx, mul_zero] at hfwd
    exact ⟨((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * (x - C.r), hfwd⟩

private lemma intCurve_baseChange_isIntegral (W : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsIntegral (v.adicCompletionIntegers ℚ) := by
  refine WeierstrassCurve.isIntegral_of_exists_lift (v.adicCompletionIntegers ℚ)
    ⟨(W.a₁ : v.adicCompletionIntegers ℚ), ?_⟩ ⟨(W.a₂ : v.adicCompletionIntegers ℚ), ?_⟩
    ⟨(W.a₃ : v.adicCompletionIntegers ℚ), ?_⟩ ⟨(W.a₄ : v.adicCompletionIntegers ℚ), ?_⟩
    ⟨(W.a₆ : v.adicCompletionIntegers ℚ), ?_⟩
  all_goals simp [WeierstrassCurve.baseChange]

private lemma good_reduction_of_int_not_dvd (W : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum (RingOfIntegers ℚ))
    (hndvd : ¬ ((Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℤ) ∣ W.Δ)) :
    (((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
  let K := v.adicCompletion ℚ
  let R := v.adicCompletionIntegers ℚ
  let WK : WeierstrassCurve K := (W.baseChange ℚ).baseChange K
  let Wmin := WK.minimal R
  have hInt : WK.IsIntegral R := intCurve_baseChange_isIntegral W v
  have hWK_Δ : WK.Δ = algebraMap R K (W.Δ : R) := by
    simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : R ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField R ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  have hp_card : Nat.card (IsLocalRing.ResidueField R) = (p : ℕ) := residueField_card_eq_prime v
  rw [hp_card] at hndvd
  have hval_Δ : valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ = 1 := by
    rw [hWK_Δ]
    refine le_antisymm (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R))
      (le_of_not_gt fun hlt => ?_)
    have hmem : (W.Δ : R) ∈ IsLocalRing.maximalIdeal R :=
      (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R)).mp hlt
    have hres : IsLocalRing.residue R (W.Δ : R) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    have hz : (W.Δ : ZMod p) = 0 := by
      have h0 : e (IsLocalRing.residue R (W.Δ : R)) = 0 := by rw [hres, map_zero]
      simpa using h0
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp hz)
  have hWmin_min : Wmin.IsMinimal R := inferInstance
  let C : VariableChange K := (WK.exists_isMinimal R).choose
  have hCW : C • WK = Wmin := rfl
  have hCinv : C⁻¹ • Wmin = WK := by rw [← hCW, inv_smul_smul]
  have hle : valuation_Δ_aux R WK ≤ valuation_Δ_aux R Wmin := by
    by_cases h : valuation_Δ_aux R Wmin ≤ valuation_Δ_aux R WK
    · simpa only [one_smul, hCinv] using
        hWmin_min.val_Δ_maximal.2 (show (C⁻¹ • Wmin).IsIntegral R by rw [hCinv]; exact hInt)
          (by simpa only [one_smul, hCinv] using h)
    · exact le_of_not_ge h
  have hval_Wmin : valuation K (IsDiscreteValuationRing.maximalIdeal R) Wmin.Δ = 1 := by
    have hge : (1 : WithZero (Multiplicative ℤ)) ≤
        valuation K (IsDiscreteValuationRing.maximalIdeal R) Wmin.Δ := by
      have h1 : (valuation_Δ_aux R WK : WithZero (Multiplicative ℤ)) ≤
          (valuation_Δ_aux R Wmin : WithZero (Multiplicative ℤ)) := hle
      rwa [valuation_Δ_aux_eq_of_isIntegral R WK, valuation_Δ_aux_eq_of_isIntegral R Wmin,
        hval_Δ] at h1
    have hle1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) Wmin.Δ ≤ 1 := by
      rw [← valuation_Δ_aux_eq_of_isIntegral R Wmin]
      exact (valuation_Δ_aux R Wmin).2
    exact le_antisymm hle1 hge
  exact (hasGoodReduction_iff R Wmin).mpr ⟨hWmin_min, hval_Wmin⟩

private lemma good_reduction_iff_not_dvd_of_isCoprime (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hcop : IsCoprime W.c₄ W.Δ) (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    let K := v.adicCompletion ℚ
    let R := v.adicCompletionIntegers ℚ
    let Wmin := ((W.baseChange ℚ).baseChange K).minimal R
    Wmin.HasGoodReduction R ↔
      ¬ ((Nat.card (IsLocalRing.ResidueField R) : ℤ) ∣ W.Δ) := by
  intro K R Wmin
  constructor
  · intro hgood hdvd
    let WK : WeierstrassCurve K := (W.baseChange ℚ).baseChange K
    have hInt : WK.IsIntegral R := intCurve_baseChange_isIntegral W v
    have hWK_Δ : WK.Δ = algebraMap R K (W.Δ : R) := by
      simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have hWK_c₄ : WK.c₄ = algebraMap R K (W.c₄ : R) := by
      simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
    have hcopR : (W.c₄ : R) ∉ IsLocalRing.maximalIdeal R ∨ (W.Δ : R) ∉ IsLocalRing.maximalIdeal R := by
      by_contra h
      push Not at h
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        have heq : (a : R) * (W.c₄ : R) + (b : R) * (W.Δ : R) = 1 := by
          rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, hab, Int.cast_one]
        rw [← heq]
        exact (IsLocalRing.maximalIdeal R).add_mem
          ((IsLocalRing.maximalIdeal R).mul_mem_left _ h.1)
          ((IsLocalRing.maximalIdeal R).mul_mem_left _ h.2)
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hval_one : valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.c₄ = 1 ∨
        valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ = 1 := by
      rcases hcopR with hc4 | hD
      · left
        rw [hWK_c₄]
        refine le_antisymm (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (W.c₄ : R))
          (le_of_not_gt fun hlt => ?_)
        exact hc4 ((valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) (W.c₄ : R)).mp hlt)
      · right
        rw [hWK_Δ]
        refine le_antisymm (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R))
          (le_of_not_gt fun hlt => ?_)
        exact hD ((valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R)).mp hlt)
    have hWK_min : WK.IsMinimal R := by
      refine ⟨⟨by simpa using hInt, fun C hC _ => ?_⟩⟩
      change (valuation_Δ_aux R (C • WK) : WithZero (Multiplicative ℤ)) ≤
        (valuation_Δ_aux R ((1 : VariableChange K) • WK) : WithZero (Multiplicative ℤ))
      haveI : (C • WK).IsIntegral R := hC
      rw [one_smul, valuation_Δ_aux_eq_of_isIntegral R (C • WK), valuation_Δ_aux_eq_of_isIntegral R WK]
      rcases hval_one with hc4 | hD
      · have hc4_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • WK).c₄ ≤ 1 := by
          rw [← integralModel_c₄_eq R (C • WK)]
          exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) ((C • WK).integralModel R).c₄
        rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc4, mul_one] at hc4_le
        have hu_inv_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have h4 : (1 : WithZero (Multiplicative ℤ)) <
              (valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 4 :=
            one_lt_pow₀ hgt (by norm_num)
          exact not_lt_of_ge hc4_le h4
        rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow]
        have h12 : (valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 12 ≤ 1 :=
          pow_le_one₀ zero_le' hu_inv_le
        calc (valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 12 *
              valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ
            ≤ 1 * valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ :=
              mul_le_mul_of_nonneg_right h12 zero_le'
          _ = valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ := one_mul _
      · rw [hD, ← valuation_Δ_aux_eq_of_isIntegral R (C • WK)]
        exact (valuation_Δ_aux R (C • WK)).2
    let C : VariableChange K := (WK.exists_isMinimal R).choose
    have hCW : C • WK = Wmin := rfl
    have hWmin_min : Wmin.IsMinimal R := inferInstance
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
            hWmin_min.val_Δ_maximal.2 (show (C⁻¹ • Wmin).IsIntegral R by rw [hCinv]; exact hInt)
              (by simpa only [one_smul, hCinv] using h)
        · exact le_of_not_ge h
      have heq_aux : (valuation_Δ_aux R Wmin : WithZero (Multiplicative ℤ)) =
          (valuation_Δ_aux R WK : WithZero (Multiplicative ℤ)) :=
        congrArg Subtype.val (le_antisymm hle1 hle2)
      rwa [valuation_Δ_aux_eq_of_isIntegral R Wmin, valuation_Δ_aux_eq_of_isIntegral R WK] at heq_aux
    let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
    let : Fact (p : ℕ).Prime := ⟨p.2⟩
    let e₁ : R ≃+* ℤ_[p] :=
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    let e : IsLocalRing.ResidueField R ≃+* ZMod p :=
      (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
    have hp_card : Nat.card (IsLocalRing.ResidueField R) = (p : ℕ) := residueField_card_eq_prime v
    rw [hp_card] at hdvd
    have hz : (W.Δ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mpr hdvd
    have hres : IsLocalRing.residue R (W.Δ : R) = 0 := by
      apply e.injective
      simpa using hz
    have hmem : (W.Δ : R) ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.residue_eq_zero_iff _).mp hres
    have hlt : valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ < 1 := by
      rw [hWK_Δ]
      exact (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R)).mpr hmem
    exact hlt.ne (hval_Δ_eq.symm.trans hgood.goodReduction)
  · exact good_reduction_of_int_not_dvd W v

/-- Invariance of `WeierstrassCurve.LFunction`, `HasGoodReduction`, and `HasAdditiveReduction`
under admissible `VariableChange ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : VariableChange ℚ),
    (C • E).LFunction = E.LFunction ∧
    ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((((C • E).baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) ↔
        ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) ∧
      ((((C • E).baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ) ↔
        ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ))

/-- Existence of a globally minimal semistable integral model `W : WeierstrassCurve ℤ`
isomorphic over `ℚ` to any locally semistable elliptic curve over `ℚ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    ∃ (W : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      W.Δ ≠ 0 ∧ IsCoprime W.c₄ W.Δ ∧ C • E = W.baseChange ℚ

/-- Good-prime `LFunction` point-count formula for an integral Weierstrass curve over `ℤ`. -/
def H3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.Δ) →
      (W.baseChange ℚ).LFunction p =
        (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)

/-- Good-prime modularity for globally minimal semistable integral Weierstrass curves with a
rational 3-isogeny (Wiles 3-5 switch and Taylor-Wiles). -/
def H4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
      f ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
        (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
          (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ℂ) * f τ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1.H3 := by
  intro hvar hmin hcount hmod A B hAB _
  dsimp only
  intro hsemi hred
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  let E_int : WeierstrassCurve ℤ := ⟨0, 0, 0, A, B⟩
  have hE_eq : E = E_int.baseChange ℚ := by
    ext <;> simp [E, E_int, WeierstrassCurve.baseChange]
  have hE_ell : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    have hΔ : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hAB)
  obtain ⟨W, C, hWΔ, hWcop, hCE⟩ := hmin E hsemi
  have hvarE := hvar E C
  have hW_psi3 : ∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0 := by
    rw [← hCE, exists_psi3_root_variableChange_iff]
    obtain ⟨x, hx⟩ := hred
    exact ⟨x, by simpa [E, psi3_eval_short] using hx⟩
  let S_E : Finset ℕ :=
    (2 * (4 * A ^ 3 + 27 * B ^ 2).natAbs).primeFactors.filter (fun p =>
      ∃ hp : p.Prime,
        let v : HeightOneSpectrum (RingOfIntegers ℚ) :=
          (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp⟩
        ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ))
  let S_W : Finset ℕ := W.Δ.natAbs.primeFactors
  have hS_eq : S_W = S_E := by
    ext p
    simp only [S_W, S_E, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpW, hWΔ0⟩
      let v : HeightOneSpectrum (RingOfIntegers ℚ) :=
        (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp⟩
      have hv_card : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
        rw [residueField_card_eq_prime v]
        dsimp [v]
        rw [(Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).apply_symm_apply ⟨p, hp⟩]
      have hpdvdW : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr hpW
      have hngoodW : ¬ (((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
        have hiff := good_reduction_iff_not_dvd_of_isCoprime W hWΔ hWcop v
        dsimp only at hiff
        rw [hv_card] at hiff
        exact mt hiff.mp (not_not.mpr hpdvdW)
      have hngoodE : ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
        have hv := (hvarE.2 v).1
        rw [hCE] at hv
        exact mt hv.mpr hngoodW
      have hpdvdE : p ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2).natAbs := by
        by_contra hndvd
        have hndvd_Δ : ¬ ((p : ℤ) ∣ E_int.Δ) := by
          intro hdiv
          have hΔE : E_int.Δ = -((2 : ℤ) ^ 4 * (4 * A ^ 3 + 27 * B ^ 2)) := by
            simp [E_int, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
              WeierstrassCurve.b₆, WeierstrassCurve.b₈]
            ring
          rw [hΔE] at hdiv
          have hdiv' : (p : ℤ) ∣ (2 : ℤ) ^ 4 * (4 * A ^ 3 + 27 * B ^ 2) :=
            dvd_neg.mp hdiv
          rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv' with h2 | hABd
          · have hp2 : (p : ℤ) ∣ 2 := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h2
            exact hndvd (dvd_mul_of_dvd_left (Int.ofNat_dvd.mp hp2) _)
          · exact hndvd (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp hABd) 2)
        have hgoodE := good_reduction_of_int_not_dvd E_int v (by rw [hv_card]; exact hndvd_Δ)
        rw [← hE_eq] at hgoodE
        exact hngoodE hgoodE
      exact ⟨⟨hp, hpdvdE, mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hAB)⟩, ⟨hp, hngoodE⟩⟩
    · rintro ⟨⟨hp, _, _⟩, ⟨hp', hngoodE⟩⟩
      let v : HeightOneSpectrum (RingOfIntegers ℚ) :=
        (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp⟩
      have hv_card : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
        rw [residueField_card_eq_prime v]
        dsimp [v]
        rw [(Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).apply_symm_apply ⟨p, hp⟩]
      have hngoodW : ¬ (((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
        have hv := (hvarE.2 v).1
        rw [hCE] at hv
        exact mt hv.mp hngoodE
      have hpdvdW : (p : ℤ) ∣ W.Δ := by
        have hiff := good_reduction_iff_not_dvd_of_isCoprime W hWΔ hWcop v
        dsimp only at hiff
        rw [hv_card] at hiff
        exact not_not.mp (mt hiff.mpr hngoodW)
      exact ⟨hp, Int.ofNat_dvd_left.mp hpdvdW, Int.natAbs_ne_zero.mpr hWΔ⟩
  have hN_eq : (∏ p ∈ S_W, p) = (∏ p ∈ S_E, p) := by rw [hS_eq]
  obtain ⟨f, hf_ne, hf_hecke⟩ := hmod W hWΔ hWcop hW_psi3
  let f' : CuspForm ((Gamma0 (∏ p ∈ S_E, p)).map (mapGL ℝ)) 2 :=
    f.copy f rfl (by rw [hN_eq])
  refine ⟨f', ?_, ?_⟩
  · intro hf'0
    apply hf_ne
    ext z
    exact DFunLike.congr_fun hf'0 z
  · intro p hp hpN τ
    have hpNW : ¬ p ∣ ∏ q ∈ S_W, q := by rwa [hN_eq]
    have hndvdW : ¬ ((p : ℤ) ∣ W.Δ) := by
      intro hdvd
      apply hpNW
      exact Finset.dvd_prod_of_mem id
        (Nat.mem_primeFactors.mpr ⟨hp, Int.ofNat_dvd_left.mp hdvd, Int.natAbs_ne_zero.mpr hWΔ⟩)
    have hLE : E.LFunction p = (W.baseChange ℚ).LFunction p := by
      have h := congrFun (congrArg DFunLike.coe hvarE.1) p
      rw [hCE] at h
      exact h.symm
    have hcnt := hcount W hWΔ p hp hndvdW
    change (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
      (E.LFunction p : ℂ) * f τ
    rw [hLE, hcnt]
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one] using
      hf_hecke p hp hpNW τ

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H3_R1
