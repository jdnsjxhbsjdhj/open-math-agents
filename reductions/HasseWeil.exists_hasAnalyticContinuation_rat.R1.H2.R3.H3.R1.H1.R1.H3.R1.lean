import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
Reduces good-prime modularity for non-semistable integral short Weierstrass elliptic curves over `ℚ`
(`OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1.H3`, BCDT) to four
independent components:

1. `H1`: Invariance of `WeierstrassCurve.LFunction`, `HasGoodReduction`, and `HasAdditiveReduction`
   under admissible `VariableChange ℚ`.
2. `H2`: Existence of a globally minimal integral model `W : WeierstrassCurve ℤ` (`W.Δ ≠ 0`,
   locally minimal at every finite place `v`) isomorphic over `ℚ` to any elliptic curve over `ℚ`.
3. `H3`: Good-prime `LFunction` point-count identity for an integral `W : WeierstrassCurve ℤ`
   with `W.Δ ≠ 0` at every prime `p` not dividing `W.Δ`.
4. `H4`: Pure Breuil-Conrad-Diamond-Taylor good-prime modularity for globally minimal
   non-semistable integral Weierstrass curves `W : WeierstrassCurve ℤ` (`¬ IsCoprime W.c₄ W.Δ`).

Unconditionally in `main`, we prove for any globally minimal `W : WeierstrassCurve ℤ` with
`W.Δ ≠ 0` that:
- `HasGoodReduction ↔ ¬ (p_v : ℤ) ∣ W.Δ` at every finite place `v`;
- existence of an additive place implies `¬ IsCoprime W.c₄ W.Δ`;
- transporting via `H1`, `H2`, `H3`, and `H4` yields the exact bad-prime-supported level `N` and
  good-prime `T_p`-eigenform matching `E.LFunction p`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1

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

private lemma globalMinimal_local_props (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ))
    (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    let K := v.adicCompletion ℚ
    let R := v.adicCompletionIntegers ℚ
    let Wmin := ((W.baseChange ℚ).baseChange K).minimal R
    let p : ℕ := Nat.card (IsLocalRing.ResidueField R)
    (Wmin.HasGoodReduction R ↔ ¬ ((p : ℤ) ∣ W.Δ)) ∧
      (Wmin.HasAdditiveReduction R → (p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ) := by
  intro K R Wmin p
  let WK : WeierstrassCurve K := (W.baseChange ℚ).baseChange K
  have hWK_min : WK.IsMinimal R := hmin v
  have hWmin_min : Wmin.IsMinimal R := inferInstance
  let C : VariableChange K := (WK.exists_isMinimal R).choose
  have hCW : C • WK = Wmin := rfl
  have hWK_Δ : WK.Δ = algebraMap R K (W.Δ : R) := by
    simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hWK_c₄ : WK.c₄ = algebraMap R K (W.c₄ : R) := by
    simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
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
  have hΔK_ne : WK.Δ ≠ 0 := by
    have hq : WK.Δ = algebraMap ℚ K (W.Δ : ℚ) := by
      simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [hq]
    exact fun h0 => hΔ (Int.cast_injective (α := ℚ)
      ((map_eq_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mp h0))
  have hu_val_eq : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) = 1 := by
    have hmul : (valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 12 *
        valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ =
        valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ := by
      rw [← map_pow, ← map_mul, ← WeierstrassCurve.variableChange_Δ, hCW, hval_Δ_eq]
    have hpow1 : (valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 12 = 1 :=
      mul_right_cancel₀ ((Valuation.ne_zero_iff _).mpr hΔK_ne) (hmul.trans (one_mul _).symm)
    rcases lt_trichotomy (valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) 1 with
      hlt | heq | hgt
    · exact absurd hpow1 (pow_lt_one₀ zero_le' hlt (by norm_num)).ne
    · exact heq
    · exact absurd hpow1 (one_lt_pow₀ hgt (by norm_num)).ne'
  have hval_c4_eq : valuation K (IsDiscreteValuationRing.maximalIdeal R) Wmin.c₄ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.c₄ := by
    rw [← hCW, WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hu_val_eq, one_pow, one_mul]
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
  rw [hp_eq]
  constructor
  · rw [hasGoodReduction_iff, hval_Δ_eq, hWK_Δ, hdvd_iff_lt W.Δ]
    constructor
    · intro hg hlt; exact hlt.ne hg.2
    · intro hnotlt
      exact ⟨hWmin_min, le_antisymm (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R))
        (le_of_not_gt hnotlt)⟩
  · intro hadd
    rw [hdvd_iff_lt W.c₄, hdvd_iff_lt W.Δ, ← hWK_c₄, ← hWK_Δ, ← hval_c4_eq, ← hval_Δ_eq]
    exact ⟨hadd.additiveReduction, hadd.badReduction⟩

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

/-- Existence of a globally minimal integral model `W : WeierstrassCurve ℤ` isomorphic over `ℚ`
to any elliptic curve over `ℚ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (W : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      W.Δ ≠ 0 ∧ C • E = W.baseChange ℚ ∧
      ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ)

/-- Good-prime `LFunction` point-count formula for an integral Weierstrass curve over `ℤ`. -/
def H3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.Δ) →
      (W.baseChange ℚ).LFunction p =
        (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)

/-- Breuil-Conrad-Diamond-Taylor good-prime modularity for globally minimal non-semistable
integral Weierstrass curves `W : WeierstrassCurve ℤ`. -/
def H4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ)) →
    ¬ IsCoprime W.c₄ W.Δ →
    ∃ N : ℕ, 0 < N ∧
      (∀ p : ℕ, p.Prime → (p ∣ N ↔ (p : ℤ) ∣ W.Δ)) ∧
      ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ℂ) * f τ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1.H3 := by
  intro hvar hmin hcount hbcdt A B hAB E hadd
  have hE_ell : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    have hΔ : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hAB)
  obtain ⟨W, C, hWΔ, hCE, hWmin⟩ := hmin E
  have hvarE := hvar E C
  have hnotcop : ¬ IsCoprime W.c₄ W.Δ := by
    intro hcop
    obtain ⟨v, hv_add⟩ := hadd
    have hv_addW : (((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ) := by
      rw [← hCE]
      exact (hvarE.2 v).2.mpr hv_add
    obtain ⟨hc4, hD⟩ := (globalMinimal_local_props W hWΔ hWmin v).2 hv_addW
    obtain ⟨a, b, hab⟩ := hcop
    have hdvd1 : (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℤ) ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hc4 a) (dvd_mul_of_dvd_right hD b)
    have hprime : (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime := by
      rw [residueField_card_eq_prime v]
      exact (Rat.HeightOneSpectrum.primesEquiv v).2
    exact hprime.not_dvd_one (Int.ofNat_dvd.mp hdvd1)
  obtain ⟨N, hN_pos, hN_dvd, f, hf_ne, hf_hecke⟩ := hbcdt W hWΔ hWmin hnotcop
  refine ⟨N, hN_pos, fun v => ?_, f, hf_ne, fun p hp hpN τ => ?_⟩
  · have hp : (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime := by
      rw [residueField_card_eq_prime v]
      exact (Rat.HeightOneSpectrum.primesEquiv v).2
    rw [hN_dvd _ hp]
    have hgood_iff := (globalMinimal_local_props W hWΔ hWmin v).1
    have hvar_good := (hvarE.2 v).1
    rw [hCE] at hvar_good
    rw [← hvar_good, hgood_iff, not_not]
  · have hndvd : ¬ ((p : ℤ) ∣ W.Δ) := by
      rwa [← hN_dvd p hp]
    have hLE : E.LFunction p = (W.baseChange ℚ).LFunction p := by
      have h := congrFun (congrArg DFunLike.coe hvarE.1) p
      rw [hCE] at h
      exact h.symm
    rw [hLE, hcount W hWΔ p hp hndvd]
    simpa using hf_hecke p hp hpN τ

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1
