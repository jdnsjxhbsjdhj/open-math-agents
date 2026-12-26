import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1.H3`
(minimal-level conductor support and primitivity for rational short Weierstrass elliptic curves)
to three independent components:

1. `H1`: Invariance of `WeierstrassCurve.LFunction`, `HasGoodReduction`, and `HasAdditiveReduction`
   under admissible `VariableChange ℚ`.
2. `H2`: Existence of a globally minimal integral model `W : WeierstrassCurve ℤ` (`W.Δ ≠ 0`,
   locally minimal at every finite place `v`) isomorphic over `ℚ` to any elliptic curve over `ℚ`.
3. `H3`: Pure Carayol minimal-level conductor support (`p ∣ N ↔ (p : ℤ) ∣ W.Δ`) and primitivity
   for globally minimal integral Weierstrass curves `W : WeierstrassCurve ℤ`.

Unconditionally in `main`, we transport `E = ⟨0, 0, 0, A, B⟩` to its globally minimal integral
model `W : WeierstrassCurve ℤ` via `H1` and `H2`, prove `HasGoodReduction ↔ ¬ (p_v : ℤ) ∣ W.Δ`
at every finite place `v`, and deduce conductor support and primitivity from `H3`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1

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

/-- Carayol minimal-level conductor support (`p ∣ N ↔ (p : ℤ) ∣ W.Δ`) and primitivity for
globally minimal integral Weierstrass curves `W : WeierstrassCurve ℤ`. -/
def H3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ)) →
    ∀ (N : ℕ), 0 < N →
      ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2),
        (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = ((W.baseChange ℚ).LFunction n : ℂ)) →
        (∀ M : ℕ, 0 < M → M < N →
          ¬ ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
            ∀ n : ℕ, 1 ≤ n → (qExpansion 1 g).coeff n = ((W.baseChange ℚ).LFunction n : ℂ)) →
        (∀ p : ℕ, p.Prime → (p ∣ N ↔ (p : ℤ) ∣ W.Δ)) ∧
        ∀ D : ℕ, 0 < D → D ∣ N → D < N →
          ∀ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
            let d : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
            d 1 = 1 →
            (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
              d (p * n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * d (n / p) else 0) =
                d p * d n) →
            ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ N → d p = ((W.baseChange ℚ).LFunction p : ℂ))

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1.H3 := by
  intro hvar hmin hcar A B hAB
  dsimp only
  intro N hN f hf hminN
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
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
  have hL : (W.baseChange ℚ).LFunction = E.LFunction := by
    rw [← hCE]
    exact hvarE.1
  have hfW : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = ((W.baseChange ℚ).LFunction n : ℂ) := by
    intro n hn
    rw [hL]
    exact hf n hn
  have hminW : ∀ M : ℕ, 0 < M → M < N →
      ¬ ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (qExpansion 1 g).coeff n = ((W.baseChange ℚ).LFunction n : ℂ) := by
    intro M hM hMN
    simpa only [hL] using hminN M hM hMN
  obtain ⟨hN_dvd, hprimW⟩ := hcar W hWΔ hWmin N hN f hfW hminW
  refine ⟨fun v => ?_, fun D hD hDN hDlt g => ?_⟩
  · have hp : (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime := by
      rw [residueField_card_eq_prime v]
      exact (Rat.HeightOneSpectrum.primesEquiv v).2
    rw [hN_dvd _ hp]
    have hgood_iff := globalMinimal_goodReduction_iff W hWΔ hWmin v
    dsimp only at hgood_iff
    have hvar_good := (hvarE.2 v).1
    rw [hCE] at hvar_good
    rw [← hvar_good, hgood_iff, not_not]
  · intro hd1 hdrec hmatch
    refine hprimW D hD hDN hDlt g hd1 hdrec ?_
    intro p hp hpN
    rw [hL]
    exact hmatch p hp hpN

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1
