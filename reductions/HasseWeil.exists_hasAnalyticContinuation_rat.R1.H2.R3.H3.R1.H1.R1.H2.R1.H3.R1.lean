import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.lean

/-!
Reduces the Wiles 3-5 switch for semistable integral short Weierstrass elliptic curves over `ℚ`
(`OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1.H3`) to four
independent components:

1. `H1`: Invariance of `WeierstrassCurve.LFunction`, `HasGoodReduction`, and `HasAdditiveReduction`
   under admissible `VariableChange ℚ`.
2. `H2`: Existence of a globally minimal semistable integral model `W : WeierstrassCurve ℤ`
   (`W.Δ ≠ 0`, `IsCoprime W.c₄ W.Δ`) isomorphic over `ℚ` to any locally semistable elliptic curve.
3. `H3`: Good-prime `LFunction` point-count identity for any integral `W : WeierstrassCurve ℤ`
   with `W.Δ ≠ 0`: at every prime `p` not dividing `W.Δ`,
   `(W.baseChange ℚ).LFunction p = p + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point`.
4. `H4`: Pure Wiles 3-5 switch for globally minimal semistable integral Weierstrass curves
   `W : WeierstrassCurve ℤ` (stated purely in terms of `IsCoprime c₄ Δ`, `Ψ₃`, and mod-5
   point counts over `ZMod p`).

Unconditionally in `main`, we prove:
- exact transformation of the 3-division polynomial `Ψ₃` under `VariableChange ℚ`;
- local minimality, semistability, and the equivalence `HasGoodReduction ↔ ¬ (p : ℤ) ∣ W.Δ`
  for any `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` and `IsCoprime W.c₄ W.Δ`;
- conversion of any elliptic curve over `ℚ` to an integral short Weierstrass model
  `⟨0, 0, 0, A', B'⟩` with `4 * A'^3 + 27 * B'^2 ≠ 0`;
- assembly of `H1`, `H2`, `H3`, and `H4` to establish the short-Weierstrass 3-5 switch.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1

open IsDedekindDomain NumberField WeierstrassCurve IsDiscreteValuationRing IsLocalRing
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

private lemma intCurve_baseChange_isIntegral (W : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsIntegral (v.adicCompletionIntegers ℚ) := by
  refine WeierstrassCurve.isIntegral_of_exists_lift (v.adicCompletionIntegers ℚ)
    ⟨(W.a₁ : v.adicCompletionIntegers ℚ), ?_⟩ ⟨(W.a₂ : v.adicCompletionIntegers ℚ), ?_⟩
    ⟨(W.a₃ : v.adicCompletionIntegers ℚ), ?_⟩ ⟨(W.a₄ : v.adicCompletionIntegers ℚ), ?_⟩
    ⟨(W.a₆ : v.adicCompletionIntegers ℚ), ?_⟩
  all_goals simp [WeierstrassCurve.baseChange]

private lemma isMinimal_and_semistable_of_isCoprime (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hcop : IsCoprime W.c₄ W.Δ) (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    let K := v.adicCompletion ℚ
    let R := v.adicCompletionIntegers ℚ
    let Wmin := ((W.baseChange ℚ).baseChange K).minimal R
    ¬ Wmin.HasAdditiveReduction R ∧
      (Wmin.HasGoodReduction R ↔
        ¬ ((Nat.card (IsLocalRing.ResidueField R) : ℤ) ∣ W.Δ)) := by
  intro K R Wmin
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
  have hΔK_ne : WK.Δ ≠ 0 := by
    have hq : WK.Δ = algebraMap ℚ K (W.Δ : ℚ) := by
      simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [hq]
    exact fun h0 => hΔ (Int.cast_injective (α := ℚ)
      ((map_eq_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mp h0))
  have hu_val_eq : valuation K (maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) = 1 := by
    have hmul : (valuation K (maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 12 *
        valuation K (maximalIdeal R) WK.Δ = valuation K (maximalIdeal R) WK.Δ := by
      rw [← map_pow, ← map_mul, ← WeierstrassCurve.variableChange_Δ, hCW, hval_Δ_eq]
    have hΔv_ne : valuation K (maximalIdeal R) WK.Δ ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hΔK_ne
    have hpow1 : (valuation K (maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 12 = 1 := by
      have := mul_right_cancel₀ hΔv_ne (hmul.trans (one_mul _).symm)
      exact this
    rcases lt_trichotomy (valuation K (maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) 1 with hlt | heq | hgt
    · have hne0 : valuation K (maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
      have : (valuation K (maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 12 < 1 :=
        pow_lt_one₀ zero_le' hlt (by norm_num)
      exact absurd hpow1 this.ne
    · exact heq
    · have : (1 : WithZero (Multiplicative ℤ)) <
          (valuation K (maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 12 :=
        one_lt_pow₀ hgt (by norm_num)
      exact absurd hpow1 this.ne'
  have hval_c4_eq : valuation K (maximalIdeal R) Wmin.c₄ = valuation K (maximalIdeal R) WK.c₄ := by
    rw [← hCW, WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hu_val_eq, one_pow, one_mul]
  refine ⟨fun hadd => ?_, ?_⟩
  · rcases hval_one with hc4 | hD
    · exact hadd.additiveReduction.ne (hval_c4_eq.trans hc4)
    · exact hadd.badReduction.ne (hval_Δ_eq.trans hD)
  · let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
    let : Fact (p : ℕ).Prime := ⟨p.2⟩
    let e₁ : R ≃+* ℤ_[p] :=
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    let e : IsLocalRing.ResidueField R ≃+* ZMod p :=
      (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
    have hp_card : Nat.card (IsLocalRing.ResidueField R) = (p : ℕ) := residueField_card_eq_prime v
    rw [hp_card, hasGoodReduction_iff, hval_Δ_eq, hWK_Δ]
    constructor
    · intro hgood hdvd
      have hz : (W.Δ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mpr hdvd
      have hres : IsLocalRing.residue R (W.Δ : R) = 0 := by
        apply e.injective
        simpa using hz
      have hmem : (W.Δ : R) ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.residue_eq_zero_iff _).mp hres
      exact ((valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R)).mpr hmem).ne hgood.2
    · intro hndvd
      refine ⟨hWmin_min, le_antisymm (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R))
        (le_of_not_gt fun hlt => ?_)⟩
      have hmem : (W.Δ : R) ∈ IsLocalRing.maximalIdeal R :=
        (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R)).mp hlt
      have hres : IsLocalRing.residue R (W.Δ : R) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr hmem
      have hz : (W.Δ : ZMod p) = 0 := by
        have h0 : e (IsLocalRing.residue R (W.Δ : R)) = 0 := by rw [hres, map_zero]
        simpa using h0
      exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp hz)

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

/-- Wiles 3-5 switch for globally minimal semistable integral Weierstrass curves over `ℤ`. -/
def H4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    ∃ W' : WeierstrassCurve ℤ, W'.Δ ≠ 0 ∧ IsCoprime W'.c₄ W'.Δ ∧
      (∀ x : ℚ, ((W'.baseChange ℚ).Ψ₃).eval x ≠ 0) ∧
      ∀ p : ℕ, p.Prime → p ≠ 5 → ¬ ((p : ℤ) ∣ W.Δ) → ¬ ((p : ℤ) ∣ W'.Δ) →
        (((p : ℤ) + 1 - (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ZMod 5) =
        (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ZMod 5)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1.H3 := by
  intro hvar hmin hcount hswitch A B hAB E hno_add hred
  have hE_ell : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    have hΔ : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hAB)
  obtain ⟨W, C, hWΔ, hWcop, hCE⟩ := hmin E hno_add
  have hW_psi3 : ∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0 := by
    rw [← hCE, exists_psi3_root_variableChange_iff]
    obtain ⟨x, hx⟩ := hred
    exact ⟨x, by simpa [E, psi3_eval_short] using hx⟩
  obtain ⟨W', hW'Δ, hW'cop, hW'_irred, hcong⟩ := hswitch W hWΔ hWcop hW_psi3
  have hW'_ell : (W'.baseChange ℚ).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ]
    simpa [eq_intCast] using (Int.cast_ne_zero (α := ℚ)).mpr hW'Δ
  obtain ⟨C', A', B', hAB', hC'W'⟩ := exists_short_integral_model (W'.baseChange ℚ)
  let E' : WeierstrassCurve ℚ := ⟨0, 0, 0, (A' : ℚ), (B' : ℚ)⟩
  have hvarE := hvar E C
  have hvarW' := hvar (W'.baseChange ℚ) C'
  refine ⟨A', B', hAB', ?_, ?_, ?_⟩
  · intro v
    have hv := (hvarW'.2 v).2
    rw [hC'W'] at hv
    rw [hv]
    exact (isMinimal_and_semistable_of_isCoprime W' hW'Δ hW'cop v).1
  · rintro ⟨x, hx⟩
    have hrootE' : ∃ y : ℚ, ((⟨0, 0, 0, (A' : ℚ), (B' : ℚ)⟩ : WeierstrassCurve ℚ).Ψ₃).eval y = 0 :=
      ⟨x, by simpa [psi3_eval_short] using hx⟩
    rw [← hC'W', exists_psi3_root_variableChange_iff] at hrootE'
    obtain ⟨y, hy⟩ := hrootE'
    exact hW'_irred y hy
  · intro p hp hp5 hgood
    let v : HeightOneSpectrum (RingOfIntegers ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp⟩
    have hv_card : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
      rw [residueField_card_eq_prime v]
      dsimp [v]
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).apply_symm_apply ⟨p, hp⟩]
    obtain ⟨hgoodE, hgoodE'⟩ := hgood v hv_card
    have hgoodW : (((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
      rw [← hCE]
      exact (hvarE.2 v).1.mpr hgoodE
    have hgoodW' : (((W'.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
      have hv := (hvarW'.2 v).1
      rw [hC'W'] at hv
      exact hv.mp hgoodE'
    have hndvdW : ¬ ((p : ℤ) ∣ W.Δ) := by
      have hiff := (isMinimal_and_semistable_of_isCoprime W hWΔ hWcop v).2
      rw [hv_card] at hiff
      exact hiff.mp hgoodW
    have hndvdW' : ¬ ((p : ℤ) ∣ W'.Δ) := by
      have hiff := (isMinimal_and_semistable_of_isCoprime W' hW'Δ hW'cop v).2
      rw [hv_card] at hiff
      exact hiff.mp hgoodW'
    have hLE : E.LFunction p = (W.baseChange ℚ).LFunction p := by
      have h := congrFun (congrArg DFunLike.coe hvarE.1) p
      rw [hCE] at h
      exact h.symm
    have hLE' : E'.LFunction p = (W'.baseChange ℚ).LFunction p := by
      have h := congrFun (congrArg DFunLike.coe hvarW'.1) p
      rw [hC'W'] at h
      exact h
    rw [hLE', hLE, hcount W' hW'Δ p hp hndvdW', hcount W hWΔ p hp hndvdW]
    simpa using hcong p hp hp5 hndvdW hndvdW'

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1
