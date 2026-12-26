import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
Reduces Wiles / Taylor-Wiles modularity lifting (`R = T`) at `ℓ = 3` for semistable integral
short Weierstrass elliptic curves over `ℚ` without a rational 3-isogeny
(`OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1.H2`) to four
independent components:

1. `H1`: Invariance of `WeierstrassCurve.LFunction`, `HasGoodReduction`, and `HasAdditiveReduction`
   under admissible `VariableChange ℚ`.
2. `H2`: Existence of a globally minimal semistable integral model `W : WeierstrassCurve ℤ`
   (`W.Δ ≠ 0`, `IsCoprime W.c₄ W.Δ`) isomorphic over `ℚ` to any locally semistable elliptic curve.
3. `H3`: Good-prime `LFunction` point-count identity for any integral `W : WeierstrassCurve ℤ`
   with `W.Δ ≠ 0`: at every prime `p` not dividing `W.Δ`,
   `(W.baseChange ℚ).LFunction p = p + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point`.
4. `H4`: Pure `R = T` modularity lifting at `ℓ = 3` for globally minimal semistable integral
   Weierstrass curves `W : WeierstrassCurve ℤ` without a rational 3-isogeny, formulated with
   exact squarefree conductor `N = ∏ p ∈ W.Δ.natAbs.primeFactors, p`, a maximal ideal `I` of a
   subring `R ≤ ℂ` with `(3 : R) ∈ I`, and point counts over `ZMod p`.

Unconditionally in `main`, we prove:
- exact transformation of the 3-division polynomial `Ψ₃` under `VariableChange ℚ`;
- local minimality, semistability, and the equivalence `HasGoodReduction ↔ ¬ (p : ℤ) ∣ W.Δ`
  for any `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` and `IsCoprime W.c₄ W.Δ`;
- exact equality of the filtered short-Weierstrass conductor and the squarefree radical
  `∏ p ∈ W.Δ.natAbs.primeFactors, p`, together with `3 * M * N ∣ K`;
- conversion of the `ZMod 3` ring homomorphism on `Subring.closure` into a maximal ideal
  `I = RingHom.ker φ` with `(3 : R) ∈ I`;
- assembly of `H1`, `H2`, `H3`, and `H4` to establish the target `ℓ = 3` lifting statement.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1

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

private lemma shortCurve_hasGoodReduction_of_not_dvd (A B : ℤ)
    (v : HeightOneSpectrum (RingOfIntegers ℚ))
    (hnd : ¬ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣
      (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs) :
    (((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).baseChange
        (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W0 : WeierstrassCurve ℤ := ⟨0, 0, 0, A, B⟩
  let WK : WeierstrassCurve K := ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).baseChange K)
  have hWK_eq : WK = (W0.baseChange ℚ).baseChange K := by
    apply WeierstrassCurve.ext <;> simp [WK, W0, WeierstrassCurve.baseChange]
  have hInt : WK.IsIntegral R := by
    rw [hWK_eq]
    exact intCurve_baseChange_isIntegral W0 v
  have hW0_Δ : W0.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [W0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hWK_Δ : WK.Δ = algebraMap R K (W0.Δ : R) := by
    rw [hWK_eq]
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : R ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField R ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  have hd_not_mem : (W0.Δ : R) ∉ IsLocalRing.maximalIdeal R := by
    intro hmem
    have hres : IsLocalRing.residue R (W0.Δ : R) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (W0.Δ : R)).mpr hmem
    have hz : (W0.Δ : ZMod p) = 0 := by
      have h0 : e (IsLocalRing.residue R (W0.Δ : R)) = 0 := by rw [hres, map_zero]
      simpa using h0
    have hdvd_nat : (p : ℕ) ∣ W0.Δ.natAbs :=
      Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd W0.Δ p).mp hz)
    have habs : W0.Δ.natAbs = (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs := by
      rw [hW0_Δ, show (-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) =
        -(16 * (4 * A ^ 3 + 27 * B ^ 2)) by ring, Int.natAbs_neg]
    rw [habs] at hdvd_nat
    exact hnd (by simpa [residueField_card_eq_prime v, p] using hdvd_nat)
  have hval_W : valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ = 1 := by
    rw [hWK_Δ]
    refine le_antisymm (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (W0.Δ : R))
      (le_of_not_gt fun hlt => ?_)
    exact hd_not_mem
      ((valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) (W0.Δ : R)).mp hlt)
  let Wmin : WeierstrassCurve K := WK.minimal R
  have hmin : Wmin.IsMinimal R := inferInstance
  let C : VariableChange K := (WK.exists_isMinimal R).choose
  have hCW : C • WK = Wmin := rfl
  have hCinv : C⁻¹ • Wmin = WK := by rw [← hCW, inv_smul_smul]
  have hInt_inv : (C⁻¹ • Wmin).IsIntegral R := by rw [hCinv]; exact hInt
  have hle_aux : valuation_Δ_aux R Wmin ≤ valuation_Δ_aux R (C⁻¹ • Wmin) := by
    change (valuation_Δ_aux R Wmin : WithZero (Multiplicative ℤ)) ≤
      (valuation_Δ_aux R (C⁻¹ • Wmin) : WithZero (Multiplicative ℤ))
    rw [hCinv, valuation_Δ_aux_eq_of_isIntegral R WK, hval_W]
    exact (valuation_Δ_aux R Wmin).2
  have hge_aux : valuation_Δ_aux R (C⁻¹ • Wmin) ≤ valuation_Δ_aux R Wmin := by
    simpa only [one_smul] using
      hmin.val_Δ_maximal.2 hInt_inv (by simpa only [one_smul] using hle_aux)
  have hval_min : valuation K (IsDiscreteValuationRing.maximalIdeal R) Wmin.Δ = 1 := by
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤
        valuation K (IsDiscreteValuationRing.maximalIdeal R) Wmin.Δ := by
      have hge' : (valuation_Δ_aux R (C⁻¹ • Wmin) : WithZero (Multiplicative ℤ)) ≤
          (valuation_Δ_aux R Wmin : WithZero (Multiplicative ℤ)) := hge_aux
      rw [hCinv, valuation_Δ_aux_eq_of_isIntegral R WK, hval_W,
        valuation_Δ_aux_eq_of_isIntegral R Wmin] at hge'
      exact hge'
    have hle1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) Wmin.Δ ≤ 1 := by
      rw [← valuation_Δ_aux_eq_of_isIntegral R Wmin]
      exact (valuation_Δ_aux R Wmin).2
    exact le_antisymm hle1 h1
  exact { toIsMinimal := hmin, goodReduction := hval_min }

private lemma isMinimal_and_good_iff_of_isCoprime (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hcop : IsCoprime W.c₄ W.Δ) (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    let K := v.adicCompletion ℚ
    let R := v.adicCompletionIntegers ℚ
    let Wmin := ((W.baseChange ℚ).baseChange K).minimal R
    Wmin.HasGoodReduction R ↔
      ¬ ((Nat.card (IsLocalRing.ResidueField R) : ℤ) ∣ W.Δ) := by
  intro K R Wmin
  let WK : WeierstrassCurve K := (W.baseChange ℚ).baseChange K
  have hInt : WK.IsIntegral R := intCurve_baseChange_isIntegral W v
  have hWK_Δ : WK.Δ = algebraMap R K (W.Δ : R) := by
    simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hWK_c₄ : WK.c₄ = algebraMap R K (W.c₄ : R) := by
    simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hcopR : (W.c₄ : R) ∉ IsLocalRing.maximalIdeal R ∨
      (W.Δ : R) ∉ IsLocalRing.maximalIdeal R := by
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
  rw [hp_card, hasGoodReduction_iff, hval_Δ_eq, hWK_Δ]
  constructor
  · intro hgood hdvd
    have hz : (W.Δ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mpr hdvd
    have hres : IsLocalRing.residue R (W.Δ : R) = 0 := by
      apply e.injective
      simpa using hz
    have hmem : (W.Δ : R) ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.residue_eq_zero_iff _).mp hres
    exact ((valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R)).mpr hmem).ne
      hgood.2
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

private lemma ker_isMaximal_zmod3 {R : Type*} [CommRing R] (φ : R →+* ZMod 3) :
    (RingHom.ker φ).IsMaximal := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsurj : Function.Surjective φ := fun y =>
    ⟨(y.val : R), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J x hIJ hxI hxJ => ?_⟩
  · have h0 : φ 1 = 0 := h1
    rw [map_one] at h0
    exact one_ne_zero h0
  · have hφx : φ x ≠ 0 := hxI
    obtain ⟨y, hy⟩ := hsurj (φ x)⁻¹
    have hxy : 1 - y * x ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, hy, inv_mul_cancel₀ hφx, sub_self]
    have h1 : (1 : R) = (1 - y * x) + y * x := by ring
    rw [h1]
    exact J.add_mem (hIJ hxy) (J.mul_mem_left y hxJ)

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

/-- Pure `R = T` modularity lifting at `ℓ = 3` for globally minimal semistable integral
Weierstrass curves over `ℤ` without a rational 3-isogeny. -/
def H4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    (∃ (M S : ℕ), 0 < M ∧ 0 < S ∧ 3 * M * N ∣ S ∧
      ∃ (g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (c : ℕ → ℂ)
        (R : Subring ℂ) (I : Ideal R),
        g ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ τ : ℍ,
          (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            c p * g τ) ∧
        I.IsMaximal ∧ (3 : R) ∈ I ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ S →
          ∃ hmem : c p ∈ R,
            (⟨c p, hmem⟩ -
              (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R)) ∈ I) →
    ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
      f ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
        (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
          (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ℂ) * f τ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1.H2 := by
  intro hvar hmin hcount hlift A B hAB E hno_add hirred hres
  have hE_ell : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    have hΔ : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hAB)
  obtain ⟨W, C, hWΔ, hWcop, hCE⟩ := hmin E hno_add
  have hvarE := hvar E C
  have hW_irred : ∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0 := by
    intro x hx
    have hrootW : ∃ y : ℚ, ((W.baseChange ℚ).Ψ₃).eval y = 0 := ⟨x, hx⟩
    rw [← hCE, exists_psi3_root_variableChange_iff] at hrootW
    obtain ⟨y, hy⟩ := hrootW
    exact hirred ⟨y, by simpa [E, psi3_eval_short] using hy⟩
  let D : ℕ := (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (mul_ne_zero (by norm_num) hAB)
  let SE : Finset ℕ := D.primeFactors.filter (fun p =>
    ∃ v : HeightOneSpectrum (RingOfIntegers ℚ),
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ))
  have hS_eq : SE = W.Δ.natAbs.primeFactors := by
    ext p
    constructor
    · intro hp_mem
      have hfilt := Finset.mem_filter.mp hp_mem
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hfilt.1
      obtain ⟨v, hv_card, hbadE⟩ := hfilt.2
      have hbadW : ¬ (((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
        rw [← hCE]
        exact fun hgood => hbadE ((hvarE.2 v).1.mp hgood)
      have hdvdW : ((p : ℕ) : ℤ) ∣ W.Δ := by
        have hiff := isMinimal_and_good_iff_of_isCoprime W hWΔ hWcop v
        dsimp only at hiff
        rw [hv_card] at hiff
        by_contra hndvd
        exact hbadW (hiff.mpr hndvd)
      exact Nat.mem_primeFactors.mpr
        ⟨hp_prime, Int.ofNat_dvd_left.mp hdvdW, Int.natAbs_ne_zero.mpr hWΔ⟩
    · intro hp_mem
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hdvdW : ((p : ℕ) : ℤ) ∣ W.Δ :=
        Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp_mem)
      let v : HeightOneSpectrum (RingOfIntegers ℚ) :=
        (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp_prime⟩
      have hv_card : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
        rw [residueField_card_eq_prime v]
        dsimp [v]
        rw [(Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).apply_symm_apply ⟨p, hp_prime⟩]
      have hbadW : ¬ (((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
        have hiff := isMinimal_and_good_iff_of_isCoprime W hWΔ hWcop v
        dsimp only at hiff
        rw [hv_card] at hiff
        exact fun hgood => hiff.mp hgood hdvdW
      have hbadE : ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
        intro hgoodE
        apply hbadW
        rw [← hCE]
        exact (hvarE.2 v).1.mpr hgoodE
      have hp_dvd_D : p ∣ D := by
        by_contra hndvd
        exact hbadE (shortCurve_hasGoodReduction_of_not_dvd A B v (by rwa [hv_card]))
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_D, hD_pos.ne'⟩, ⟨v, hv_card, hbadE⟩⟩
  let NE : ℕ := ∏ p ∈ SE, p
  let NW : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
  have hN_eq : NE = NW := by
    simp only [NE, NW, hS_eq]
  have hNW_dvd_D : NW ∣ D := by
    rw [← hN_eq]
    have hsub : SE ⊆ D.primeFactors := Finset.filter_subset _ _
    have hdvd_all : ∀ s : Finset ℕ, s ⊆ D.primeFactors → (∏ p ∈ s, p) ∣ D := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have ha_mem : a ∈ D.primeFactors := hs (Finset.mem_insert_self a s)
        have ha_prime : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
        have ha_dvd : a ∣ D := Nat.dvd_of_mem_primeFactors ha_mem
        have hs_sub : s ⊆ D.primeFactors := fun x hx => hs (Finset.mem_insert_of_mem hx)
        have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hs_sub hq)
          exact (Nat.coprime_primes ha_prime hq_prime).mpr (fun heq => ha (heq ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd (ih hs_sub)
    exact hdvd_all SE hsub
  obtain ⟨M, hM_pos, g, c, hg_ne, hg_hecke, φ, hφ⟩ := hres
  let K : ℕ := 3 * M * D
  have hK_pos : 0 < K := Nat.mul_pos (Nat.mul_pos (by norm_num) hM_pos) hD_pos
  have h3MN_dvd_K : 3 * M * NW ∣ K := mul_dvd_mul_left (3 * M) hNW_dvd_D
  let R : Subring ℂ :=
    Subring.closure { z : ℂ | ∃ p : ℕ, p.Prime ∧ ¬ p ∣ K ∧ z = c p }
  have hI_max : (RingHom.ker φ).IsMaximal := ker_isMaximal_zmod3 φ
  have h3_mem : (3 : R) ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_ofNat]
    decide
  have hLE_eq : ∀ p : ℕ, E.LFunction p = (W.baseChange ℚ).LFunction p := fun p => by
    have h := congrFun (congrArg DFunLike.coe hvarE.1) p
    rw [hCE] at h
    exact h.symm
  have hnot_dvd_WΔ : ∀ p : ℕ, p.Prime → ¬ p ∣ NW → ¬ ((p : ℤ) ∣ W.Δ) := by
    intro p hp hnd hdvd
    apply hnd
    exact Finset.dvd_prod_of_mem _
      (Nat.mem_primeFactors.mpr ⟨hp, Int.ofNat_dvd_left.mp hdvd, Int.natAbs_ne_zero.mpr hWΔ⟩)
  have hlift_hyp : ∃ (M S : ℕ), 0 < M ∧ 0 < S ∧ 3 * M * NW ∣ S ∧
      ∃ (g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (c : ℕ → ℂ)
        (R : Subring ℂ) (I : Ideal R),
        g ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ τ : ℍ,
          (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            c p * g τ) ∧
        I.IsMaximal ∧ (3 : R) ∈ I ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ S →
          ∃ hmem : c p ∈ R,
            (⟨c p, hmem⟩ -
              (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R)) ∈ I := by
    refine ⟨M, K, hM_pos, hK_pos, h3MN_dvd_K, g, c, R, RingHom.ker φ, hg_ne, hg_hecke,
      hI_max, h3_mem, fun p hp hndK => ?_⟩
    have hndNW : ¬ p ∣ NW := fun hd =>
      hndK (dvd_trans hd (dvd_trans (dvd_mul_left NW (3 * M)) h3MN_dvd_K))
    have hndWΔ : ¬ ((p : ℤ) ∣ W.Δ) := hnot_dvd_WΔ p hp hndNW
    refine ⟨Subring.subset_closure ⟨p, hp, hndK, rfl⟩, ?_⟩
    simp only [RingHom.mem_ker, map_sub, map_add, map_one, map_natCast, map_intCast]
    have h1 := hφ p hp hndK
    rw [hLE_eq p, hcount W hWΔ p hp hndWΔ] at h1
    rw [h1]
    push_cast
    ring
  obtain ⟨f, hf_ne, hf_hecke⟩ := hlift W hWΔ hWcop hW_irred hlift_hyp
  change ∃ f : CuspForm ((Gamma0 NE).map (mapGL ℝ)) 2,
    f ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ NE → ∀ τ : ℍ,
      (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        (E.LFunction p : ℂ) * f τ
  rw [hN_eq]
  refine ⟨f, hf_ne, fun p hp hnd τ => ?_⟩
  have hndWΔ : ¬ ((p : ℤ) ∣ W.Δ) := hnot_dvd_WΔ p hp hnd
  rw [hLE_eq p, hcount W hWΔ p hp hndWΔ]
  simpa using hf_hecke p hp hnd τ

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1
