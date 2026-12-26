import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1

-- Credit: @bigdegenenergy

/-!
Proves `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1.H1`:
exact bad-reduction characterization of the explicit squarefree conductor attached to a
non-singular integral short Weierstrass curve `y^2 = x^3 + A x + B`.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H1

open IsDedekindDomain NumberField WeierstrassCurve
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

private lemma hasGoodReduction_of_not_dvd_disc (A B : ℤ)
    (v : HeightOneSpectrum (RingOfIntegers ℚ))
    (hndvd : ¬ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣
      2 * (4 * A ^ 3 + 27 * B ^ 2).natAbs) :
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ((E.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
  intro E
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W : WeierstrassCurve K := E.baseChange K
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hW_int : W.IsIntegral R := by
    refine WeierstrassCurve.isIntegral_of_exists_lift R
      ⟨0, by simp [W, E, WeierstrassCurve.baseChange]⟩
      ⟨0, by simp [W, E, WeierstrassCurve.baseChange]⟩
      ⟨0, by simp [W, E, WeierstrassCurve.baseChange]⟩
      ⟨(A : R), by simp [W, E, WeierstrassCurve.baseChange]⟩
      ⟨(B : R), by simp [W, E, WeierstrassCurve.baseChange]⟩
  let d : ℤ := -16 * (4 * A ^ 3 + 27 * B ^ 2)
  have hΔ_eq : W.Δ = algebraMap R K (d : R) := by
    have hEΔ : E.Δ = ((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : ℚ) := by
      simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast
      ring
    change (E.baseChange K).Δ = algebraMap R K (d : R)
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hEΔ, map_intCast, map_intCast]
  have hp_ndvd_d : ¬ ((p : ℕ) : ℤ) ∣ d := by
    intro hdvd
    have hnat : (p : ℕ) ∣ d.natAbs := Int.ofNat_dvd_left.mp hdvd
    have hdabs : d.natAbs = 16 * (4 * A ^ 3 + 27 * B ^ 2).natAbs := by
      simp [d, Int.natAbs_mul]
    rw [hdabs] at hnat
    rcases p.2.dvd_mul.mp hnat with h16 | hdisc
    · have h2 : (p : ℕ) ∣ 2 := p.2.dvd_of_dvd_pow (show (p : ℕ) ∣ 2 ^ 4 by simpa using h16)
      exact hndvd (dvd_mul_of_dvd_left h2 _)
    · exact hndvd (dvd_mul_of_dvd_right hdisc 2)
  have hd_not_mem : (d : R) ∉ IsLocalRing.maximalIdeal R := by
    intro hmem
    let e₁ : R ≃+* ℤ_[p] :=
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    let e : IsLocalRing.ResidueField R ≃+* ZMod p :=
      (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
    have hres0 : IsLocalRing.residue R (d : R) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (d : R)).mpr hmem
    have hzmod0 : (d : ZMod p) = 0 := by
      have h := congrArg e hres0
      rw [map_intCast, map_zero] at h
      simpa using h
    exact hp_ndvd_d ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hzmod0)
  have hval_d :
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R K (d : R)) = 1 := by
    have hle :
        IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (algebraMap R K (d : R)) ≤ 1 :=
      IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    have hnotlt :
        ¬ (IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
            (algebraMap R K (d : R)) < 1) := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact hd_not_mem
    exact le_antisymm hle (le_of_not_gt hnotlt)
  have hval_W :
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ =
        1 := by
    rw [hΔ_eq]
    exact hval_d
  have hval_aux_W : WeierstrassCurve.valuation_Δ_aux R W = ⟨1, le_rfl⟩ := by
    apply Subtype.ext
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W]
    exact hval_W
  let Cmin : VariableChange K := (W.exists_isMinimal R).choose
  have hmin : (W.minimal R).IsMinimal R := inferInstance
  have hmax := hmin.val_Δ_maximal
  have hinv_eq : Cmin⁻¹ • (W.minimal R) = W := by
    change Cmin⁻¹ • (Cmin • W) = W
    rw [inv_smul_smul]
  have hinv_int : (Cmin⁻¹ • (W.minimal R)).IsIntegral R := by
    rw [hinv_eq]
    exact hW_int
  have hle_aux : WeierstrassCurve.valuation_Δ_aux R (W.minimal R) ≤
      WeierstrassCurve.valuation_Δ_aux R (Cmin⁻¹ • (W.minimal R)) := by
    rw [hinv_eq, hval_aux_W]
    exact (WeierstrassCurve.valuation_Δ_aux R (W.minimal R)).2
  have hge_aux : WeierstrassCurve.valuation_Δ_aux R (Cmin⁻¹ • (W.minimal R)) ≤
      WeierstrassCurve.valuation_Δ_aux R (W.minimal R) := by
    simpa [one_smul] using hmax.2 hinv_int (by simpa [one_smul] using hle_aux)
  have heq_aux : WeierstrassCurve.valuation_Δ_aux R (W.minimal R) = ⟨1, le_rfl⟩ := by
    apply le_antisymm
    · exact (WeierstrassCurve.valuation_Δ_aux R (W.minimal R)).2
    · exact le_trans (le_of_eq (hval_aux_W.symm.trans (congrArg (WeierstrassCurve.valuation_Δ_aux R) hinv_eq.symm))) hge_aux
  refine (WeierstrassCurve.hasGoodReduction_iff R (W.minimal R)).mpr ⟨hmin, ?_⟩
  have hcoe := congrArg Subtype.val heq_aux
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (W.minimal R)] at hcoe
  exact hcoe

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H1

open IsDedekindDomain NumberField WeierstrassCurve in
open scoped Classical in
theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1.H1 := by
  intro A B hAB E N v
  let p_pr : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let p : ℕ := p_pr.1
  have hp : p.Prime := p_pr.2
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p :=
    OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H1.residueField_card_eq_prime v
  rw [hcard]
  let S : Finset ℕ :=
    (2 * (4 * A ^ 3 + 27 * B ^ 2).natAbs).primeFactors.filter fun q =>
      ∃ hq : q.Prime,
        let w : HeightOneSpectrum (RingOfIntegers ℚ) :=
          (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨q, hq⟩
        ¬ ((E.baseChange (w.adicCompletion ℚ)).minimal
          (w.adicCompletionIntegers ℚ)).HasGoodReduction (w.adicCompletionIntegers ℚ)
  have hN_eq : N = ∏ q ∈ S, q := rfl
  rw [hN_eq]
  have hv_symm : (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp⟩ = v :=
    (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm_apply_apply v
  constructor
  · intro hdvd
    obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q)).mp hdvd
    have hq_mem := Finset.mem_filter.mp hqS
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    subst hp_eq_q
    obtain ⟨hq', hbad⟩ := hq_mem.2
    dsimp only at hbad
    rw [hv_symm] at hbad
    exact hbad
  · intro hbad
    have hne0 : 2 * (4 * A ^ 3 + 27 * B ^ 2).natAbs ≠ 0 := by
      have h1 : (4 * A ^ 3 + 27 * B ^ 2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hAB
      omega
    have hpdvd : p ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2).natAbs := by
      by_contra hndvd
      exact hbad
        (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H1.hasGoodReduction_of_not_dvd_disc
          A B v hndvd)
    have hpS : p ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hne0⟩, hp, ?_⟩
      dsimp only
      rw [hv_symm]
      exact hbad
    exact Finset.dvd_prod_of_mem (fun q => q) hpS
