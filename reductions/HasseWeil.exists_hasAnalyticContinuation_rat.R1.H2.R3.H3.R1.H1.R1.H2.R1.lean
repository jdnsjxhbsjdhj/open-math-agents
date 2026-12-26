import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1

-- Credit: @bigdegenenergy

/-!
Reduces good-prime modularity for semistable integral short Weierstrass elliptic curves over `ℚ`
(`OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1.H2`) to the four
canonical pillars of Wiles (1995) and Taylor-Wiles (1995):

1. `H1`: Langlands-Tunnell mod-3 residual modularity: every semistable short Weierstrass curve
   without a rational 3-isogeny (i.e. 3-division polynomial `3 x^4 + 6 A x^2 + 12 B x - A^2`
   has no rational root) is residually modular mod 3 via a weight-2 cusp form on `Gamma0 M`.
2. `H2`: Wiles / Taylor-Wiles modularity lifting (`R = T`) at `ℓ = 3`: every semistable curve
   without a rational 3-isogeny that is residually modular mod 3 has a nonzero weight-2 cusp
   form at its exact squarefree conductor matching `T_p` eigenvalues `E.LFunction p` at all good
   primes.
3. `H3`: Wiles 3-5 switch: every semistable curve with a rational 3-isogeny has a semistable
   auxiliary curve without a rational 3-isogeny whose `LFunction p` values agree modulo 5 at all
   primes `p ≠ 5` of simultaneous good reduction.
4. `H4`: Wiles / Taylor-Wiles modularity lifting (`R = T`) at `ℓ = 5`: every semistable curve
   with a rational 3-isogeny (hence automatically irreducible mod 5, since `X_0(15)` has no
   semistable rational points) that is residually modular mod 5 has a nonzero weight-2 cusp
   form at its exact squarefree conductor matching `T_p` eigenvalues `E.LFunction p` at all good
   primes.

Unconditionally in `main`, we construct the exact squarefree conductor by filtering the prime
factors of `16 * (4 A^3 + 27 B^2)`, prove positivity and the exact bad-prime support equivalence
`p_v ∣ N ↔ ¬ HasGoodReduction` at every finite place `v`, prove the congruence transfer from a
mod-5 congruent modular curve to residual modularity mod 5 via the canonical ring homomorphism on
`Subring.closure`, and assemble the full 3-5 switch deduction from `H1`, `H2`, `H3`, and `H4`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1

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

private lemma residueField_card_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime := by
  rw [residueField_card_eq_prime]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2

private lemma residueField_card_injective :
    Function.Injective (fun v : HeightOneSpectrum (RingOfIntegers ℚ) =>
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  intro v₁ v₂ h
  dsimp only at h
  rw [residueField_card_eq_prime, residueField_card_eq_prime] at h
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)

private lemma shortCurve_baseChange_isIntegral (A B : ℤ)
    (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).baseChange
      (v.adicCompletion ℚ)).IsIntegral (v.adicCompletionIntegers ℚ) := by
  refine WeierstrassCurve.isIntegral_of_exists_lift (v.adicCompletionIntegers ℚ)
    ⟨0, ?_⟩ ⟨0, ?_⟩ ⟨0, ?_⟩ ⟨(A : v.adicCompletionIntegers ℚ), ?_⟩
    ⟨(B : v.adicCompletionIntegers ℚ), ?_⟩
  all_goals simp [WeierstrassCurve.baseChange]

private lemma shortCurve_baseChange_Δ (A B : ℤ)
    (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).baseChange (v.adicCompletion ℚ)).Δ =
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
        ((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : v.adicCompletionIntegers ℚ) := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hΔ : (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).Δ =
      -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  simp only [map_mul, map_add, map_neg, map_pow, map_intCast, map_ofNat]
  push_cast
  rfl

private lemma hasGoodReduction_of_not_dvd_disc (A B : ℤ)
    (v : HeightOneSpectrum (RingOfIntegers ℚ))
    (hnd : ¬ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣
      (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs) :
    (((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).baseChange
        (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W : WeierstrassCurve K :=
    (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).baseChange K
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let d : ℤ := -16 * (4 * A ^ 3 + 27 * B ^ 2)
  have hInt : W.IsIntegral R := shortCurve_baseChange_isIntegral A B v
  have hd_not_mem : (d : R) ∉ IsLocalRing.maximalIdeal R := by
    intro hmem
    have hres : IsLocalRing.residue R (d : R) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (d : R)).mpr hmem
    let e₁ : R ≃+* ℤ_[p] :=
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    let e : IsLocalRing.ResidueField R ≃+* ZMod p :=
      (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
    have hz : (d : ZMod p) = 0 := by
      have h0 : e (IsLocalRing.residue R (d : R)) = 0 := by rw [hres, map_zero]
      simpa using h0
    have hdvd_int : ((p : ℕ) : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz
    have hdvd_nat : (p : ℕ) ∣ d.natAbs := Int.ofNat_dvd_left.mp hdvd_int
    have habs : d.natAbs = (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs := by
      dsimp [d]
      rw [show (-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) = -(16 * (4 * A ^ 3 + 27 * B ^ 2)) by ring,
        Int.natAbs_neg]
    rw [habs] at hdvd_nat
    exact hnd (by simpa [residueField_card_eq_prime v, p] using hdvd_nat)
  have hval_W : valuation K (maximalIdeal R) W.Δ = 1 := by
    rw [show W.Δ = algebraMap R K (d : R) from shortCurve_baseChange_Δ A B v]
    have hnotlt : ¬ valuation K (maximalIdeal R) (algebraMap R K (d : R)) < 1 := by
      intro hlt
      exact hd_not_mem ((valuation_lt_one_iff_mem (maximalIdeal R) (d : R)).mp hlt)
    exact le_antisymm (valuation_le_one (maximalIdeal R) (d : R)) (le_of_not_gt hnotlt)
  let Wmin : WeierstrassCurve K := W.minimal R
  have hmin : Wmin.IsMinimal R := inferInstance
  let C : WeierstrassCurve.VariableChange K := (W.exists_isMinimal R).choose
  have hCW : C • W = Wmin := rfl
  have hCinv : C⁻¹ • Wmin = W := by
    rw [← hCW, inv_smul_smul]
  have hInt_inv : (C⁻¹ • Wmin).IsIntegral R := by
    rw [hCinv]
    exact hInt
  have hle_aux : valuation_Δ_aux R Wmin ≤ valuation_Δ_aux R (C⁻¹ • Wmin) := by
    change (valuation_Δ_aux R Wmin : WithZero (Multiplicative ℤ)) ≤
      (valuation_Δ_aux R (C⁻¹ • Wmin) : WithZero (Multiplicative ℤ))
    rw [hCinv, valuation_Δ_aux_eq_of_isIntegral R W, hval_W]
    exact (valuation_Δ_aux R Wmin).2
  have hge_aux : valuation_Δ_aux R (C⁻¹ • Wmin) ≤ valuation_Δ_aux R Wmin := by
    simpa only [one_smul] using
      hmin.val_Δ_maximal.2 hInt_inv (by simpa only [one_smul] using hle_aux)
  have hval_min : valuation K (maximalIdeal R) Wmin.Δ = 1 := by
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ valuation K (maximalIdeal R) Wmin.Δ := by
      have hge' : (valuation_Δ_aux R (C⁻¹ • Wmin) : WithZero (Multiplicative ℤ)) ≤
          (valuation_Δ_aux R Wmin : WithZero (Multiplicative ℤ)) :=
        hge_aux
      rw [hCinv, valuation_Δ_aux_eq_of_isIntegral R W, hval_W,
        valuation_Δ_aux_eq_of_isIntegral R Wmin] at hge'
      exact hge'
    have hle1 : valuation K (maximalIdeal R) Wmin.Δ ≤ 1 := by
      rw [← valuation_Δ_aux_eq_of_isIntegral R Wmin]
      exact (valuation_Δ_aux R Wmin).2
    exact le_antisymm hle1 h1
  exact { toIsMinimal := hmin, goodReduction := hval_min }

private lemma conductor_pos (A B : ℤ) :
    0 < ∏ p ∈ (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs.primeFactors.filter (fun p =>
      ∃ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
        ¬ (((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).baseChange
            (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
          (v.adicCompletionIntegers ℚ)), p := by
  refine Finset.prod_pos fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma prime_dvd_conductor_iff (A B : ℤ) (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣
      (∏ p ∈ (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs.primeFactors.filter (fun p =>
        ∃ v' : HeightOneSpectrum (RingOfIntegers ℚ),
          Nat.card (IsLocalRing.ResidueField (v'.adicCompletionIntegers ℚ)) = p ∧
          ¬ (((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).baseChange
              (v'.adicCompletion ℚ)).minimal (v'.adicCompletionIntegers ℚ)).HasGoodReduction
            (v'.adicCompletionIntegers ℚ)), p) ↔
      ¬ (((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).baseChange
          (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
        (v.adicCompletionIntegers ℚ) := by
  set p : ℕ := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  have hp : p.Prime := residueField_card_prime v
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have hq_mem := Finset.mem_filter.mp hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    obtain ⟨v', hv'_card, hv'_bad⟩ := hq_mem.2
    have hv_eq : v' = v := residueField_card_injective (hv'_card.trans heq.symm)
    subst hv_eq
    exact hv'_bad
  · intro hbad
    have hdvd_disc : p ∣ (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs := by
      by_contra hnd
      exact hbad (hasGoodReduction_of_not_dvd_disc A B v hnd)
    have hne : (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact mul_ne_zero (by norm_num) hAB
    refine ⟨p, Finset.mem_filter.mpr ?_, dvd_refl p⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd_disc, hne⟩, ⟨v, rfl, hbad⟩⟩

private lemma exists_zmod_hom_of_int_congruence (a b : ℕ → ℤ) (ℓ K : ℕ)
    (hcong : ∀ p : ℕ, p.Prime → ¬ p ∣ K → (a p : ZMod ℓ) = (b p : ZMod ℓ)) :
    ∃ φ : Subring.closure
        { z : ℂ | ∃ p : ℕ, p.Prime ∧ ¬ p ∣ K ∧ z = (a p : ℂ) } →+* ZMod ℓ,
      ∀ p : ℕ, (hp : p.Prime) → (hnd : ¬ p ∣ K) →
        φ ⟨(a p : ℂ), Subring.subset_closure ⟨p, hp, hnd, rfl⟩⟩ = (b p : ZMod ℓ) := by
  let S : Subring ℂ :=
    Subring.closure { z : ℂ | ∃ p : ℕ, p.Prime ∧ ¬ p ∣ K ∧ z = (a p : ℂ) }
  have hSle : S ≤ (Int.castRingHom ℂ).range := by
    refine Subring.closure_le.mpr ?_
    rintro z ⟨p, _hp, _hnd, rfl⟩
    exact ⟨a p, rfl⟩
  let g : ℤ →+* (Int.castRingHom ℂ).range := (Int.castRingHom ℂ).rangeRestrict
  have hg_bij : Function.Bijective g := by
    refine ⟨fun x y h => Int.cast_injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, n, rfl⟩
    exact ⟨n, rfl⟩
  let e : ℤ ≃+* (Int.castRingHom ℂ).range := RingEquiv.ofBijective g hg_bij
  let φ : S →+* ZMod ℓ :=
    (Int.castRingHom (ZMod ℓ)).comp (e.symm.toRingHom.comp (Subring.inclusion hSle))
  refine ⟨φ, fun p hp hnd => ?_⟩
  have he_val : e.symm (Subring.inclusion hSle
      ⟨(a p : ℂ), Subring.subset_closure ⟨p, hp, hnd, rfl⟩⟩) = a p := by
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  change ((e.symm (Subring.inclusion hSle
      ⟨(a p : ℂ), Subring.subset_closure ⟨p, hp, hnd, rfl⟩⟩) : ℤ) : ZMod ℓ) = (b p : ZMod ℓ)
  rw [he_val]
  exact hcong p hp hnd

/-- Langlands-Tunnell mod-3 residual modularity for semistable integral short Weierstrass curves
without a rational 3-isogeny. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0) →
    ∃ M : ℕ, 0 < M ∧
      ∃ (f : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (c : ℕ → ℂ),
        f ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ M →
          ∀ τ : ℍ,
            (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              c p * f τ) ∧
        let K : ℕ := 3 * M * (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs
        ∃ φ : Subring.closure
            { z : ℂ | ∃ p : ℕ, p.Prime ∧ ¬ p ∣ K ∧ z = c p } →+* ZMod 3,
          ∀ p : ℕ, (hp : p.Prime) → (hnd : ¬ p ∣ K) →
            φ ⟨c p, Subring.subset_closure ⟨p, hp, hnd, rfl⟩⟩ = (E.LFunction p : ZMod 3)

/-- Wiles / Taylor-Wiles modularity lifting (`R = T`) at `ℓ = 3` for semistable integral short
Weierstrass curves without a rational 3-isogeny. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0) →
    (∃ M : ℕ, 0 < M ∧
      ∃ (g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (c : ℕ → ℂ),
        g ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ M →
          ∀ τ : ℍ,
            (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              c p * g τ) ∧
        let K : ℕ := 3 * M * (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs
        ∃ φ : Subring.closure
            { z : ℂ | ∃ p : ℕ, p.Prime ∧ ¬ p ∣ K ∧ z = c p } →+* ZMod 3,
          ∀ p : ℕ, (hp : p.Prime) → (hnd : ¬ p ∣ K) →
            φ ⟨c p, Subring.subset_closure ⟨p, hp, hnd, rfl⟩⟩ = (E.LFunction p : ZMod 3)) →
    let N : ℕ := ∏ p ∈ (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs.primeFactors.filter (fun p =>
      ∃ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
        ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)), p
    ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
      f ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ

/-- Wiles 3-5 switch: every semistable integral short Weierstrass curve with a rational 3-isogeny
is congruent modulo 5 at all primes `p ≠ 5` of simultaneous good reduction to a semistable curve
without a rational 3-isogeny. -/
def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    (∃ x : ℚ, 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0) →
    ∃ (A' B' : ℤ), 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 ∧
      let E' : WeierstrassCurve ℚ := ⟨0, 0, 0, (A' : ℚ), (B' : ℚ)⟩
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        ¬ ((E'.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) ∧
      (¬ ∃ x : ℚ, 3 * x ^ 4 + 6 * (A' : ℚ) * x ^ 2 + 12 * (B' : ℚ) * x - (A' : ℚ) ^ 2 = 0) ∧
      ∀ p : ℕ, p.Prime → p ≠ 5 →
        (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p →
            ((E.baseChange (v.adicCompletion ℚ)).minimal
                (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) ∧
            ((E'.baseChange (v.adicCompletion ℚ)).minimal
                (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) →
        (E'.LFunction p : ZMod 5) = (E.LFunction p : ZMod 5)

/-- Wiles / Taylor-Wiles modularity lifting (`R = T`) at `ℓ = 5` for semistable integral short
Weierstrass curves with a rational 3-isogeny. -/
def H4 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    (∃ x : ℚ, 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0) →
    (∃ M : ℕ, 0 < M ∧
      ∃ (g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (c : ℕ → ℂ),
        g ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ M →
          ∀ τ : ℍ,
            (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              c p * g τ) ∧
        let K : ℕ := 5 * M * (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs
        ∃ φ : Subring.closure
            { z : ℂ | ∃ p : ℕ, p.Prime ∧ ¬ p ∣ K ∧ z = c p } →+* ZMod 5,
          ∀ p : ℕ, (hp : p.Prime) → (hnd : ¬ p ∣ K) →
            φ ⟨c p, Subring.subset_closure ⟨p, hp, hnd, rfl⟩⟩ = (E.LFunction p : ZMod 5)) →
    let N : ℕ := ∏ p ∈ (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs.primeFactors.filter (fun p =>
      ∃ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
        ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)), p
    ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
      f ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1.H2 := by
  intro hlt hlift3 hswitch hlift5 A B hAB E hno_add
  let N : ℕ := ∏ p ∈ (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs.primeFactors.filter (fun p =>
    ∃ v : HeightOneSpectrum (RingOfIntegers ℚ),
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)), p
  have hmod : ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
      f ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ := by
    by_cases hred : ∃ x : ℚ, 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0
    · obtain ⟨A', B', hAB', hno_add', hirred', hcong⟩ := hswitch A B hAB hno_add hred
      let E' : WeierstrassCurve ℚ := ⟨0, 0, 0, (A' : ℚ), (B' : ℚ)⟩
      let N' : ℕ := ∏ p ∈ (16 * (4 * A' ^ 3 + 27 * B' ^ 2)).natAbs.primeFactors.filter (fun p =>
        ∃ v : HeightOneSpectrum (RingOfIntegers ℚ),
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
          ¬ ((E'.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)), p
      obtain ⟨f', hf'_ne, hf'_hecke⟩ := hlift3 A' B' hAB' hno_add' hirred'
        (hlt A' B' hAB' hno_add' hirred')
      have hcong' : ∀ p : ℕ, p.Prime →
          ¬ p ∣ 5 * N' * (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs →
          (E'.LFunction p : ZMod 5) = (E.LFunction p : ZMod 5) := by
        intro p hp hnd
        have hp5 : p ≠ 5 := by
          intro hEq
          apply hnd
          subst hEq
          exact dvd_mul_of_dvd_left (dvd_mul_right 5 N') _
        have hndN' : ¬ p ∣ N' := fun hd => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 5) _)
        have hndD : ¬ p ∣ (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs :=
          fun hd => hnd (dvd_mul_of_dvd_right hd _)
        refine hcong p hp hp5 fun v hv => ⟨?_, ?_⟩
        · exact hasGoodReduction_of_not_dvd_disc A B v (by rwa [hv])
        · by_contra hbad'
          have hdvdN' : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N' :=
            (prime_dvd_conductor_iff A' B' hAB' v).mpr hbad'
          rw [hv] at hdvdN'
          exact hndN' hdvdN'
      obtain ⟨φ, hφ⟩ := exists_zmod_hom_of_int_congruence
        (fun p => E'.LFunction p) (fun p => E.LFunction p)
        5 (5 * N' * (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs) hcong'
      exact hlift5 A B hAB hno_add hred
        ⟨N', conductor_pos A' B', f', fun p => (E'.LFunction p : ℂ), hf'_ne, hf'_hecke, φ, hφ⟩
    · exact hlift3 A B hAB hno_add hred (hlt A B hAB hno_add hred)
  obtain ⟨f, hf_ne, hf_hecke⟩ := hmod
  exact ⟨N, conductor_pos A B, prime_dvd_conductor_iff A B hAB, f, hf_ne, hf_hecke⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1
