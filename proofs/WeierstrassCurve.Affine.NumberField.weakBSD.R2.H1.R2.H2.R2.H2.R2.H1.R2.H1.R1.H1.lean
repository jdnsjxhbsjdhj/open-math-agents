import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.WeakBSDLFunctionSummable

open ArithmeticFunction IsDedekindDomain NumberField Filter
open scoped Topology

private lemma card_affine_point_bounds {κ : Type*} [Field κ] [Finite κ] (W : WeierstrassCurve κ) :
    1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 2 * Nat.card κ + 1 := by
  classical
  obtain ⟨_⟩ := nonempty_fintype κ
  let eqSet : Type _ := {p : κ × κ // W.toAffine.Equation p.1 p.2}
  let f : W.toAffine.Point → Option eqSet
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hf : Function.Injective f := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Option.some.injEq] at h
      have h' : (x₁, y₁) = (x₂, y₂) := congrArg Subtype.val h
      rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rfl
  have hfin_pt : Finite W.toAffine.Point := Finite.of_injective f hf
  have hpos : 1 ≤ Nat.card W.toAffine.Point := by
    have hne : Nonempty W.toAffine.Point := ⟨.zero⟩
    exact Nat.succ_le_of_lt (@Nat.card_pos _ hne hfin_pt)
  have hle_opt : Nat.card W.toAffine.Point ≤ Nat.card eqSet + 1 := by
    have h1 := Nat.card_le_card_of_injective f hf
    simpa [Nat.card_eq_fintype_card] using h1
  have hcard_eq : Nat.card eqSet ≤ 2 * Nat.card κ := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hset : Fintype.card eqSet =
        (Finset.univ.filter fun p : κ × κ => W.toAffine.Equation p.1 p.2).card := by
      simp [eqSet, Fintype.card_subtype]
    rw [hset]
    have hsum : (Finset.univ.filter fun p : κ × κ => W.toAffine.Equation p.1 p.2).card =
        ∑ x : κ, (Finset.univ.filter fun y : κ => W.toAffine.Equation x y).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
        exact ⟨(q.1, q.2), by simp [hq], rfl⟩
    rw [hsum]
    calc
      ∑ x : κ, (Finset.univ.filter fun y : κ => W.toAffine.Equation x y).card
          ≤ ∑ _x : κ, 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            let P : Polynomial κ :=
              Polynomial.X ^ 2 + Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
                Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
            have hP_coeff2 : P.coeff 2 = 1 := by
              dsimp only [P]
              rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
                Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
              simp
            have hP_ne : P ≠ 0 := by
              intro h0
              have := congrArg (fun p : Polynomial κ => p.coeff 2) h0
              simp [hP_coeff2] at this
            have hP_deg : P.natDegree ≤ 2 := by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
              · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                · simp
                · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
              · rw [Polynomial.natDegree_C]
                exact Nat.zero_le 2
            have hsub : (Finset.univ.filter fun y : κ => W.toAffine.Equation x y) ⊆
                P.roots.toFinset := by
              intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
              have heq := (W.toAffine.equation_iff' x y).mp hy
              simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
                Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
              calc
                y ^ 2 + (W.a₁ * x + W.a₃) * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
                    = y ^ 2 + W.a₁ * x * y + W.a₃ * y -
                        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by ring
                _ = 0 := heq
            exact (Finset.card_le_card hsub).trans
              ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg))
      _ = 2 * Fintype.card κ := by simp [mul_comm]
  exact ⟨hpos, hle_opt.trans (Nat.add_le_add_right hcard_eq 1)⟩

private lemma constantCoeff_localPowerSeries
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  simp [WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]

private lemma abs_coeff_localPowerSeries_le
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) (k : ℕ) :
    |(W.localPowerSeries R).coeff k| ≤ ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1) ^ k := by
  classical
  let q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  let W' := W.minimal R
  let g : PowerSeries ℤ := W.localPowerSeries R
  have hg0 : g.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact constantCoeff_localPowerSeries R W
  have hP0 : PowerSeries.constantCoeff ((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) = 1 := by
    rw [Polynomial.constantCoeff_coe, WeierstrassCurve.localPolynomial]
    split_ifs <;> simp
  have hmul : ((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simpa using hP0)
  have hq1_nonneg : (0 : ℤ) ≤ (q : ℤ) + 1 := by positivity
  have h1_le_pow : ∀ m : ℕ, (1 : ℤ) ≤ ((q : ℤ) + 1) ^ m := fun m =>
    one_le_pow₀ (by omega)
  by_cases hgood : W'.HasGoodReduction R
  · let a : ℤ := (q : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have hPeq : W.localPolynomial R =
        1 - Polynomial.C a * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2 := by
      simp [WeierstrassCurve.localPolynomial, W', q, a, hgood]
    have hbounds := card_affine_point_bounds (W'.reduction R)
    have ha : |a| ≤ (q : ℤ) := by
      rw [abs_le]
      have h1 : (1 : ℤ) ≤ (Nat.card (W'.reduction R).toAffine.Point : ℤ) := by
        exact_mod_cast hbounds.1
      have h2 : (Nat.card (W'.reduction R).toAffine.Point : ℤ) ≤ 2 * (q : ℤ) + 1 := by
        exact_mod_cast hbounds.2
      constructor <;> linarith
    have hmul' :
        (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C (q : ℤ) * PowerSeries.X ^ 2) * g = 1 := by
      rw [hPeq, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C,
        Polynomial.coe_C] at hmul
      exact hmul
    have hcoeff_eq : ∀ n : ℕ, PowerSeries.coeff n
        ((1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C (q : ℤ) * PowerSeries.X ^ 2) * g) =
        PowerSeries.coeff n (1 : PowerSeries ℤ) := fun n => congrArg (PowerSeries.coeff n) hmul'
    induction k using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | m
      · rw [hg0]; simp
      · have h1 := hcoeff_eq 1
        rw [add_mul, sub_mul, one_mul, map_add, map_sub,
          mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          mul_assoc, PowerSeries.coeff_C_mul, show (PowerSeries.X : PowerSeries ℤ) ^ 2 * g =
            PowerSeries.X * (PowerSeries.X * g) by ring,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero,
          PowerSeries.coeff_one] at h1
        simp only [Nat.one_ne_zero, ↓reduceIte, hg0, mul_one, sub_eq_zero] at h1
        change |g.coeff 1| ≤ ((q : ℤ) + 1) ^ 1
        rw [h1, pow_one]
        exact ha.trans (by omega)
      · have h2 := hcoeff_eq (m + 2)
        rw [add_mul, sub_mul, one_mul, map_add, map_sub,
          mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          mul_assoc, PowerSeries.coeff_C_mul, show (PowerSeries.X : PowerSeries ℤ) ^ 2 * g =
            PowerSeries.X * (PowerSeries.X * g) by ring,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_one] at h2
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte] at h2
        have hrec : g.coeff (m + 2) = a * g.coeff (m + 1) - (q : ℤ) * g.coeff m := by linarith
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        change |g.coeff (m + 2)| ≤ ((q : ℤ) + 1) ^ (m + 2)
        rw [hrec]
        calc
          |a * g.coeff (m + 1) - (q : ℤ) * g.coeff m|
              ≤ |a * g.coeff (m + 1)| + |(q : ℤ) * g.coeff m| := abs_sub _ _
          _ = |a| * |g.coeff (m + 1)| + (q : ℤ) * |g.coeff m| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
          _ ≤ (q : ℤ) * ((q : ℤ) + 1) ^ (m + 1) + (q : ℤ) * ((q : ℤ) + 1) ^ m := by
                gcongr
          _ = ((q : ℤ) * ((q : ℤ) + 2)) * ((q : ℤ) + 1) ^ m := by
                rw [pow_succ]; ring
          _ ≤ ((q : ℤ) + 1) ^ 2 * ((q : ℤ) + 1) ^ m := by
                have hsq : (q : ℤ) * ((q : ℤ) + 2) ≤ ((q : ℤ) + 1) ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hq1_nonneg m)
          _ = ((q : ℤ) + 1) ^ (m + 2) := by
                rw [← pow_add, Nat.add_comm 2 m]
  · by_cases hsplit : W'.HasSplitMultiplicativeReduction R
    · have hPeq : W.localPolynomial R = 1 - Polynomial.X := by
        simp [WeierstrassCurve.localPolynomial, W', hgood, hsplit]
      have hmul' : (1 - PowerSeries.X) * g = 1 := by
        rw [hPeq] at hmul
        simpa [Polynomial.coe_sub, Polynomial.coe_X] using hmul
      have hgk : ∀ n : ℕ, g.coeff n = 1 := by
        intro n
        induction n with
        | zero => exact hg0
        | succ m ihm =>
          have hm := congrArg (PowerSeries.coeff (m + 1)) hmul'
          rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hm
          simp only [Nat.succ_ne_zero, ↓reduceIte, sub_eq_zero] at hm
          rw [hm, ihm]
      change |g.coeff k| ≤ ((q : ℤ) + 1) ^ k
      rw [hgk k, abs_one]
      exact h1_le_pow k
    · by_cases hmult : W'.HasMultiplicativeReduction R
      · have hPeq : W.localPolynomial R = 1 + Polynomial.X := by
          simp [WeierstrassCurve.localPolynomial, W', hgood, hsplit, hmult]
        have hmul' : (1 + PowerSeries.X) * g = 1 := by
          rw [hPeq] at hmul
          simpa [Polynomial.coe_add, Polynomial.coe_X] using hmul
        have hgk : ∀ n : ℕ, |g.coeff n| = 1 := by
          intro n
          induction n with
          | zero => rw [hg0, abs_one]
          | succ m ihm =>
            have hm := congrArg (PowerSeries.coeff (m + 1)) hmul'
            rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hm
            simp only [Nat.succ_ne_zero, ↓reduceIte] at hm
            have heq : g.coeff (m + 1) = -g.coeff m := eq_neg_of_add_eq_zero_left hm
            rw [heq, abs_neg, ihm]
        change |g.coeff k| ≤ ((q : ℤ) + 1) ^ k
        rw [hgk k]
        exact h1_le_pow k
      · have hPeq : W.localPolynomial R = 1 := by
          simp [WeierstrassCurve.localPolynomial, W', hgood, hsplit, hmult]
        have hmul' : g = 1 := by
          rw [hPeq] at hmul
          simpa using hmul
        change |g.coeff k| ≤ ((q : ℤ) + 1) ^ k
        rw [hmul', PowerSeries.coeff_one]
        split_ifs
        · simpa using h1_le_pow k
        · simp [pow_nonneg hq1_nonneg]

private lemma residueField_adicCompletionIntegers_equiv
    {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    Nonempty ((𝓞 K ⧸ p.asIdeal) ≃+* IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (p.adicCompletionIntegers K) :=
    (IsLocalRing.residue (p.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (p.adicCompletionIntegers K))
  have hker : RingHom.ker φ = p.asIdeal := by
    ext r
    simp only [RingHom.mem_ker, φ, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
      HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
      HeightOneSpectrum.adicCompletion.valued_coe, HeightOneSpectrum.valuation_of_algebraMap]
    constructor
    · intro hne
      rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one p r) hne
    · intro hr
      exact ne_of_lt ((HeightOneSpectrum.intValuation_lt_one_iff_mem p r).mpr hr)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hdense : DenseRange (fun k : K => (k : p.adicCompletion K)) := by
      intro z
      have hz : z.toCompletion ∈ closure (Set.range (fun k : WithVal (p.valuation K) =>
          (k : (p.valuation K).Completion))) :=
        UniformSpace.Completion.denseRange_coe z.toCompletion
      have hrange : Set.range (fun k : K => (k : p.adicCompletion K)) =
          HeightOneSpectrum.adicCompletion.ofCompletion (K := K) (v := p) ''
            Set.range (fun k : WithVal (p.valuation K) => (k : (p.valuation K).Completion)) := by
        ext w
        simp only [Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨_, ⟨(WithVal.equiv (p.valuation K)).symm k, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          exact ⟨WithVal.equiv (p.valuation K) k, by simp⟩
      rw [hrange]
      exact image_closure_subset_closure_image
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K p) ⟨z.toCompletion, hz, rfl⟩
    let U : Set (p.adicCompletion K) := {z | Valued.v (z - x.1) < 1}
    have hU_open : IsOpen U := by
      have hball : IsOpen {z : p.adicCompletion K | Valued.v.restrict z < 1} :=
        Valued.isOpen_ball (R := p.adicCompletion K) 1
      have hpre : U = (fun z : p.adicCompletion K => z - x.1) ⁻¹'
          {z : p.adicCompletion K | Valued.v.restrict z < 1} := by
        ext z
        simp only [U, Set.mem_preimage, Set.mem_ofPred_eq, Valuation.restrict_lt_one_iff]
      rw [hpre]
      exact hball.preimage (continuous_sub_right x.1)
    obtain ⟨k, hk⟩ := hdense.exists_mem_open hU_open ⟨x.1, by simp [U]⟩
    have hkx : Valued.v ((k : p.adicCompletion K) - x.1) < 1 := hk
    have hkv : p.valuation K k ≤ 1 := by
      rw [← HeightOneSpectrum.adicCompletion.valued_coe (K := K) (v := p)]
      have hadd : (k : p.adicCompletion K) = ((k : p.adicCompletion K) - x.1) + x.1 := by ring
      rw [hadd]
      exact (Valuation.map_add_le_max' _ _ _).trans
        (max_le hkx.le ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K p).mp x.2))
    have hk_mem : k ∈ HeightOneSpectrum.valuationSubringAtPrime K p := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hkv
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj p.asIdeal.primeCompl
      (⟨k, hk_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime K p)
    have habK : k * algebraMap (𝓞 K) K b.1 = algebraMap (𝓞 K) K a := by
      have h := congrArg (algebraMap (HeightOneSpectrum.valuationSubringAtPrime K p) K) hab
      simpa [IsScalarTower.algebraMap_apply (𝓞 K)
        (HeightOneSpectrum.valuationSubringAtPrime K p) K] using h
    have hb_not_mem : b.1 ∉ p.asIdeal := b.2
    have hsup : p.asIdeal ⊔ Ideal.span {b.1} = ⊤ := by
      by_contra hne
      have heq : p.asIdeal = p.asIdeal ⊔ Ideal.span {b.1} :=
        p.isMaximal.eq_of_le hne le_sup_left
      have hmem : b.1 ∈ p.asIdeal ⊔ Ideal.span {b.1} :=
        Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton b.1))
      rw [← heq] at hmem
      exact hb_not_mem hmem
    have h1_mem : (1 : 𝓞 K) ∈ p.asIdeal ⊔ Ideal.span {b.1} := by
      rw [hsup]; trivial
    rw [Submodule.mem_sup] at h1_mem
    obtain ⟨m, hm, s, hs, hms⟩ := h1_mem
    rw [Ideal.mem_span_singleton] at hs
    obtain ⟨c, rfl⟩ := hs
    refine ⟨a * c, ?_⟩
    have hsub_val : Valued.v (x.1 - (algebraMap (𝓞 K) K (a * c) : p.adicCompletion K)) < 1 := by
      have hdiff_k : p.valuation K (k - algebraMap (𝓞 K) K (a * c)) < 1 := by
        have hmul_b : (k - algebraMap (𝓞 K) K (a * c)) * algebraMap (𝓞 K) K b.1 =
            algebraMap (𝓞 K) K (a * m) := by
          rw [sub_mul, habK, ← map_mul, ← map_sub]
          congr 1
          have : m = 1 - b.1 * c := eq_sub_of_add_eq hms
          rw [this]
          ring
        have hvb : p.valuation K (algebraMap (𝓞 K) K b.1) = 1 := by
          rw [HeightOneSpectrum.valuation_of_algebraMap]
          by_contra hne
          exact hb_not_mem ((HeightOneSpectrum.intValuation_lt_one_iff_mem p b.1).mp
            (lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one p b.1) hne))
        have hvm : p.valuation K (algebraMap (𝓞 K) K (a * m)) < 1 := by
          rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
          exact p.asIdeal.mul_mem_left a hm
        have hval_eq := congrArg (p.valuation K) hmul_b
        rw [map_mul, hvb, mul_one] at hval_eq
        rwa [hval_eq]
      have hsplit : x.1 - (algebraMap (𝓞 K) K (a * c) : p.adicCompletion K) =
          (x.1 - (k : p.adicCompletion K)) +
            ((k - algebraMap (𝓞 K) K (a * c) : K) : p.adicCompletion K) := by
        have hcoe_sub : ((k - algebraMap (𝓞 K) K (a * c) : K) : p.adicCompletion K) =
            (k : p.adicCompletion K) - (algebraMap (𝓞 K) K (a * c) : p.adicCompletion K) := by
          apply eq_sub_of_add_eq
          rw [← HeightOneSpectrum.adicCompletion.coe_add, sub_add_cancel]
        rw [hcoe_sub]
        ring
      rw [hsplit]
      refine (Valued.v.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [show x.1 - (k : p.adicCompletion K) = -((k : p.adicCompletion K) - x.1) by ring,
          Valuation.map_neg]
        exact hkx
      · rw [HeightOneSpectrum.adicCompletion.valued_coe]
        exact hdiff_k
    have hres0 : IsLocalRing.residue (p.adicCompletionIntegers K)
        (algebraMap (𝓞 K) (p.adicCompletionIntegers K) (a * c) - x) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      have hval : Valued.v ((algebraMap (𝓞 K) (p.adicCompletionIntegers K) (a * c) - x).1) < 1 := by
        change Valued.v ((algebraMap (𝓞 K) (p.adicCompletionIntegers K) (a * c)).1 - x.1) < 1
        rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
          show (algebraMap (𝓞 K) K (a * c) : p.adicCompletion K) - x.1 =
            -(x.1 - (algebraMap (𝓞 K) K (a * c) : p.adicCompletion K)) by ring,
          Valuation.map_neg]
        exact hsub_val
      exact ne_of_lt hval
    have hsub0 : φ (a * c) - IsLocalRing.residue (p.adicCompletionIntegers K) x = 0 := by
      simpa [φ, map_sub] using hres0
    exact sub_eq_zero.mp hsub0
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

private lemma card_residueField_eq_absNorm
    {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) ∧
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = Ideal.absNorm p.asIdeal := by
  obtain ⟨e⟩ := residueField_adicCompletionIntegers_equiv p
  have hfin_quot : Finite (𝓞 K ⧸ p.asIdeal) :=
    p.asIdeal.finiteQuotientOfFreeOfNeBot p.ne_bot
  have hfin : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) :=
    Finite.of_equiv _ e.toEquiv
  have hcard : Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) =
      Ideal.absNorm p.asIdeal := by
    rw [← Nat.card_congr e.toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact ⟨hfin, hcard⟩

private lemma finite_absNorm_le {K : Type*} [Field K] [NumberField K] (B : ℕ) :
    {p : HeightOneSpectrum (𝓞 K) | Ideal.absNorm p.asIdeal ≤ B}.Finite := by
  have hunion : {p : HeightOneSpectrum (𝓞 K) | Ideal.absNorm p.asIdeal ≤ B} ⊆
      ⋃ n ∈ Finset.range (B + 1), {p : HeightOneSpectrum (𝓞 K) | Ideal.absNorm p.asIdeal = n} := by
    intro p hp
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨Ideal.absNorm p.asIdeal, Nat.lt_succ_of_le hp, rfl⟩
  refine ((Finset.range (B + 1)).finite_toSet.biUnion fun n _ => ?_).subset hunion
  have hI : {I : Ideal (𝓞 K) | Ideal.absNorm I = n}.Finite :=
    Ideal.finite_setOfPred_absNorm_eq n
  exact hI.preimage (HeightOneSpectrum.asIdeal_injective.injOn)

private lemma sum_inv_absNorm_sq_le
    {K : Type*} [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ p ∈ S, (1 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ^ 2 ≤
      2 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
  classical
  let charOf : HeightOneSpectrum (𝓞 K) → ℕ := fun p => ringChar (𝓞 K ⧸ p.asIdeal)
  have hchar_prime : ∀ p : HeightOneSpectrum (𝓞 K), Nat.Prime (charOf p) := by
    intro p
    have : p.asIdeal.IsMaximal := p.isMaximal
    have : Finite (𝓞 K ⧸ p.asIdeal) := p.asIdeal.finiteQuotientOfFreeOfNeBot p.ne_bot
    have : NeZero (charOf p) := ⟨CharP.ringChar_ne_zero_of_finite (𝓞 K ⧸ p.asIdeal)⟩
    have : CharP (𝓞 K ⧸ p.asIdeal) (charOf p) := ringChar.charP _
    exact (CharP.char_is_prime_of_pos (𝓞 K ⧸ p.asIdeal) (charOf p)).out
  have hchar_dvd : ∀ p : HeightOneSpectrum (𝓞 K), charOf p ∣ Ideal.absNorm p.asIdeal := by
    intro p
    have hfin : Finite (𝓞 K ⧸ p.asIdeal) := p.asIdeal.finiteQuotientOfFreeOfNeBot p.ne_bot
    obtain ⟨_⟩ := nonempty_fintype (𝓞 K ⧸ p.asIdeal)
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    have hzero : ((Fintype.card (𝓞 K ⧸ p.asIdeal) : ℕ) : 𝓞 K ⧸ p.asIdeal) = 0 := by
      rw [← nsmul_one, card_nsmul_eq_zero]
    exact ringChar.dvd hzero
  have hchar_le : ∀ p : HeightOneSpectrum (𝓞 K), charOf p ≤ Ideal.absNorm p.asIdeal := by
    intro p
    have hpos : 0 < Ideal.absNorm p.asIdeal := by
      have := HeightOneSpectrum.one_lt_absNorm p
      omega
    exact Nat.le_of_dvd hpos (hchar_dvd p)
  have hcard_fiber : ∀ q : ℕ, (S.filter fun p => charOf p = q).card ≤ 2 := by
    intro q
    let T := S.filter fun p => charOf p = q
    by_cases hT : T.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hT
      have hq_prime : Nat.Prime q := by
        have hqeq : charOf p₀ = q := (Finset.mem_filter.mp hp₀).2
        rw [← hqeq]
        exact hchar_prime p₀
      have hmem_span : ∀ p ∈ T, p.asIdeal ∣ Ideal.span {(q : 𝓞 K)} := by
        intro p hp
        have hqeq : charOf p = q := (Finset.mem_filter.mp hp).2
        rw [Ideal.dvd_span_singleton]
        have hmk : Ideal.Quotient.mk p.asIdeal (q : 𝓞 K) = 0 := by
          rw [map_natCast, ← hqeq]
          exact ringChar.Nat.cast_ringChar
        exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk
      have hprod_dvd : (∏ p ∈ T, p.asIdeal) ∣ Ideal.span {(q : 𝓞 K)} := by
        refine Finset.prod_dvd_of_coprime ?_ hmem_span
        intro p₁ _ p₂ _ hne
        exact Ideal.isCoprime_iff_sup_eq.mpr
          (Ideal.IsMaximal.coprime_of_ne p₁.isMaximal p₂.isMaximal
            (fun h => hne (HeightOneSpectrum.asIdeal_injective h)))
      have habs_dvd : Ideal.absNorm (∏ p ∈ T, p.asIdeal) ∣
          Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) :=
        map_dvd Ideal.absNorm hprod_dvd
      have hspan_norm : Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ 2 := by
        rw [Ideal.absNorm_span_natCast]
        have hrank : Module.finrank ℤ (𝓞 K) = 2 := by
          rw [NumberField.RingOfIntegers.rank, hdeg]
        rw [hrank]
      rw [map_prod, hspan_norm] at habs_dvd
      have hle_prod : q ^ T.card ≤ ∏ p ∈ T, Ideal.absNorm p.asIdeal := by
        calc
          q ^ T.card = ∏ _p ∈ T, q := by simp
          _ ≤ ∏ p ∈ T, Ideal.absNorm p.asIdeal := by
                refine Finset.prod_le_prod' fun p hp => ?_
                have hqeq : charOf p = q := (Finset.mem_filter.mp hp).2
                rw [← hqeq]
                exact hchar_le p
      have hprod_le : ∏ p ∈ T, Ideal.absNorm p.asIdeal ≤ q ^ 2 :=
        Nat.le_of_dvd (pow_pos hq_prime.pos 2) habs_dvd
      have hpow_le : q ^ T.card ≤ q ^ 2 := hle_prod.trans hprod_le
      exact (Nat.pow_le_pow_iff_right hq_prime.one_lt).mp hpow_le
    · change T.card ≤ 2
      rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simp
  have hgroup : ∑ p ∈ S, (1 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ^ 2 =
      ∑ q ∈ S.image charOf,
        ∑ p ∈ S.filter (fun p => charOf p = q), (1 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ^ 2 := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro p hp
    exact Finset.mem_image_of_mem charOf hp
  rw [hgroup]
  calc
    ∑ q ∈ S.image charOf,
        ∑ p ∈ S.filter (fun p => charOf p = q), (1 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ^ 2
        ≤ ∑ q ∈ S.image charOf, (2 : ℝ) * ((1 : ℝ) / (q : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨p₀, _, rfl⟩ := Finset.mem_image.mp hq
          have hq_pos : (0 : ℝ) < (charOf p₀ : ℝ) :=
            Nat.cast_pos.mpr (hchar_prime p₀).pos
          calc
            ∑ p ∈ S.filter (fun p => charOf p = charOf p₀),
                (1 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ^ 2
                ≤ ∑ _p ∈ S.filter (fun p => charOf p = charOf p₀),
                    (1 : ℝ) / (charOf p₀ : ℝ) ^ 2 := by
                      refine Finset.sum_le_sum fun p hp => ?_
                      have hqeq : charOf p = charOf p₀ := (Finset.mem_filter.mp hp).2
                      have hle : (charOf p₀ : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
                        exact_mod_cast (hqeq ▸ hchar_le p)
                      exact one_div_le_one_div_of_le (sq_pos_of_pos hq_pos)
                        (sq_le_sq' (by linarith) hle)
            _ = ((S.filter (fun p => charOf p = charOf p₀)).card : ℝ) *
                  ((1 : ℝ) / (charOf p₀ : ℝ) ^ 2) := by simp
            _ ≤ (2 : ℝ) * ((1 : ℝ) / (charOf p₀ : ℝ) ^ 2) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast hcard_fiber (charOf p₀)
    _ = 2 * ∑ q ∈ S.image charOf, (1 : ℝ) / (q : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
    _ ≤ 2 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
            simp [one_div, Real.summable_nat_pow_inv]
          exact hsum.sum_le_tsum (S.image charOf) (fun n _ => by positivity)

private lemma abs_finset_prod_le_majorant
    {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℤ) (M : ι → ArithmeticFunction ℝ)
    (hM_nonneg : ∀ i ∈ S, ∀ n, 0 ≤ M i n)
    (hbound : ∀ i ∈ S, ∀ n, |(f i n : ℝ)| ≤ M i n) :
    ∀ n, 0 ≤ (∏ i ∈ S, M i) n ∧ |(((∏ i ∈ S, f i) n : ℤ) : ℝ)| ≤ (∏ i ∈ S, M i) n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro n
    simp only [Finset.prod_empty]
    rcases eq_or_ne n 1 with rfl | hn
    · simp
    · simp [ArithmeticFunction.one_apply_ne hn]
  | insert a s ha ih =>
    have hs_nonneg : ∀ i ∈ s, ∀ n, 0 ≤ M i n :=
      fun i hi => hM_nonneg i (Finset.mem_insert_of_mem hi)
    have hs_bound : ∀ i ∈ s, ∀ n, |(f i n : ℝ)| ≤ M i n :=
      fun i hi => hbound i (Finset.mem_insert_of_mem hi)
    have ihs := ih hs_nonneg hs_bound
    intro n
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    constructor
    · refine Finset.sum_nonneg fun d _ => ?_
      exact mul_nonneg (hM_nonneg a (Finset.mem_insert_self a s) d.1) (ihs d.2).1
    · push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun d _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hbound a (Finset.mem_insert_self a s) d.1) (ihs d.2).2
        (abs_nonneg _) (hM_nonneg a (Finset.mem_insert_self a s) d.1)

private lemma sum_range_majorant_le
    {ι : Type*} (S : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ S, 2 ≤ q i) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        ((∏ i ∈ S, ArithmeticFunction.ofPowerSeries (q i)
          (PowerSeries.mk fun k => ((q i : ℝ) + 1) ^ k)) n) / (n : ℝ) ^ 3 ≤
      ∏ i ∈ S, (1 - ((q i : ℝ) + 1) / (q i : ℝ) ^ 3)⁻¹ := by
  classical
  let M : ι → ArithmeticFunction ℝ := fun i =>
    ArithmeticFunction.ofPowerSeries (q i) (PowerSeries.mk fun k => ((q i : ℝ) + 1) ^ k)
  have hM_nonneg : ∀ i, 2 ≤ q i → ∀ n, 0 ≤ M i n := by
    intro i hi n
    have h1lt : 1 < q i := by omega
    dsimp only [M]
    rw [ArithmeticFunction.ofPowerSeries_apply h1lt]
    by_cases h : ∃ k : ℕ, (q i) ^ k = n
    · obtain ⟨k, rfl⟩ := h
      rw [(Nat.pow_right_injective h1lt).extend_apply]
      simp only [PowerSeries.coeff_mk]
      positivity
    · rw [Function.extend_apply' _ _ _ h]
      simp
  have hprod_nonneg : ∀ (T : Finset ι), (∀ i ∈ T, 2 ≤ q i) → ∀ n, 0 ≤ (∏ i ∈ T, M i) n := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      intro n
      simp only [Finset.prod_empty]
      rcases eq_or_ne n 1 with rfl | hn
      · simp
      · simp [ArithmeticFunction.one_apply_ne hn]
    | insert a s ha ih =>
      intro n
      rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply]
      refine Finset.sum_nonneg fun d _ => mul_nonneg ?_ ?_
      · exact hM_nonneg a (hT a (Finset.mem_insert_self a s)) d.1
      · exact ih (fun i hi => hT i (Finset.mem_insert_of_mem hi)) d.2
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rcases le_or_gt N 1 with hN | hN
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with rfl | rfl <;> simp
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb
        simp [ArithmeticFunction.one_apply_ne hb]
      · intro h1
        exact absurd (Finset.mem_range.mpr hN) h1
  | insert a s ha ih =>
    have hqa : 2 ≤ q a := hq a (Finset.mem_insert_self a s)
    have h1lt : 1 < q a := by omega
    have hs_q : ∀ i ∈ s, 2 ≤ q i := fun i hi => hq i (Finset.mem_insert_of_mem hi)
    have ihs := ih hs_q
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    let r : ℝ := ((q a : ℝ) + 1) / (q a : ℝ) ^ 3
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_lt_one : r < 1 := by
      dsimp only [r]
      rw [div_lt_one (by positivity)]
      have hq2 : (2 : ℝ) ≤ (q a : ℝ) := by exact_mod_cast hqa
      nlinarith [sq_nonneg ((q a : ℝ) - 2)]
    have hMa_sum : ∑ m ∈ Finset.range N, M a m / (m : ℝ) ^ 3 ≤ (1 - r)⁻¹ := by
      have hgeom : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr_nonneg hr_lt_one
      have hpow_eval : ∀ k : ℕ, M a ((q a) ^ k) / (((q a) ^ k : ℕ) : ℝ) ^ 3 = r ^ k := by
        intro k
        dsimp only [M, r]
        rw [ArithmeticFunction.ofPowerSeries_apply h1lt,
          (Nat.pow_right_injective h1lt).extend_apply, PowerSeries.coeff_mk]
        push_cast
        rw [← pow_mul, mul_comm k 3, pow_mul, ← div_pow]
      have hsum_le : ∑ m ∈ Finset.range N, M a m / (m : ℝ) ^ 3 ≤
          ∑ k ∈ Finset.range N, r ^ k := by
        have hsub : (Finset.range N).filter (fun m => ∃ k : ℕ, (q a) ^ k = m) ⊆
            (Finset.range N).image (fun k => (q a) ^ k) := by
          intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmN, k, rfl⟩
          refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
          exact (Nat.lt_pow_self h1lt).trans (Finset.mem_range.mp hmN)
        calc
          ∑ m ∈ Finset.range N, M a m / (m : ℝ) ^ 3
              = ∑ m ∈ (Finset.range N).filter (fun m => ∃ k : ℕ, (q a) ^ k = m),
                  M a m / (m : ℝ) ^ 3 := by
                    symm
                    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
                    have hno : ¬ ∃ k : ℕ, (q a) ^ k = m := fun hex =>
                      hnot (Finset.mem_filter.mpr ⟨hm, hex⟩)
                    dsimp only [M]
                    rw [ArithmeticFunction.ofPowerSeries_apply h1lt,
                      Function.extend_apply' _ _ _ hno]
                    simp
          _ ≤ ∑ m ∈ (Finset.range N).image (fun k => (q a) ^ k), M a m / (m : ℝ) ^ 3 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => ?_
                exact div_nonneg (hM_nonneg a hqa m) (by positivity)
          _ = ∑ k ∈ Finset.range N, M a ((q a) ^ k) / (((q a) ^ k : ℕ) : ℝ) ^ 3 := by
                rw [Finset.sum_image]
                intro k₁ _ k₂ _ hk
                exact Nat.pow_right_injective h1lt hk
          _ = ∑ k ∈ Finset.range N, r ^ k := by
                refine Finset.sum_congr rfl fun k _ => hpow_eval k
      exact hsum_le.trans ((hgeom.sum_le_tsum (Finset.range N) (fun k _ => by positivity)).trans_eq
        (tsum_geometric_of_lt_one hr_nonneg hr_lt_one))
    let G : ArithmeticFunction ℝ := ∏ i ∈ s, M i
    have hG_nonneg : ∀ n, 0 ≤ G n := hprod_nonneg s hs_q
    have hconv_le :
        ∑ n ∈ Finset.range N, (M a * G) n / (n : ℝ) ^ 3 ≤
          (∑ m ∈ Finset.range N, M a m / (m : ℝ) ^ 3) *
            (∑ b ∈ Finset.range N, G b / (b : ℝ) ^ 3) := by
      have hterm : ∀ n ∈ Finset.range N,
          (M a * G) n / (n : ℝ) ^ 3 =
            ∑ d ∈ n.divisorsAntidiagonal, (M a d.1 / (d.1 : ℝ) ^ 3) * (G d.2 / (d.2 : ℝ) ^ 3) := by
        intro n _
        rw [ArithmeticFunction.mul_apply, Finset.sum_div]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hmul : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
        rw [← hmul]
        push_cast
        rw [mul_pow, div_mul_div_comm]
      let sig := (Finset.range N).sigma (fun n => n.divisorsAntidiagonal)
      rw [Finset.sum_congr rfl hterm]
      have hsig_eq : ∑ n ∈ Finset.range N,
            ∑ d ∈ n.divisorsAntidiagonal, (M a d.1 / (d.1 : ℝ) ^ 3) * (G d.2 / (d.2 : ℝ) ^ 3) =
          ∑ x ∈ sig, (M a x.2.1 / (x.2.1 : ℝ) ^ 3) * (G x.2.2 / (x.2.2 : ℝ) ^ 3) := by
        exact (Finset.sum_sigma (Finset.range N) (fun n => n.divisorsAntidiagonal)
          (fun x => (M a x.2.1 / (x.2.1 : ℝ) ^ 3) * (G x.2.2 / (x.2.2 : ℝ) ^ 3))).symm
      rw [hsig_eq]
      have hinj : Set.InjOn (fun x : (n : ℕ) × (ℕ × ℕ) => x.2) (sig : Set _) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx' : x.2.1 * x.2.2 = x.1 :=
          (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
        have hy' : y.2.1 * y.2.2 = y.1 :=
          (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hy).2).1
        have h1 : x.1 = y.1 := by rw [← hx', ← hy', hxy]
        cases x; cases y
        simp only at h1 hxy
        subst h1; subst hxy
        rfl
      have hsub : sig.image (fun x => x.2) ⊆ (Finset.range N) ×ˢ (Finset.range N) := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        rcases Finset.mem_sigma.mp hx with ⟨hxN, hxd⟩
        rcases Nat.mem_divisorsAntidiagonal.mp hxd with ⟨hmul, hne⟩
        have h1pos : 0 < x.2.1 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hmul; exact hne hmul.symm)
        have h2pos : 0 < x.2.2 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hmul; exact hne hmul.symm)
        have hx1 : x.2.1 ≤ x.1 := hmul ▸ Nat.le_mul_of_pos_right x.2.1 h2pos
        have hx2 : x.2.2 ≤ x.1 := hmul ▸ Nat.le_mul_of_pos_left x.2.2 h1pos
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hx1.trans_lt (Finset.mem_range.mp hxN)),
          Finset.mem_range.mpr (hx2.trans_lt (Finset.mem_range.mp hxN))⟩
      calc
        ∑ x ∈ sig, (M a x.2.1 / (x.2.1 : ℝ) ^ 3) * (G x.2.2 / (x.2.2 : ℝ) ^ 3)
            = ∑ p ∈ sig.image (fun x => x.2),
                (M a p.1 / (p.1 : ℝ) ^ 3) * (G p.2 / (p.2 : ℝ) ^ 3) := by
                  rw [Finset.sum_image hinj]
        _ ≤ ∑ p ∈ (Finset.range N) ×ˢ (Finset.range N),
              (M a p.1 / (p.1 : ℝ) ^ 3) * (G p.2 / (p.2 : ℝ) ^ 3) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ?_
                exact mul_nonneg (div_nonneg (hM_nonneg a hqa p.1) (by positivity))
                  (div_nonneg (hG_nonneg p.2) (by positivity))
        _ = (∑ m ∈ Finset.range N, M a m / (m : ℝ) ^ 3) *
              (∑ b ∈ Finset.range N, G b / (b : ℝ) ^ 3) := by
                rw [Finset.sum_product, Finset.sum_mul]
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.mul_sum]
    have hG_sum_nonneg : 0 ≤ ∑ b ∈ Finset.range N, G b / (b : ℝ) ^ 3 :=
      Finset.sum_nonneg fun b _ => div_nonneg (hG_nonneg b) (by positivity)
    have hinv_nonneg : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
    exact hconv_le.trans (mul_le_mul hMa_sum ihs hG_sum_nonneg hinv_nonneg)

private lemma inv_one_sub_le_exp {q : ℕ} (hq : 2 ≤ q) :
    (1 - ((q : ℝ) + 1) / (q : ℝ) ^ 3)⁻¹ ≤ Real.exp (3 / (q : ℝ) ^ 2) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  let x : ℝ := ((q : ℝ) + 1) / (q : ℝ) ^ 3
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_le_half : x ≤ 1 / 2 := by
    dsimp only [x]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ((q : ℝ) - 2)]
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ h1mx_pos]
    nlinarith
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    linarith [Real.add_one_le_exp (2 * x)]
  have h3 : 2 * x ≤ 3 / (q : ℝ) ^ 2 := by
    dsimp only [x]
    rw [show 2 * (((q : ℝ) + 1) / (q : ℝ) ^ 3) = (2 * ((q : ℝ) + 1)) / (q : ℝ) ^ 3 by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact h1.trans (h2.trans (Real.exp_le_exp.mpr h3))

end OMA.WeakBSDLFunctionSummable

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R1.H1 := by
  intro K _ _ _ E _ hdeg
  open ArithmeticFunction IsDedekindDomain NumberField Filter in
  classical
  let q : HeightOneSpectrum (𝓞 K) → ℕ := fun p => Ideal.absNorm p.asIdeal
  let f : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun p =>
    (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K)
  let M : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℝ := fun p =>
    ArithmeticFunction.ofPowerSeries (q p) (PowerSeries.mk fun k => ((q p : ℝ) + 1) ^ k)
  have hq_ge : ∀ p : HeightOneSpectrum (𝓞 K), 2 ≤ q p := fun p => by
    have := HeightOneSpectrum.one_lt_absNorm p
    dsimp only [q]
    omega
  have hM_nonneg : ∀ p : HeightOneSpectrum (𝓞 K), ∀ n : ℕ, 0 ≤ M p n := by
    intro p n
    have h1lt : 1 < q p := by have := hq_ge p; omega
    dsimp only [M]
    rw [ArithmeticFunction.ofPowerSeries_apply h1lt]
    by_cases h : ∃ k : ℕ, (q p) ^ k = n
    · obtain ⟨k, rfl⟩ := h
      rw [(Nat.pow_right_injective h1lt).extend_apply, PowerSeries.coeff_mk]
      positivity
    · rw [Function.extend_apply' _ _ _ h]; simp
  have hf_bound : ∀ p : HeightOneSpectrum (𝓞 K), ∀ n : ℕ, |(f p n : ℝ)| ≤ M p n := by
    intro p n
    have hres := OMA.WeakBSDLFunctionSummable.card_residueField_eq_absNorm p
    have hfin : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := hres.1
    have hcard : Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = q p := hres.2
    have h1lt : 1 < q p := by have := hq_ge p; omega
    dsimp only [f, M, WeierstrassCurve.localEulerFactor]
    rw [hcard, ArithmeticFunction.ofPowerSeries_apply h1lt, ArithmeticFunction.ofPowerSeries_apply h1lt]
    by_cases h : ∃ k : ℕ, (q p) ^ k = n
    · obtain ⟨k, rfl⟩ := h
      rw [(Nat.pow_right_injective h1lt).extend_apply, (Nat.pow_right_injective h1lt).extend_apply,
        PowerSeries.coeff_mk]
      have hcoeff := @OMA.WeakBSDLFunctionSummable.abs_coeff_localPowerSeries_le
        (p.adicCompletionIntegers K) _ _ _ hfin (p.adicCompletion K) _ _ _
        (E.baseChange (p.adicCompletion K)) k
      rw [hcard] at hcoeff
      exact_mod_cast hcoeff
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
      simp
  have hf_tends : ∀ n : ℕ, ∀ᶠ p in Filter.cofinite, f p n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    have hfin_le : {p : HeightOneSpectrum (𝓞 K) | q p ≤ n}.Finite :=
      OMA.WeakBSDLFunctionSummable.finite_absNorm_le n
    rw [Filter.eventually_cofinite]
    refine hfin_le.subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq] at hp ⊢
    by_contra hlt
    push Not at hlt
    apply hp
    have hres := OMA.WeakBSDLFunctionSummable.card_residueField_eq_absNorm p
    have hcard : Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = q p := hres.2
    have h1lt : 1 < q p := by have := hq_ge p; omega
    rcases n with _ | _ | m
    · simp
    · dsimp only [f, WeierstrassCurve.localEulerFactor]
      rw [hcard, ArithmeticFunction.ofPowerSeries_apply_one,
        OMA.WeakBSDLFunctionSummable.constantCoeff_localPowerSeries]
      simp
    · dsimp only [f, WeierstrassCurve.localEulerFactor]
      rw [hcard, ArithmeticFunction.ofPowerSeries_apply h1lt,
        ArithmeticFunction.one_apply_ne (by omega)]
      rw [Function.extend_apply']
      · rfl
      · rintro ⟨k, hk⟩
        rcases k with _ | k'
        · simp at hk
        · have hle : q p ≤ (q p) ^ (k' + 1) := Nat.le_self_pow (Nat.succ_ne_zero k') (q p)
          omega
  have hprod_ev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f hf_tends
  let B : ℝ := Real.exp (6 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2)
  have hrange_bound : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ‖LSeries.term (fun n => (E.LFunction n : ℂ)) 3 n‖ ≤ B := by
    intro N
    have hev_all : ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 K)) in Filter.atTop,
        ∀ n ∈ Finset.range N, (∏ p ∈ S, f p) n = E.LFunction n :=
      Filter.eventually_all_finset (Finset.range N) |>.mpr fun n _ => hprod_ev n
    obtain ⟨S, hS⟩ := hev_all.exists
    have hmaj := OMA.WeakBSDLFunctionSummable.abs_finset_prod_le_majorant S f M
      (fun p _ => hM_nonneg p) (fun p _ => hf_bound p)
    have hterm_le : ∀ n ∈ Finset.range N,
        ‖LSeries.term (fun n => (E.LFunction n : ℂ)) 3 n‖ ≤
          ((∏ p ∈ S, M p) n) / (n : ℝ) ^ 3 := by
      intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_intCast,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
        have hre : (3 : ℂ).re = (3 : ℝ) := by norm_num
        rw [hre, Real.rpow_ofNat, ← hS n hn]
        exact div_le_div_of_nonneg_right (hmaj n).2 (by positivity)
    calc
      ∑ n ∈ Finset.range N, ‖LSeries.term (fun n => (E.LFunction n : ℂ)) 3 n‖
          ≤ ∑ n ∈ Finset.range N, ((∏ p ∈ S, M p) n) / (n : ℝ) ^ 3 :=
            Finset.sum_le_sum hterm_le
      _ ≤ ∏ p ∈ S, (1 - ((q p : ℝ) + 1) / (q p : ℝ) ^ 3)⁻¹ :=
            OMA.WeakBSDLFunctionSummable.sum_range_majorant_le S q (fun p _ => hq_ge p) N
      _ ≤ ∏ p ∈ S, Real.exp (3 / (q p : ℝ) ^ 2) := by
            refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ =>
              OMA.WeakBSDLFunctionSummable.inv_one_sub_le_exp (hq_ge p))
            have hqR : (2 : ℝ) ≤ (q p : ℝ) := by exact_mod_cast hq_ge p
            have hlt : ((q p : ℝ) + 1) / (q p : ℝ) ^ 3 < 1 := by
              rw [div_lt_one (by positivity)]
              nlinarith [sq_nonneg ((q p : ℝ) - 2)]
            exact inv_nonneg.mpr (by linarith)
      _ = Real.exp (∑ p ∈ S, 3 / (q p : ℝ) ^ 2) := by
            rw [Real.exp_sum]
      _ = Real.exp (3 * ∑ p ∈ S, (1 : ℝ) / (q p : ℝ) ^ 2) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ B := by
            dsimp only [B]
            refine Real.exp_le_exp.mpr ?_
            have hsum := OMA.WeakBSDLFunctionSummable.sum_inv_absNorm_sq_le hdeg S
            linarith
  exact Summable.of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) hrange_bound)
