import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H1_R2
import Mathlib

-- Credit: @GusEllerm

namespace OMA.ERHDedekindMobius

open ArithmeticFunction IsDedekindDomain NumberField Filter Complex
open scoped Topology NumberField

private noncomputable def gNat {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℕ :=
  ArithmeticFunction.ofPowerSeries (Ideal.absNorm p.asIdeal) (PowerSeries.mk fun _ => (1 : ℕ))

private noncomputable def gC {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℂ :=
  ArithmeticFunction.ofPowerSeries (Ideal.absNorm p.asIdeal) (PowerSeries.mk fun _ => (1 : ℂ))

private noncomputable def fC {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℂ :=
  ArithmeticFunction.ofPowerSeries (Ideal.absNorm p.asIdeal) (1 - PowerSeries.X)

private lemma gC_mul_fC {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) : gC p * fC p = 1 := by
  dsimp only [gC, fC]
  rw [← map_mul]
  have h1 : (PowerSeries.mk fun _ => (1 : ℂ)) * (1 - PowerSeries.X) = 1 := by
    ext n
    rcases n with _ | m
    · simp
    · rw [mul_comm, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_self, PowerSeries.coeff_one]
      simp
  rw [h1, map_one]

private lemma gC_eq_natCast {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (n : ℕ) : gC p n = (gNat p n : ℂ) := by
  have h1lt : 1 < Ideal.absNorm p.asIdeal := HeightOneSpectrum.one_lt_absNorm p
  dsimp only [gC, gNat]
  rw [ArithmeticFunction.ofPowerSeries_apply h1lt, ArithmeticFunction.ofPowerSeries_apply h1lt]
  by_cases h : ∃ k : ℕ, (Ideal.absNorm p.asIdeal) ^ k = n
  · obtain ⟨k, rfl⟩ := h
    rw [(Nat.pow_right_injective h1lt).extend_apply, (Nat.pow_right_injective h1lt).extend_apply]
    simp
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    simp

private lemma norm_fC_le_gNat {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (n : ℕ) : ‖fC p n‖ ≤ (gNat p n : ℝ) := by
  have h1lt : 1 < Ideal.absNorm p.asIdeal := HeightOneSpectrum.one_lt_absNorm p
  dsimp only [fC, gNat]
  rw [ArithmeticFunction.ofPowerSeries_apply h1lt, ArithmeticFunction.ofPowerSeries_apply h1lt]
  by_cases h : ∃ k : ℕ, (Ideal.absNorm p.asIdeal) ^ k = n
  · obtain ⟨k, rfl⟩ := h
    rw [(Nat.pow_right_injective h1lt).extend_apply, (Nat.pow_right_injective h1lt).extend_apply,
      PowerSeries.coeff_mk, Nat.cast_one]
    rcases k with _ | _ | m
    · simp
    · simp
    · rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
      simp
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    simp

private lemma prod_gC_eq_natCast {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    (∏ p ∈ S, gC p) n = ((∏ p ∈ S, gNat p) n : ℂ) := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty]
    rcases eq_or_ne n 1 with rfl | hn
    · simp
    · simp [ArithmeticFunction.one_apply_ne hn]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [gC_eq_natCast, ih d.2, Nat.cast_mul]

private lemma norm_prod_fC_le_prod_gNat {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    ‖(∏ p ∈ S, fC p) n‖ ≤ ((∏ p ∈ S, gNat p) n : ℝ) := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty]
    rcases eq_or_ne n 1 with rfl | hn
    · simp
    · simp [ArithmeticFunction.one_apply_ne hn]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Nat.cast_sum]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun d _ => ?_
    rw [norm_mul, Nat.cast_mul]
    exact mul_le_mul (norm_fC_le_gNat a d.1) (ih d.2) (norm_nonneg _) (Nat.cast_nonneg _)

private lemma heightOneSpectrum_dvd_prod_iff {K : Type*} [Field K] [NumberField K]
    (q : HeightOneSpectrum (𝓞 K)) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (e : HeightOneSpectrum (𝓞 K) → ℕ) :
    q.asIdeal ∣ ∏ r ∈ S, r.asIdeal ^ e r → q ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro h
    rw [Finset.prod_empty, Ideal.one_eq_top] at h
    have htop : q.asIdeal = ⊤ := eq_top_iff.mpr (Ideal.le_of_dvd h)
    exact absurd htop q.isPrime.ne_top
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases q.prime.dvd_or_dvd h with h1 | h2
    · have hqa : q.asIdeal ∣ a.asIdeal := q.prime.dvd_of_dvd_pow h1
      have hle : a.asIdeal ≤ q.asIdeal := Ideal.le_of_dvd hqa
      have heq : a.asIdeal = q.asIdeal := a.isMaximal.eq_of_le q.isPrime.ne_top hle
      have hqa_eq : q = a := (HeightOneSpectrum.asIdeal_injective heq).symm
      rw [hqa_eq]
      exact Finset.mem_insert_self a s
    · exact Finset.mem_insert_of_mem (ih h2)

private lemma ideal_eq_prod_multiplicity {K : Type*} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (hfac : ∀ q : HeightOneSpectrum (𝓞 K), q.asIdeal ∣ I → q ∈ S) :
    I = ∏ q ∈ S, q.asIdeal ^ multiplicity q.asIdeal I := by
  have hfinprod := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  have hsupp : Function.mulSupport (fun q : HeightOneSpectrum (𝓞 K) =>
      q.asIdeal ^ multiplicity q.asIdeal I) ⊆ (S : Set (HeightOneSpectrum (𝓞 K))) := by
    intro q hq
    rw [Function.mem_mulSupport] at hq
    have hm_ne : multiplicity q.asIdeal I ≠ 0 := fun h0 => by
      rw [h0, pow_zero] at hq
      exact hq rfl
    have hdvd : q.asIdeal ∣ I :=
      dvd_trans (dvd_pow_self q.asIdeal hm_ne) (pow_multiplicity_dvd q.asIdeal I)
    exact Finset.mem_coe.mpr (hfac q hdvd)
  calc
    I = ∏ᶠ q : HeightOneSpectrum (𝓞 K), q.asIdeal ^ multiplicity q.asIdeal I := hfinprod.symm
    _ = ∏ q ∈ S, q.asIdeal ^ multiplicity q.asIdeal I := finprod_eq_prod_of_mulSupport_subset _ hsupp

private lemma multiplicity_pow_mul_of_not_dvd {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (k : ℕ) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥)
    (hndvd : ¬ p.asIdeal ∣ J) :
    multiplicity p.asIdeal (p.asIdeal ^ k * J) = k := by
  have hI_ne : p.asIdeal ^ k * J ≠ ⊥ := mul_ne_zero (pow_ne_zero k p.ne_bot) hJ
  have hfin : FiniteMultiplicity p.asIdeal (p.asIdeal ^ k * J) := by
    refine ⟨Ideal.absNorm (p.asIdeal ^ k * J), fun hdvd => ?_⟩
    have hndvd_norm := map_dvd Ideal.absNorm hdvd
    rw [map_pow] at hndvd_norm
    have hpos : 0 < Ideal.absNorm (p.asIdeal ^ k * J) :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI_ne)
    have hle := Nat.le_of_dvd hpos hndvd_norm
    have hlt := Nat.lt_pow_self (HeightOneSpectrum.one_lt_absNorm p)
      (n := Ideal.absNorm (p.asIdeal ^ k * J) + 1)
    omega
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hdvd1 : p.asIdeal ^ (k + 1) ∣ p.asIdeal ^ k * J :=
      dvd_trans (pow_dvd_pow p.asIdeal hgt) (pow_multiplicity_dvd p.asIdeal (p.asIdeal ^ k * J))
    rw [pow_succ] at hdvd1
    exact hndvd ((mul_dvd_mul_iff_left (pow_ne_zero k p.ne_bot)).mp hdvd1)
  · exact hfin.le_multiplicity_of_pow_dvd (dvd_mul_right _ _)

private lemma prod_gNat_eq_card_ideals {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    (∏ p ∈ S, gNat p) n =
      Nat.card {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I = n ∧
        ∀ q : HeightOneSpectrum (𝓞 K), q.asIdeal ∣ I → q ∈ S} := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty]
    rcases n with _ | _ | m
    · simp only [ArithmeticFunction.map_zero]
      symm
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun ⟨I, hI_ne, hnorm, _⟩ => hI_ne (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩
    · have h1 : (1 : ArithmeticFunction ℕ) 1 = 1 := by simp
      rw [h1]
      have huniq : Unique {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I = 1 ∧
          ∀ q : HeightOneSpectrum (𝓞 K), q.asIdeal ∣ I → q ∈ (∅ : Finset _)} :=
        { default := ⟨⊤, top_ne_bot, Ideal.absNorm_top, fun q hq =>
            absurd (eq_top_iff.mpr (Ideal.le_of_dvd hq)) q.isPrime.ne_top⟩
          uniq := fun ⟨I, _, hnorm, _⟩ => Subtype.ext (Ideal.absNorm_eq_one_iff.mp hnorm) }
      rw [Nat.card_unique]
    · rw [ArithmeticFunction.one_apply_ne (by omega)]
      symm
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun ⟨I, hI_ne, hnorm, hfac⟩ => ?_⟩
      have hne_top : I ≠ ⊤ := fun htop => by
        rw [htop, Ideal.absNorm_top] at hnorm
        omega
      obtain ⟨M, hM_max, hIM⟩ := Ideal.exists_le_maximal I hne_top
      have hM_ne : M ≠ ⊥ := fun hbot => hI_ne (le_bot_iff.mp (hbot ▸ hIM))
      let q : HeightOneSpectrum (𝓞 K) := ⟨M, hM_max.isPrime, hM_ne⟩
      have hdvd : q.asIdeal ∣ I := Ideal.dvd_iff_le.mpr hIM
      exact Finset.notMem_empty q (hfac q hdvd)
  | insert p s hp ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [ArithmeticFunction.map_zero]
      symm
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun ⟨I, hI_ne, hnorm, _⟩ => hI_ne (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩
    · rw [Finset.prod_insert hp, ArithmeticFunction.mul_apply]
      have h1lt : 1 < Ideal.absNorm p.asIdeal := HeightOneSpectrum.one_lt_absNorm p
      let Sub (T : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) :=
        {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I = m ∧
          ∀ q : HeightOneSpectrum (𝓞 K), q.asIdeal ∣ I → q ∈ T}
      have hfin_sub : ∀ (T : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ), Finite (Sub T m) := by
        intro T m
        have hfin_all : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = m} :=
          (Ideal.finite_setOfPred_absNorm_eq m).to_subtype
        refine Finite.of_injective
          (fun x : Sub T m => (⟨x.1, x.2.2.1⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = m})) ?_
        rintro ⟨I₁, h₁⟩ ⟨I₂, h₂⟩ h
        simp only [Subtype.mk.injEq] at h
        subst h
        rfl
      let D := n.divisorsAntidiagonal.filter (fun d => ∃ k : ℕ, (Ideal.absNorm p.asIdeal) ^ k = d.1)
      have hlhs : ∑ d ∈ n.divisorsAntidiagonal, gNat p d.1 * (∏ q ∈ s, gNat q) d.2 =
          ∑ d ∈ D, Nat.card (Sub s d.2) := by
        have hstep : ∀ d ∈ n.divisorsAntidiagonal,
            gNat p d.1 * (∏ q ∈ s, gNat q) d.2 =
              if ∃ k : ℕ, (Ideal.absNorm p.asIdeal) ^ k = d.1 then Nat.card (Sub s d.2) else 0 := by
          intro d _
          dsimp only [gNat]
          rw [ArithmeticFunction.ofPowerSeries_apply h1lt]
          split_ifs with hex
          · obtain ⟨k, hk⟩ := hex
            rw [← hk, (Nat.pow_right_injective h1lt).extend_apply, PowerSeries.coeff_mk, one_mul]
            exact ih d.2
          · rw [Function.extend_apply' _ _ _ hex]
            simp
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
      rw [hlhs]
      have hcard_sigma : ∑ d ∈ D, Nat.card (Sub s d.2) = Nat.card (Σ d : D, Sub s d.1.2) := by
        have hfin_fiber : ∀ d : D, Finite (Sub s d.1.2) := fun d => hfin_sub s d.1.2
        rw [Nat.card_sigma, Finset.sum_coe_sort D (fun d => Nat.card (Sub s d.2))]
      rw [hcard_sigma]
      have hfac_insert : ∀ I : Sub (insert p s) n,
          I.1 = p.asIdeal ^ multiplicity p.asIdeal I.1 *
            ∏ q ∈ s, q.asIdeal ^ multiplicity q.asIdeal I.1 := fun I => by
        have h := ideal_eq_prod_multiplicity I.2.1 I.2.2.2
        rwa [Finset.prod_insert hp] at h
      have hto_fac : ∀ (k : ℕ) (J : Ideal (𝓞 K)),
          (∀ q : HeightOneSpectrum (𝓞 K), q.asIdeal ∣ J → q ∈ s) →
          ∀ q : HeightOneSpectrum (𝓞 K), q.asIdeal ∣ p.asIdeal ^ k * J → q ∈ insert p s := by
        intro k J hJ q hq
        rcases q.prime.dvd_or_dvd hq with h1 | h2
        · have hqp : q.asIdeal ∣ p.asIdeal := q.prime.dvd_of_dvd_pow h1
          have heq : p.asIdeal = q.asIdeal :=
            p.isMaximal.eq_of_le q.isPrime.ne_top (Ideal.le_of_dvd hqp)
          rw [(HeightOneSpectrum.asIdeal_injective heq).symm]
          exact Finset.mem_insert_self p s
        · exact Finset.mem_insert_of_mem (hJ q h2)
      let toF : (Σ d : D, Sub s d.1.2) → Sub (insert p s) n := fun ⟨d, J⟩ =>
        let k := (Finset.mem_filter.mp d.2).2.choose
        ⟨p.asIdeal ^ k * J.1,
          mul_ne_zero (pow_ne_zero k p.ne_bot) J.2.1,
          by
            have hk : (Ideal.absNorm p.asIdeal) ^ k = d.1.1 :=
              (Finset.mem_filter.mp d.2).2.choose_spec
            rw [map_mul, map_pow, hk, J.2.2.1]
            exact (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp d.2).1).1,
          hto_fac k J.1 J.2.2.2⟩
      let invF : Sub (insert p s) n → (Σ d : D, Sub s d.1.2) := fun I =>
        let k := multiplicity p.asIdeal I.1
        let J : Ideal (𝓞 K) := ∏ q ∈ s, q.asIdeal ^ multiplicity q.asIdeal I.1
        ⟨⟨((Ideal.absNorm p.asIdeal) ^ k, Ideal.absNorm J),
            Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by
                rw [← map_pow, ← map_mul, ← hfac_insert I, I.2.2.1], hn0⟩, ⟨k, rfl⟩⟩⟩,
          ⟨J, fun hJ0 => by
              have h := hfac_insert I
              change I.1 = p.asIdeal ^ k * J at h
              simp [hJ0] at h
              exact I.2.1 h,
            rfl,
            fun q hq => heightOneSpectrum_dvd_prod_iff q s (fun r => multiplicity r.asIdeal I.1) hq⟩⟩
      have hleft : Function.LeftInverse invF toF := by
        rintro ⟨d, J⟩
        set k := (Finset.mem_filter.mp d.2).2.choose
        have hk : (Ideal.absNorm p.asIdeal) ^ k = d.1.1 :=
          (Finset.mem_filter.mp d.2).2.choose_spec
        set I₀ : Ideal (𝓞 K) := p.asIdeal ^ k * J.1
        have hI₀_ne : I₀ ≠ ⊥ := mul_ne_zero (pow_ne_zero k p.ne_bot) J.2.1
        have hmult_p : multiplicity p.asIdeal I₀ = k :=
          multiplicity_pow_mul_of_not_dvd p k J.2.1 (fun h => hp (J.2.2.2 p h))
        have hfac_I₀ : I₀ = p.asIdeal ^ k * ∏ q ∈ s, q.asIdeal ^ multiplicity q.asIdeal I₀ := by
          have h := ideal_eq_prod_multiplicity hI₀_ne (hto_fac k J.1 J.2.2.2)
          rw [Finset.prod_insert hp, hmult_p] at h
          exact h
        have hJ_eq : ∏ q ∈ s, q.asIdeal ^ multiplicity q.asIdeal I₀ = J.1 :=
          mul_left_cancel₀ (pow_ne_zero k p.ne_bot) hfac_I₀.symm
        have hd_eq : ((Ideal.absNorm p.asIdeal) ^ multiplicity p.asIdeal I₀,
            Ideal.absNorm (∏ q ∈ s, q.asIdeal ^ multiplicity q.asIdeal I₀)) = d.1 := by
          rw [hmult_p, hk, hJ_eq, J.2.2.1]
        have hdp : (invF (toF ⟨d, J⟩)).1 = d := Subtype.ext hd_eq
        refine Sigma.ext hdp ?_
        have hval : ∀ {a b : D} (hab : a = b) (x : Sub s a.1.2) (y : Sub s b.1.2),
            x.1 = y.1 → HEq x y := by
          rintro a _ rfl x y hxy
          exact heq_of_eq (Subtype.ext hxy)
        exact hval hdp (invF (toF ⟨d, J⟩)).2 J hJ_eq
      have hright : Function.RightInverse invF toF := by
        intro I
        apply Subtype.ext
        change p.asIdeal ^ _ * (∏ q ∈ s, q.asIdeal ^ multiplicity q.asIdeal I.1) = I.1
        have hspec : (Ideal.absNorm p.asIdeal) ^
            (Exists.choose (⟨multiplicity p.asIdeal I.1, rfl⟩ :
              ∃ k : ℕ, (Ideal.absNorm p.asIdeal) ^ k =
                (Ideal.absNorm p.asIdeal) ^ multiplicity p.asIdeal I.1)) =
            (Ideal.absNorm p.asIdeal) ^ multiplicity p.asIdeal I.1 :=
          Exists.choose_spec (⟨multiplicity p.asIdeal I.1, rfl⟩ :
            ∃ k : ℕ, (Ideal.absNorm p.asIdeal) ^ k =
              (Ideal.absNorm p.asIdeal) ^ multiplicity p.asIdeal I.1)
        have hk_eq := Nat.pow_right_injective h1lt hspec
        rw [hk_eq]
        exact (hfac_insert I).symm
      exact Nat.card_congr ⟨toF, invF, hleft, hright⟩

private lemma finite_absNorm_le {K : Type*} [Field K] [NumberField K] (B : ℕ) :
    {p : HeightOneSpectrum (𝓞 K) | Ideal.absNorm p.asIdeal ≤ B}.Finite := by
  have hunion : {p : HeightOneSpectrum (𝓞 K) | Ideal.absNorm p.asIdeal ≤ B} ⊆
      ⋃ n ∈ Finset.range (B + 1), {p : HeightOneSpectrum (𝓞 K) | Ideal.absNorm p.asIdeal = n} := by
    intro p hp
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨Ideal.absNorm p.asIdeal, Nat.lt_succ_of_le hp, rfl⟩
  refine ((Finset.range (B + 1)).finite_toSet.biUnion fun n _ => ?_).subset hunion
  exact (Ideal.finite_setOfPred_absNorm_eq n).preimage (HeightOneSpectrum.asIdeal_injective.injOn)

private lemma exists_linear_bound_card_absNorm_eq {K : Type*} [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 →
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) ≤ C * (n : ℝ) := by
  have ht := (Ideal.tendsto_norm_le_div_atTop K).comp tendsto_natCast_atTop_atTop
  set L : ℝ := (2 ^ InfinitePlace.nrRealPlaces K * (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      NumberField.Units.regulator K * classNumber K) /
    (NumberField.Units.torsionOrder K * Real.sqrt |discr K|)
  have hev : ∀ᶠ n : ℕ in atTop,
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ (n : ℝ)} : ℝ) / (n : ℝ) ≤ L + 1 := by
    have hmem : Set.Iic (L + 1) ∈ 𝓝 L := Iic_mem_nhds (by linarith)
    exact ht.eventually hmem
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let C : ℝ := max (max (L + 1) 0)
    (∑ k ∈ Finset.range N₀, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ))
  refine ⟨C, fun n hn0 => ?_⟩
  have hC_nonneg : 0 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  by_cases hn : N₀ ≤ n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hle_div := hN₀ n hn
    have hcard_le : (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ (n : ℝ)} : ℝ) ≤
        (L + 1) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hle_div
    have hfin_le : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ (n : ℝ)} := by
      have hset : {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ (n : ℝ)} =
          {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ n} := by
        ext I; simp
      have hfin_nat : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ n}.Finite := by
        have hu : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ n} ⊆
            ⋃ k ∈ Finset.range (n + 1), {I : Ideal (𝓞 K) | Ideal.absNorm I = k} := by
          intro I hI
          simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
          exact ⟨Ideal.absNorm I, Nat.lt_succ_of_le hI, rfl⟩
        exact ((Finset.range (n + 1)).finite_toSet.biUnion fun k _ =>
          Ideal.finite_setOfPred_absNorm_eq k).subset hu
      rw [← hset] at hfin_nat
      exact hfin_nat.to_subtype
    have hinj : Function.Injective (fun x : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =>
        (⟨x.1, by simp [x.2]⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ (n : ℝ)})) := by
      rintro ⟨I₁, h₁⟩ ⟨I₂, h₂⟩ h
      simp only [Subtype.mk.injEq] at h
      subst h
      rfl
    have hle_nat : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} ≤
        Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ (n : ℝ)} :=
      Nat.card_le_card_of_injective _ hinj
    have hle_real : (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) ≤
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ (n : ℝ)} : ℝ) := by
      exact_mod_cast hle_nat
    have hL_le_C : L + 1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    exact hle_real.trans (hcard_le.trans (mul_le_mul_of_nonneg_right hL_le_C hn_pos.le))
  · push Not at hn
    have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
    have hle_sum : (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) ≤
        ∑ k ∈ Finset.range N₀, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ) :=
      Finset.single_le_sum (f := fun k => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ))
        (fun k _ => Nat.cast_nonneg _) hmem
    have hle_C : (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) ≤ C :=
      hle_sum.trans (le_max_right _ _)
    calc
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) ≤ C := hle_C
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_left h1_le_n hC_nonneg

end OMA.ERHDedekindMobius

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H1_R2.H1 := by
  intro K _ _ _ _
  open ArithmeticFunction IsDedekindDomain NumberField Filter Complex in
  open scoped Topology in
  classical
  let a : ArithmeticFunction ℂ := ArithmeticFunction.eulerProduct (OMA.ERHDedekindMobius.fC (K := K))
  let c : ArithmeticFunction ℂ :=
    ⟨fun n => if n = 0 then 0 else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ), by simp⟩
  have hf_tends : ∀ n : ℕ, ∀ᶠ p : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      OMA.ERHDedekindMobius.fC p n = (1 : ArithmeticFunction ℂ) n := by
    intro n
    have hfin := OMA.ERHDedekindMobius.finite_absNorm_le (K := K) n
    rw [Filter.eventually_cofinite]
    refine hfin.subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq] at hp ⊢
    by_contra hlt
    push Not at hlt
    apply hp
    have h1lt : 1 < Ideal.absNorm p.asIdeal := HeightOneSpectrum.one_lt_absNorm p
    rcases n with _ | _ | m
    · simp
    · dsimp only [OMA.ERHDedekindMobius.fC]
      rw [ArithmeticFunction.ofPowerSeries_apply_one]
      simp
    · dsimp only [OMA.ERHDedekindMobius.fC]
      rw [ArithmeticFunction.ofPowerSeries_apply h1lt, ArithmeticFunction.one_apply_ne (by omega),
        Function.extend_apply']
      · rfl
      · rintro ⟨k, hk⟩
        rcases k with _ | k'
        · simp at hk
        · have hle : Ideal.absNorm p.asIdeal ≤ (Ideal.absNorm p.asIdeal) ^ (k' + 1) :=
            Nat.le_self_pow (Nat.succ_ne_zero k') _
          omega
  have ha_ev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo
    (OMA.ERHDedekindMobius.fC (K := K)) hf_tends
  have hprod_gNat_eq_c : ∀ (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      0 < n → (∀ p : HeightOneSpectrum (𝓞 K), Ideal.absNorm p.asIdeal ≤ n → p ∈ S) →
      (∏ p ∈ S, OMA.ERHDedekindMobius.gNat p) n =
        Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
    intro n S hn hS
    rw [OMA.ERHDedekindMobius.prod_gNat_eq_card_ideals S n]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1, x.2.2.1⟩
        invFun := fun y => ⟨y.1, fun h0 => by
            have := Ideal.absNorm_eq_zero_iff.mpr h0
            omega,
          y.2, fun q hq => hS q (Nat.le_of_dvd hn (y.2 ▸ map_dvd Ideal.absNorm hq))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hconv : ∀ n : ℕ, 0 < n →
      (∑ d ∈ n.divisorsAntidiagonal,
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.1} : ℂ) * a d.2) =
        if n = 1 then 1 else 0 := by
    intro n hn
    have hfin_le := OMA.ERHDedekindMobius.finite_absNorm_le (K := K) n
    let S₀ : Finset (HeightOneSpectrum (𝓞 K)) := hfin_le.toFinset
    have hev_a : ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 K)) in Filter.atTop,
        ∀ d ∈ Finset.range (n + 1), (∏ p ∈ S, OMA.ERHDedekindMobius.fC p) d = a d :=
      (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun d _ => ha_ev d
    have hev_S : ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 K)) in Filter.atTop, S₀ ⊆ S :=
      Filter.eventually_ge_atTop S₀
    obtain ⟨S, hSa, hS₀⟩ := (hev_a.and hev_S).exists
    have hS_cov : ∀ (m : ℕ), m ≤ n → ∀ p : HeightOneSpectrum (𝓞 K),
        Ideal.absNorm p.asIdeal ≤ m → p ∈ S := by
      intro m hm p hp
      exact hS₀ (hfin_le.mem_toFinset.mpr (hp.trans hm))
    have hsum_eq :
        ∑ d ∈ n.divisorsAntidiagonal,
          (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.1} : ℂ) * a d.2 =
        ((∏ p ∈ S, OMA.ERHDedekindMobius.gC p) * (∏ p ∈ S, OMA.ERHDedekindMobius.fC p)) n := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun d hd => ?_
      rcases Nat.mem_divisorsAntidiagonal.mp hd with ⟨hmul, _⟩
      have hd1_pos : 0 < d.1 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hmul; omega
      have hd2_pos : 0 < d.2 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hmul; omega
      have hd1_le : d.1 ≤ n := hmul ▸ Nat.le_mul_of_pos_right d.1 hd2_pos
      have hd2_le : d.2 ≤ n := hmul ▸ Nat.le_mul_of_pos_left d.2 hd1_pos
      rw [OMA.ERHDedekindMobius.prod_gC_eq_natCast,
        hprod_gNat_eq_c d.1 S hd1_pos (hS_cov d.1 hd1_le),
        hSa d.2 (Finset.mem_range.mpr (Nat.lt_succ_of_le hd2_le))]
    rw [hsum_eq, ← Finset.prod_mul_distrib]
    have hprod1 : ∏ p ∈ S, (OMA.ERHDedekindMobius.gC p * OMA.ERHDedekindMobius.fC p) = 1 := by
      simp [OMA.ERHDedekindMobius.gC_mul_fC]
    rw [hprod1]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · simp [ArithmeticFunction.one_apply_ne hn1, hn1]
  have ha_le_c : ∀ n : ℕ, 0 < n →
      ‖a n‖ ≤ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) := by
    intro n hn
    have hfin_le := OMA.ERHDedekindMobius.finite_absNorm_le (K := K) n
    let S₀ : Finset (HeightOneSpectrum (𝓞 K)) := hfin_le.toFinset
    obtain ⟨S, hSa, hS₀⟩ := ((ha_ev n).and (Filter.eventually_ge_atTop S₀)).exists
    rw [← hSa]
    have hbound := OMA.ERHDedekindMobius.norm_prod_fC_le_prod_gNat S n
    rw [hprod_gNat_eq_c n S hn fun p hp => hS₀ (hfin_le.mem_toFinset.mpr hp)] at hbound
    exact hbound
  refine ⟨a, hconv, fun z hz => ?_⟩
  obtain ⟨C, hC⟩ := OMA.ERHDedekindMobius.exists_linear_bound_card_absNorm_eq (K := K)
  have hc_sum : LSeriesSummable (fun n => c n) z := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hz ⟨C, fun n hn0 => ?_⟩
    have hc_val : c n = (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) := by
      change (if n = 0 then 0 else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) = _
      simp [hn0]
    rw [hc_val, Complex.norm_natCast]
    have hexp : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    exact hC n hn0
  have ha_sum : LSeriesSummable (fun n => a n) z := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hz ⟨C, fun n hn0 => ?_⟩
    have hexp : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    exact (ha_le_c n (Nat.pos_of_ne_zero hn0)).trans (hC n hn0)
  have hca_eq_one : c * a = 1 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [ArithmeticFunction.mul_apply]
      have hsum_eq : ∑ d ∈ n.divisorsAntidiagonal, c d.1 * a d.2 =
          ∑ d ∈ n.divisorsAntidiagonal,
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.1} : ℂ) * a d.2 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rcases Nat.mem_divisorsAntidiagonal.mp hd with ⟨hmul, _⟩
        have hd1_ne : d.1 ≠ 0 := fun h0 => by simp [h0] at hmul; exact hn0 hmul.symm
        have hc_d1 : c d.1 = (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.1} : ℂ) := by
          change (if d.1 = 0 then 0 else _) = _
          simp [hd1_ne]
        rw [hc_d1]
      rw [hsum_eq, hconv n (Nat.pos_of_ne_zero hn0)]
      rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · simp [ArithmeticFunction.one_apply_ne hn1, hn1]
  have hzeta_eq : LSeries (fun n => c n) z = dedekindZeta K z := by
    unfold dedekindZeta
    refine LSeries_congr (s := z) fun {n} hn0 => ?_
    change (if n = 0 then 0 else _) = _
    simp [hn0]
  have hmul_L : dedekindZeta K z * LSeries (fun n => a n) z = 1 := by
    rw [← hzeta_eq, ← ArithmeticFunction.LSeries_mul' hc_sum ha_sum, hca_eq_one]
    unfold LSeries
    rw [tsum_eq_single 1]
    · simp [LSeries.term]
    · intro b hb
      rcases eq_or_ne b 0 with rfl | hb0
      · simp [LSeries.term]
      · simp [LSeries.term_of_ne_zero hb0, ArithmeticFunction.one_apply_ne hb]
  have hhas : HasSum (LSeries.term (fun n => a n) z) (LSeries (fun n => a n) z) :=
    ha_sum.LSeriesHasSum
  have htend_range : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range (N + 2), LSeries.term (fun n => a n) z n) atTop
      (𝓝 (LSeries (fun n => a n) z)) :=
    hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  have htend_a : Tendsto (fun N : ℕ =>
      ∑ i ∈ Finset.range (N + 1), ((i : ℂ) + 1) ^ (-z) * a (i + 1)) atTop
      (𝓝 (LSeries (fun n => a n) z)) := by
    refine htend_range.congr fun N => ?_
    rw [Finset.sum_range_succ', LSeries.term_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero i), Nat.cast_succ,
      div_eq_mul_inv, ← Complex.cpow_neg, mul_comm]
  have hfinal := htend_a.const_mul (dedekindZeta K z)
  rwa [hmul_L] at hfinal
