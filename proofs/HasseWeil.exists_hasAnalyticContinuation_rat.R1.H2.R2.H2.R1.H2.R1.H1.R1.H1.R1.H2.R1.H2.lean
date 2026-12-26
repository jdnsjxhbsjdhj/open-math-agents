import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# A Sturm bound for weight-2 cusp forms on `Γ₀(M)`

Take the norm of `f` to level one: the product of the translates `f ∣[2] γ` over coset
representatives of `Γ₀(M)` in `SL₂(ℤ)` (Mathlib's `ModularForm.norm`, see
https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/NumberTheory/ModularForms/NormTrace.lean).
It vanishes at `∞` to at least the order of `f`, since the other factors are bounded there, and
it is zero only if `f` is, by isolated zeros. The level-one Sturm bound then finishes.
-/

open UpperHalfPlane Filter Topology Complex

private abbrev G0 (M : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private abbrev L1 : Subgroup (GL (Fin 2) ℝ) :=
  (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range

/-- The coset product of `f` is a level-one modular form. -/
private lemma coset (M : ℕ) (hM : 0 < M) : ∃ μ : ℕ, ∃ γ : Fin μ → Matrix.SpecialLinearGroup (Fin 2) ℤ,
    (∃ i₀, γ i₀ = 1) ∧ ∀ f : CuspForm (G0 M) 2, ∃ F : ModularForm L1 (2 * μ : ℕ),
      ⇑F = ∏ i, SlashAction.map (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ (γ i)) (⇑f) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := G0 M
  let ℋ : Subgroup (GL (Fin 2) ℝ) := L1
  let Q := ℋ ⧸ 𝒢.subgroupOf ℋ
  let : Fintype Q := Fintype.ofFinite Q
  let e : Fin (Nat.card Q) ≃ Q := (Finite.equivFin Q).symm
  have hrep (q : Q) : ∃ t : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ t, ⟨t, rfl⟩⟩⟧ : Q) = q ∧ (q = ⟦1⟧ → t = 1) := by
    by_cases hq : q = ⟦1⟧
    · exact ⟨1, by rw [hq]; congr 1; ext1; simp, fun _ => rfl⟩
    · induction q using Quotient.inductionOn with
      | h r =>
        obtain ⟨t, ht⟩ := r.2
        refine ⟨t, ?_, fun h => absurd h hq⟩
        congr 1
        ext1
        exact ht
  choose t ht ht1 using hrep
  refine ⟨Nat.card Q, fun i => (t (e i))⁻¹, ⟨e.symm ⟦1⟧, by simp [ht1]⟩, fun f => ?_⟩
  refine ⟨ModularForm.mcast (by push_cast; ring) (ModularForm.norm ℋ f), ?_⟩
  funext τ
  rw [show (ModularForm.mcast _ (ModularForm.norm ℋ f) : ℍ → ℂ) τ = ModularForm.norm ℋ f τ from rfl,
    ModularForm.coe_norm]
  simp only [Finset.prod_apply]
  rw [← Equiv.prod_comp e (fun q => SlashInvariantForm.quotientFunc f q τ)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hq := SlashInvariantForm.quotientFunc_mk (k := 2) (𝒢 := 𝒢) (ℋ := ℋ) f
    ⟨Matrix.SpecialLinearGroup.mapGL ℝ (t (e i)), ⟨t (e i), rfl⟩⟩
  rw [ht (e i)] at hq
  rw [hq]
  simp [map_inv]

/-- A vanishing coset product forces `f = 0`. -/
private lemma prod_eq_zero {M μ : ℕ} (γ : Fin μ → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (f : CuspForm (G0 M) 2)
    (hprod : (∏ i, SlashAction.map (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ (γ i)) (⇑f)) = 0) :
    f = 0 := by
  by_contra hf
  set g : Fin μ → ℍ → ℂ := fun i =>
    SlashAction.map (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ (γ i)) (⇑f) with hg
  have hne (i : Fin μ) : g i ≠ 0 := by
    intro h
    apply hf
    have h1 : SlashAction.map (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ (γ i))⁻¹ (g i) = ⇑f := by
      rw [hg]
      simp only
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [h, SlashAction.zero_slash] at h1
    exact DFunLike.coe_injective h1.symm
  let U : Set ℂ := {z | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hI : Complex.I ∈ U := by simp [U]
  have hev (i : Fin μ) : ∀ᶠ z in 𝓝[≠] Complex.I, (g i ∘ ofComplex) z ≠ 0 := by
    have han : AnalyticOnNhd ℂ (g i ∘ ofComplex) U :=
      (UpperHalfPlane.mdifferentiable_iff.mp ((ModularFormClass.holo f).slash _ _)).analyticOnNhd hU
    rw [Filter.eventually_iff_exists_mem]
    by_contra hfr
    have hfr' : ∃ᶠ z in 𝓝[≠] Complex.I, (g i ∘ ofComplex) z = 0 := by
      rw [Filter.Frequently]
      intro hc
      exact hfr ⟨_, hc, fun z hz => hz⟩
    have hEq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected hI hfr'
    apply hne i
    funext τ
    have := hEq τ.2
    simpa [Function.comp_apply, ofComplex_apply] using this
  have hall : ∀ᶠ z in 𝓝[≠] Complex.I, z ∈ U ∧ ∀ i, (g i ∘ ofComplex) z ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hI)).and (Filter.eventually_all.mpr hev)
  obtain ⟨z, hzU, hz⟩ := hall.exists
  have h0 := congrFun hprod ⟨z, hzU⟩
  rw [Finset.prod_apply] at h0
  refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_) h0
  have := hz i
  simpa [Function.comp_apply, ofComplex_apply_of_im_pos hzU] using this

private lemma e_mul_q_pow (n : ℕ) (τ : ℍ) :
    cexp (-2 * Real.pi * Complex.I * n * τ) * Function.Periodic.qParam 1 τ ^ n = 1 := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  push_cast
  ring

private lemma e_succ (n : ℕ) (τ : ℍ) :
    cexp (-2 * Real.pi * Complex.I * n * τ) =
      Function.Periodic.qParam 1 τ * cexp (-2 * Real.pi * Complex.I * (n + 1 : ℕ) * τ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma shift_hasSum {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hs : ∀ τ : ℍ, HasSum (fun n => a n • Function.Periodic.qParam 1 τ ^ n) (f τ)) (j : ℕ)
    (τ : ℍ) :
    HasSum (fun n => a (n + j) • Function.Periodic.qParam 1 τ ^ n)
      ((f τ - ∑ i ∈ Finset.range j, a i • Function.Periodic.qParam 1 τ ^ i) *
        cexp (-2 * Real.pi * Complex.I * j * τ)) := by
  have h1 := ((hasSum_nat_add_iff' j).mpr (hs τ)).mul_right (cexp (-2 * Real.pi * Complex.I * j * τ))
  have heq : (fun n => a (n + j) • Function.Periodic.qParam 1 τ ^ n) = fun n =>
      a (n + j) • Function.Periodic.qParam 1 τ ^ (n + j) * cexp (-2 * Real.pi * Complex.I * j * τ) := by
    funext n
    rw [smul_eq_mul, smul_eq_mul, pow_add, mul_assoc, mul_assoc, mul_comm (_ ^ j),
      e_mul_q_pow, mul_one]
  rw [heq]
  exact h1

/-- Vanishing of the first `m` coefficients makes `f · q⁻ᵐ` bounded at `∞`. -/
private lemma bdd_of_vanish {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hs : ∀ τ : ℍ, HasSum (fun n => a n • Function.Periodic.qParam 1 τ ^ n) (f τ)) (m : ℕ)
    (hm : ∀ n < m, a n = 0) :
    IsBoundedAtImInfty (fun τ : ℍ => f τ * cexp (-2 * Real.pi * Complex.I * m * τ)) := by
  apply isBoundedAtImInfty_of_hasSum_qExpansion one_pos (c := fun n => a (n + m))
  intro τ
  have := shift_hasSum hs m τ
  rwa [Finset.sum_eq_zero (fun i hi => by rw [hm i (Finset.mem_range.mp hi), zero_smul]),
    sub_zero] at this

/-- Boundedness of `f · q⁻ᵐ` at `∞` makes the first `m` coefficients vanish. -/
private lemma vanish_of_bdd {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hs : ∀ τ : ℍ, HasSum (fun n => a n • Function.Periodic.qParam 1 τ ^ n) (f τ)) (m : ℕ)
    (hb : IsBoundedAtImInfty (fun τ : ℍ => f τ * cexp (-2 * Real.pi * Complex.I * m * τ))) :
    ∀ n < m, a n = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hex : ∃ n, n < m ∧ a n ≠ 0 := hne
  let j := Nat.find hex
  have hjm : j < m := (Nat.find_spec hex).1
  have hj : a j ≠ 0 := (Nat.find_spec hex).2
  have hmin : ∀ n < j, a n = 0 := fun n hn => by
    have := Nat.find_min hex hn
    push Not at this
    exact this (hn.trans hjm)
  let q : ℍ → ℂ := fun τ => Function.Periodic.qParam 1 τ
  let B : ℍ → ℂ := fun τ => (f τ - a j * q τ ^ j) * cexp (-2 * Real.pi * Complex.I * (j + 1 : ℕ) * τ)
  have hB : IsBoundedAtImInfty B := by
    apply isBoundedAtImInfty_of_hasSum_qExpansion one_pos (c := fun n => a (n + (j + 1)))
    intro τ
    have := shift_hasSum hs (j + 1) τ
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
      rw [hmin i (Finset.mem_range.mp hi), zero_smul]), zero_add, smul_eq_mul] at this
    exact this
  have hid : (fun _ : ℍ => a j) =
      (fun τ => f τ * cexp (-2 * Real.pi * Complex.I * m * τ)) * (fun τ => q τ ^ (m - j)) - q * B := by
    funext τ
    simp only [Pi.mul_apply, Pi.sub_apply, B]
    have h1 := e_mul_q_pow (j + 1) τ
    have h2 := e_succ j τ
    have h3 : cexp (-2 * Real.pi * Complex.I * m * τ) * q τ ^ (m - j) =
        cexp (-2 * Real.pi * Complex.I * j * τ) := by
      have := e_mul_q_pow (m - j) τ
      rw [show (m : ℂ) = ((m - j : ℕ) : ℂ) + j by push_cast [Nat.cast_sub hjm.le]; ring]
      rw [show -2 * Real.pi * Complex.I * (((m - j : ℕ) : ℂ) + j) * τ =
        -2 * Real.pi * Complex.I * ((m - j : ℕ) : ℂ) * τ + -2 * Real.pi * Complex.I * j * τ by ring,
        Complex.exp_add]
      linear_combination cexp (-2 * Real.pi * Complex.I * j * τ) * this
    have h4 : f τ * cexp (-2 * Real.pi * Complex.I * m * τ) * q τ ^ (m - j) =
        f τ * cexp (-2 * Real.pi * Complex.I * j * τ) := by rw [mul_assoc, h3]
    rw [h4, h2]
    simp only [q] at h1 ⊢
    rw [pow_succ] at h1
    linear_combination (-(a j)) * h1
  have hq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have hqp : Tendsto (fun τ => q τ ^ (m - j)) atImInfty (𝓝 0) := by
    simpa [zero_pow (Nat.sub_pos_of_lt hjm).ne'] using hq.pow (m - j)
  have hT : Tendsto (fun _ : ℍ => a j) atImInfty (𝓝 0) := by
    rw [hid]
    have t1 : ZeroAtFilter atImInfty
        ((fun τ => f τ * cexp (-2 * Real.pi * Complex.I * m * τ)) * (fun τ => q τ ^ (m - j))) :=
      hb.mul_zeroAtFilter hqp
    have t2 : ZeroAtFilter atImInfty (B * q) := hB.mul_zeroAtFilter hq
    rw [mul_comm q B]
    have := Filter.Tendsto.sub t1 t2
    rw [sub_zero] at this
    exact this
  exact hj (tendsto_const_nhds_iff.mp hT)

/-- The coset product vanishes at `∞` to at least the order of `f`. -/
private lemma order {M μ : ℕ} (hM : 0 < M) (γ : Fin μ → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hγ : ∃ i₀, γ i₀ = 1) (f : CuspForm (G0 M) 2) {k : ℤ} (F : ModularForm L1 k)
    (hFf : ⇑F = ∏ i, SlashAction.map (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ (γ i)) (⇑f))
    (m : ℕ) (hm : ∀ n < m, (UpperHalfPlane.qExpansion 1 f).coeff n = 0) :
    ∀ n < m, (UpperHalfPlane.qExpansion 1 F).coeff n = 0 := by
  obtain ⟨i₀, hi₀⟩ := hγ
  have : NeZero M := ⟨hM.ne'⟩
  set H : ℍ → ℂ := ∏ i ∈ Finset.univ.erase i₀,
    SlashAction.map (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ (γ i)) (⇑f) with hH
  have hHb : IsBoundedAtImInfty H := by
    rw [hH]
    refine Finset.prod_induction _ (fun g => IsBoundedAtImInfty g)
      (fun a b ha hb => ha.mul hb) (Filter.const_boundedAtFilter _ (1 : ℂ)) fun i _ => ?_
    exact ModularFormClass.bdd_at_infty_slash f (γ i)
  have hFH : ⇑F = ⇑f * H := by
    rw [hFf, hH, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hi₀, map_one,
      SlashAction.slash_one]
  apply vanish_of_bdd (fun τ => hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex _ (by simp))
    (ModularFormClass.holo _) (ModularFormClass.bdd_at_infty _) τ) m
  have := (bdd_of_vanish (fun τ => hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex _ (by simp))
    (ModularFormClass.holo _) (ModularFormClass.bdd_at_infty _) τ) m hm).mul hHb
  have heq : (fun τ : ℍ => F τ * Complex.exp (-2 * Real.pi * Complex.I * m * τ)) =
      (fun τ : ℍ => f τ * Complex.exp (-2 * Real.pi * Complex.I * m * τ)) * H := by
    funext τ
    rw [Pi.mul_apply, show F τ = (⇑F) τ from rfl, hFH, Pi.mul_apply]
    ring
  rw [IsBoundedAtImInfty, heq]
  exact this

/-- The norm to level one. -/
private lemma norm_levelOne (M : ℕ) (hM : 0 < M) : ∃ k : ℤ, ∀ f : CuspForm (G0 M) 2,
    ∃ F : ModularForm L1 k,
      (∀ m : ℕ, (∀ n < m, (UpperHalfPlane.qExpansion 1 f).coeff n = 0) →
        ∀ n < m, (UpperHalfPlane.qExpansion 1 F).coeff n = 0) ∧
      (F = 0 → ∀ n, (UpperHalfPlane.qExpansion 1 f).coeff n = 0) := by
  obtain ⟨μ, γ, hγ, hF⟩ := coset M hM
  refine ⟨(2 * μ : ℕ), fun f => ?_⟩
  obtain ⟨F, hFf⟩ := hF f
  refine ⟨F, order hM γ hγ f F hFf, fun h0 n => ?_⟩
  rw [prod_eq_zero γ f (by rw [← hFf, h0]; rfl), show ⇑(0 : CuspForm _ 2) = 0 from rfl,
    UpperHalfPlane.qExpansion_zero, map_zero]

/-- Level-one Sturm bound (Mathlib's `ModularForm.sturm_bound_levelOne`). -/
private lemma sturm_levelOne (k : ℤ) (F : ModularForm L1 k)
    (hF : ∀ n : ℕ, 12 * (n : ℤ) ≤ k → (UpperHalfPlane.qExpansion 1 F).coeff n = 0) : F = 0 := by
  rcases lt_or_ge k 0 with hk | hk
  · exact (rank_zero_iff_forall_zero.mp (ModularForm.levelOne_neg_weight_rank_zero hk)) F
  apply ModularForm.sturm_bound_levelOne
  have h := PowerSeries.nat_le_order (UpperHalfPlane.qExpansion 1 F) (k.toNat / 12 + 1)
    (fun i hi => hF i (by omega))
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) h

private lemma coeff_sub {M : ℕ} (f g : CuspForm (G0 M) 2) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 ⇑(f - g)).coeff n =
      (UpperHalfPlane.qExpansion 1 f).coeff n - (UpperHalfPlane.qExpansion 1 g).coeff n := by
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos (by simp) f g, map_sub]

private lemma coeff_sum {M r : ℕ} (c : Fin r → ℂ) (f : Fin r → CuspForm (G0 M) 2) (n : ℕ)
    (s : Finset (Fin r)) :
    (UpperHalfPlane.qExpansion 1 ⇑(∑ i ∈ s, c i • f i)).coeff n =
      ∑ i ∈ s, c i * (UpperHalfPlane.qExpansion 1 (f i)).coeff n := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero,
      map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, FunLike.coe_add,
      ModularForm.qExpansion_add one_pos (by simp) (c i • f i) (∑ j ∈ s, c j • f j), map_add, ih,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (by simp) (c i) (f i),
      PowerSeries.coeff_smul, smul_eq_mul]

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro M hM _
  obtain ⟨k, hk⟩ := norm_levelOne M hM
  refine ⟨k.toNat, fun r f c g hg => ?_⟩
  have hD (n : ℕ) : (UpperHalfPlane.qExpansion 1 ⇑(g - ∑ i, c i • f i)).coeff n =
      (UpperHalfPlane.qExpansion 1 g).coeff n -
        ∑ i, c i * (UpperHalfPlane.qExpansion 1 (f i)).coeff n := by
    rw [coeff_sub, coeff_sum]
  obtain ⟨F, hF, hF0⟩ := hk (g - ∑ i, c i • f i)
  have hz := hF0 (sturm_levelOne k F fun n hn => hF (k.toNat + 1)
    (fun m hm => by rw [hD, hg m (by omega), sub_self]) n (by omega))
  intro n
  have := hz n
  rw [hD, sub_eq_zero] at this
  exact this
