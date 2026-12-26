import OMAReductions.R_mo_396196_R1

-- Credit: @GusEllerm

namespace OMA.P_mo_396196_R1_H2

open MeasureTheory Filter Topology BigOperators
open OMA.S_mo_396196 (bracket dilation Homogeneous RankConditionAtZero Reaches ball)

/-! ### Section 1: Multivariate polynomial calculus and homogeneity -/

section PolyCalc

variable {n : ℕ}

lemma pderiv_comm (i j : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add]
    by_cases h1 : k = j <;> by_cases h2 : k = i
    · subst h1 h2; simp
    · subst h1; simp [hp, h2]
    · subst h2; simp [hp, h1]
    · simp [hp, h1, h2]

lemma hasFDerivAt_mvPolynomial_eval (P : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) :
    HasFDerivAt (fun x : Fin n → ℝ => MvPolynomial.eval x P)
      (∑ i : Fin n, (MvPolynomial.eval z (MvPolynomial.pderiv i P)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.eval_C] using hasFDerivAt_const a z
  | add p q hp hq =>
    have hL : (∑ i : Fin n, (MvPolynomial.eval z (MvPolynomial.pderiv i (p + q))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) =
      (∑ i : Fin n, (MvPolynomial.eval z (MvPolynomial.pderiv i p)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) +
      (∑ i : Fin n, (MvPolynomial.eval z (MvPolynomial.pderiv i q)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := by
      ext v
      simp [map_add, add_mul, Finset.sum_add_distrib]
    rw [hL]
    simpa only [map_add] using hp.fun_add hq
  | mul_X p k hp =>
    have hx : HasFDerivAt (fun x : Fin n → ℝ => x k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt
    have hL : (∑ i : Fin n, (MvPolynomial.eval z (MvPolynomial.pderiv i (p * MvPolynomial.X k))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) =
      (MvPolynomial.eval z p) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k +
      (z k) • (∑ i : Fin n, (MvPolynomial.eval z (MvPolynomial.pderiv i p)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := by
      ext v
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
        MvPolynomial.eval_X, add_apply, smul_apply,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hsum : ∑ i : Fin n,
          (MvPolynomial.eval z (MvPolynomial.pderiv i p) * z k +
            MvPolynomial.eval z p * MvPolynomial.eval z (if k = i then 1 else 0)) * v i =
          (∑ i : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv i p) * v i) * z k +
            MvPolynomial.eval z p * v k := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            simp [hik.symm]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hsum]
      ring
    rw [hL]
    simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul hx

lemma contDiff_mvPolynomial_eval (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p k hp =>
    simpa using hp.mul (contDiff_apply ℝ ℝ k)

lemma fderiv_mvPolynomial_eval_apply (P : MvPolynomial (Fin n) ℝ) (z v : Fin n → ℝ) :
    fderiv ℝ (fun x => MvPolynomial.eval x P) z v =
      ∑ i : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv i P) * v i := by
  rw [(hasFDerivAt_mvPolynomial_eval P z).fderiv]
  simp [smul_eq_mul]

lemma dilation_eq_clm (α : Fin n → ℕ) (t : ℝ) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), ∀ z, L z = dilation α t z := by
  refine ⟨ContinuousLinearMap.pi fun i =>
    (t ^ α i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i, fun z => ?_⟩
  ext i
  simp [dilation, smul_eq_mul]

lemma hasFDerivAt_comp_dilation {f : (Fin n → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (α : Fin n → ℕ) (t : ℝ) (z : Fin n → ℝ) (v : Fin n → ℝ) :
    fderiv ℝ (fun x => f (dilation α t x)) z v =
      fderiv ℝ f (dilation α t z) (dilation α t v) := by
  obtain ⟨L, hL⟩ := dilation_eq_clm α t
  have h1 : (fun x => f (dilation α t x)) = f ∘ L := by ext x; simp [hL]
  rw [h1]
  have hd : HasFDerivAt (f ∘ L) ((fderiv ℝ f (L z)).comp L) z :=
    (hf (L z)).hasFDerivAt.comp z L.hasFDerivAt
  rw [hd.fderiv]
  simp [hL]

lemma homog_is_poly (α : Fin n → ℕ) (hα : ∀ i, 1 ≤ α i) :
    ∀ w : ℕ, ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ t : ℝ, 0 < t → ∀ z, f (dilation α t z) = t ^ w * f z) →
      ∃ P : MvPolynomial (Fin n) ℝ,
        (∀ z, f z = MvPolynomial.eval z P) ∧
        (∀ m ∈ P.support, ∑ i : Fin n, α i * m i = w) := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro f hf hhom
    by_cases hw : w = 0
    · subst hw
      refine ⟨MvPolynomial.C (f 0), ?_, ?_⟩
      · intro z
        simp only [MvPolynomial.eval_C]
        have hlim : Tendsto (fun t : ℝ => f (dilation α t z)) (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
          have hd0 : Tendsto (fun t : ℝ => dilation α t z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            rw [tendsto_pi_nhds]
            intro i
            have hp : Tendsto (fun t : ℝ => t ^ α i) (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ α i)) :=
              (continuous_pow (α i)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have h0 : (0 : ℝ) ^ α i = 0 := zero_pow (Nat.pos_iff_ne_zero.mp (hα i))
            rw [h0] at hp
            simpa [dilation] using hp.mul_const (z i)
          exact (hf.continuous.continuousAt.tendsto.comp hd0)
        have hconst : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f (dilation α t z) = f z :=
          eventually_nhdsWithin_of_forall fun t ht => by simpa using hhom t ht z
        exact tendsto_nhds_unique (hlim.congr' hconst) tendsto_const_nhds |>.symm
      · intro m hm
        have hm0 : m = 0 := by
          by_contra hne
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hm
          exact hm rfl
        simp [hm0]
    · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
      have hf0 : f 0 = 0 := by
        have h2 := hhom 2 (by positivity) 0
        have hd0 : dilation α 2 0 = 0 := by ext i; simp [dilation]
        rw [hd0] at h2
        have h2w : (2 : ℝ) ^ w - 1 ≠ 0 := by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ w := pow_le_pow_right₀ (by norm_num) hwpos
          linarith
        have hmul : ((2 : ℝ) ^ w - 1) * f 0 = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left h2w
      have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
      have hpart : ∀ l : Fin n, ∃ P : MvPolynomial (Fin n) ℝ,
          (∀ z, fderiv ℝ f z (Pi.single l 1) = MvPolynomial.eval z P) ∧
          (∀ m ∈ P.support, α l ≤ w ∧ ∑ i : Fin n, α i * m i = w - α l) := by
        intro l
        let g : (Fin n → ℝ) → ℝ := fun z => fderiv ℝ f z (Pi.single l 1)
        have htop_le : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by
          norm_cast
        have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
          (hf.fderiv_right htop_le).clm_apply contDiff_const
        have hg_scale : ∀ t : ℝ, 0 < t → ∀ z,
            t ^ α l * g (dilation α t z) = t ^ w * g z := by
          intro t ht z
          have h1 : (fun x => f (dilation α t x)) = fun x => t ^ w * f x := by
            ext x; exact hhom t ht x
          have h2 := hasFDerivAt_comp_dilation hdiff α t z (Pi.single l 1)
          rw [h1] at h2
          have h3 : fderiv ℝ (fun x => t ^ w * f x) z (Pi.single l 1) =
              t ^ w * fderiv ℝ f z (Pi.single l 1) := by
            have hd := (hdiff z).hasFDerivAt.const_mul (t ^ w)
            rw [hd.fderiv]
            simp [smul_eq_mul]
          rw [h3] at h2
          have hds : dilation α t (Pi.single l 1) = (t ^ α l) • Pi.single l 1 := by
            ext i
            by_cases hi : i = l
            · subst hi; simp [dilation]
            · simp [dilation, Pi.single_eq_of_ne hi]
          rw [hds, map_smul, smul_eq_mul] at h2
          exact h2.symm
        by_cases hle : α l ≤ w
        · have hlt : w - α l < w := Nat.sub_lt hwpos (hα l)
          have hghom : ∀ t : ℝ, 0 < t → ∀ z, g (dilation α t z) = t ^ (w - α l) * g z := by
            intro t ht z
            have hs := hg_scale t ht z
            have hpow : t ^ w = t ^ α l * t ^ (w - α l) := by
              rw [← pow_add, Nat.add_sub_of_le hle]
            rw [hpow, mul_assoc] at hs
            exact mul_left_cancel₀ (pow_ne_zero _ ht.ne') hs
          obtain ⟨P, hP1, hP2⟩ := ih (w - α l) hlt g hg_smooth hghom
          exact ⟨P, hP1, fun m hm => ⟨hle, hP2 m hm⟩⟩
        · have hgt : w < α l := Nat.lt_of_not_le hle
          refine ⟨0, ?_, by simp⟩
          intro z
          simp only [map_zero]
          have hval : ∀ t : ℝ, 0 < t → g z = t ^ (α l - w) * g (dilation α t z) := by
            intro t ht
            have hs := hg_scale t ht z
            have hpow : t ^ α l = t ^ w * t ^ (α l - w) := by
              rw [← pow_add, Nat.add_sub_of_le hgt.le]
            rw [hpow, mul_assoc] at hs
            exact (mul_left_cancel₀ (pow_ne_zero _ ht.ne') hs).symm
          have hd0 : Tendsto (fun t : ℝ => dilation α t z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            rw [tendsto_pi_nhds]
            intro i
            have hp : Tendsto (fun t : ℝ => t ^ α i) (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ α i)) :=
              (continuous_pow (α i)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            rw [zero_pow (Nat.pos_iff_ne_zero.mp (hα i))] at hp
            simpa [dilation] using hp.mul_const (z i)
          have hlim : Tendsto (fun t : ℝ => t ^ (α l - w) * g (dilation α t z))
              (𝓝[>] (0 : ℝ)) (𝓝 (0 * g 0)) := by
            have hp : Tendsto (fun t : ℝ => t ^ (α l - w)) (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ (α l - w))) :=
              (continuous_pow (α l - w)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            rw [zero_pow (by omega)] at hp
            exact hp.mul (hg_smooth.continuous.continuousAt.tendsto.comp hd0)
          rw [zero_mul] at hlim
          have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ^ (α l - w) * g (dilation α t z) = g z :=
            eventually_nhdsWithin_of_forall fun t ht => (hval t ht).symm
          exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds |>.symm
      choose P hP_eval hP_deg using hpart
      let Q : MvPolynomial (Fin n) ℝ :=
        ∑ l : Fin n, ∑ m ∈ (P l).support,
          MvPolynomial.monomial (m + Finsupp.single l (1 : ℕ))
            ((P l).coeff m / ((∑ i : Fin n, m i : ℕ) + 1 : ℝ))
      refine ⟨Q, ?_, ?_⟩
      · intro z
        have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f (t • z))
            (∑ l : Fin n, z l * fderiv ℝ f (s • z) (Pi.single l 1)) s := by
          intro s
          have h1 : HasDerivAt (fun t : ℝ => t • z) z s := by
            simpa using (hasDerivAt_id s).smul_const z
          have h2 : HasDerivAt (fun t : ℝ => f (t • z)) (fderiv ℝ f (s • z) z) s :=
            (hdiff (s • z)).hasFDerivAt.comp_hasDerivAt s h1
          have hsum_z : fderiv ℝ f (s • z) z =
              ∑ l : Fin n, z l * fderiv ℝ f (s • z) (Pi.single l 1) := by
            have hz : z = ∑ l : Fin n, z l • Pi.single l (1 : ℝ) := by
              ext i; simp [Finset.sum_apply, Pi.single_apply]
            conv_lhs => arg 2; rw [hz]
            simp [map_sum, map_smul, smul_eq_mul]
          rwa [hsum_z] at h2
        have hcont : Continuous (fun s : ℝ => ∑ l : Fin n, z l * fderiv ℝ f (s • z) (Pi.single l 1)) := by
          refine continuous_finsetSum _ fun l _ => continuous_const.mul ?_
          have htop_le : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by norm_cast
          have hg : Continuous (fun y => fderiv ℝ f y (Pi.single l 1)) :=
            ((hf.fderiv_right htop_le).clm_apply contDiff_const).continuous
          exact hg.comp (continuous_id.smul continuous_const)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hderiv s) (hcont.intervalIntegrable 0 1)
        simp only [one_smul, zero_smul, hf0, sub_zero] at hftc
        rw [← hftc]
        have hrew : (fun s : ℝ => ∑ l : Fin n, z l * fderiv ℝ f (s • z) (Pi.single l 1)) =
            fun s : ℝ => ∑ l : Fin n, ∑ m ∈ (P l).support,
              ((P l).coeff m * (∏ i : Fin n, z i ^ m i) * z l) * s ^ (∑ i : Fin n, m i) := by
          ext s
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hP_eval l (s • z), MvPolynomial.eval_eq']
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hprod : (∏ i : Fin n, (s * z i) ^ m i) =
              s ^ (∑ i : Fin n, m i) * ∏ i : Fin n, z i ^ m i := by
            simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [hprod]
          ring
        rw [hrew, intervalIntegral.integral_finsetSum]
        · simp only [Q, map_sum, MvPolynomial.eval_monomial]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [intervalIntegral.integral_const_mul, integral_pow]
            simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
            have hprod : (∏ i : Fin n, z i ^ ((m + Finsupp.single l (1 : ℕ)) i)) =
                (∏ i : Fin n, z i ^ m i) * z l := by
              have hsplit : ∀ i : Fin n, z i ^ ((m + Finsupp.single l (1 : ℕ)) i) =
                  z i ^ m i * z i ^ (Finsupp.single l (1 : ℕ) i) := fun i => by
                rw [Finsupp.add_apply, pow_add]
              simp_rw [hsplit, Finset.prod_mul_distrib]
              congr 1
              rw [Finset.prod_eq_single l]
              · simp
              · intro i _ hil; simp [Finsupp.single_eq_of_ne hil]
              · intro hl; exact (hl (Finset.mem_univ l)).elim
            rw [Finsupp.prod_fintype _ _ (fun _ => by simp), hprod]
            ring
          · intro m _
            exact (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 1
        · intro l _
          exact (continuous_finsetSum _ fun m _ =>
            continuous_const.mul (continuous_pow _)).intervalIntegrable 0 1
      · intro m hm
        have hmem := MvPolynomial.support_sum hm
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨l, _, hl⟩ := hmem
        have hmem2 := MvPolynomial.support_sum hl
        rw [Finset.mem_biUnion] at hmem2
        obtain ⟨m₀, hm₀, hm_eq⟩ := hmem2
        have hm_eq' : m = m₀ + Finsupp.single l (1 : ℕ) := by
          have := MvPolynomial.support_monomial_subset hm_eq
          simpa using this
        obtain ⟨hle, hdeg⟩ := hP_deg l m₀ hm₀
        rw [hm_eq']
        have hsum : ∑ i : Fin n, α i * ((m₀ + Finsupp.single l (1 : ℕ)) i) =
            (∑ i : Fin n, α i * m₀ i) + α l := by
          simp_rw [Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single l]
          · simp
          · intro i _ hil; simp [Finsupp.single_eq_of_ne hil]
          · intro hl; exact (hl (Finset.mem_univ l)).elim
        rw [hsum, hdeg, Nat.sub_add_cancel hle]

lemma homogeneous_coord_poly {m : ℕ} (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) (α : Fin n → ℕ)
    (hX : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) (hhom : Homogeneous X α) :
    (∀ i, 1 ≤ α i) ∧
    ∀ j : Fin m, ∀ k : Fin n, ∃ P : MvPolynomial (Fin n) ℝ,
      (∀ z, X j z k = MvPolynomial.eval z P) ∧
      (∀ d ∈ P.support, ∑ i : Fin n, α i * d i = α k - 1) := by
  obtain ⟨hmono, h0, hscale⟩ := hhom
  have hα : ∀ i : Fin n, 1 ≤ α i := by
    intro i
    let z0 : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have h0' : α z0 = 1 := h0 z0 rfl
    have hle : z0 ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le i.val)
    have := hmono hle
    omega
  refine ⟨hα, fun j k => ?_⟩
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → ℝ => X j z k) :=
    (contDiff_apply ℝ ℝ k).comp (hX j)
  have hf_hom : ∀ t : ℝ, 0 < t → ∀ z, X j (dilation α t z) k = t ^ (α k - 1) * X j z k := by
    intro t ht z
    have hproj := hscale t (fun y => y k) ht (contDiff_apply ℝ ℝ k) j z
    have hlhs : fderiv ℝ ((fun y : Fin n → ℝ => y k) ∘ dilation α t) z (X j z) =
        t ^ α k * X j z k := by
      let L : (Fin n → ℝ) →L[ℝ] ℝ :=
        (t ^ α k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k
      have heq : ((fun y : Fin n → ℝ => y k) ∘ dilation α t) = L := by
        ext y; simp [L, dilation, smul_eq_mul]
      rw [heq, ContinuousLinearMap.fderiv]
      simp [L, smul_eq_mul]
    have hrhs : fderiv ℝ (fun y : Fin n → ℝ => y k) (dilation α t z) (X j (dilation α t z)) =
        X j (dilation α t z) k := by
      have heq : (fun y : Fin n → ℝ => y k) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k := rfl
      rw [heq, ContinuousLinearMap.fderiv]
      simp
    rw [hlhs, hrhs] at hproj
    have hpow : t ^ α k = t * t ^ (α k - 1) := by
      have := hα k
      conv_lhs => rw [← Nat.sub_add_cancel this, pow_succ, mul_comm]
    rw [hpow, mul_assoc] at hproj
    exact (mul_left_cancel₀ ht.ne' hproj).symm
  exact homog_is_poly α hα (α k - 1) (fun z => X j z k) hf_smooth hf_hom

end PolyCalc

/-! ### Section 2: Polynomial flows and pullback algebra -/

section PolyFlow

variable {n : ℕ}

abbrev PolyR (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev Flow (n : ℕ) := Fin n → Polynomial (PolyR n)

noncomputable def evalPolyR (p : Polynomial (PolyR n)) (s : ℝ) (z : Fin n → ℝ) : ℝ :=
  p.eval₂ (MvPolynomial.eval z) s

noncomputable def evalFlow (Φ : Flow n) (s : ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun k => evalPolyR (Φ k) s z

lemma evalPolyR_C (P : PolyR n) (s : ℝ) (z : Fin n → ℝ) :
    evalPolyR (Polynomial.C P) s z = MvPolynomial.eval z P := by
  simp [evalPolyR]

lemma evalPolyR_X (s : ℝ) (z : Fin n → ℝ) :
    evalPolyR (Polynomial.X : Polynomial (PolyR n)) s z = s := by
  simp [evalPolyR]

lemma evalPolyR_add (p q : Polynomial (PolyR n)) (s : ℝ) (z : Fin n → ℝ) :
    evalPolyR (p + q) s z = evalPolyR p s z + evalPolyR q s z := by
  simp [evalPolyR, Polynomial.eval₂_add]

lemma evalPolyR_mul (p q : Polynomial (PolyR n)) (s : ℝ) (z : Fin n → ℝ) :
    evalPolyR (p * q) s z = evalPolyR p s z * evalPolyR q s z := by
  simp [evalPolyR, Polynomial.eval₂_mul]

lemma evalPolyR_pow (p : Polynomial (PolyR n)) (k : ℕ) (s : ℝ) (z : Fin n → ℝ) :
    evalPolyR (p ^ k) s z = evalPolyR p s z ^ k := by
  simp [evalPolyR, Polynomial.eval₂_pow]

lemma evalPolyR_zero (p : Polynomial (PolyR n)) (z : Fin n → ℝ) :
    evalPolyR p 0 z = MvPolynomial.eval z (p.coeff 0) := by
  simp [evalPolyR, Polynomial.eval₂_at_zero]

lemma evalPolyR_sum {ι : Type*} (S : Finset ι) (f : ι → Polynomial (PolyR n))
    (s : ℝ) (z : Fin n → ℝ) :
    evalPolyR (∑ i ∈ S, f i) s z = ∑ i ∈ S, evalPolyR (f i) s z := by
  simp [evalPolyR, Polynomial.eval₂_finsetSum]

lemma evalPolyR_monomial (d : ℕ) (P : PolyR n) (s : ℝ) (z : Fin n → ℝ) :
    evalPolyR (Polynomial.monomial d P) s z = MvPolynomial.eval z P * s ^ d := by
  simp [evalPolyR, Polynomial.eval₂_monomial]

lemma evalPolyR_eq_sum (p : Polynomial (PolyR n)) (s : ℝ) (z : Fin n → ℝ) :
    evalPolyR p s z = ∑ d ∈ p.support, MvPolynomial.eval z (p.coeff d) * s ^ d := by
  simp [evalPolyR, Polynomial.eval₂_eq_sum, Polynomial.sum_def]

lemma contDiff_evalPolyR (p : Polynomial (PolyR n)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × (Fin n → ℝ) => evalPolyR p x.1 x.2) := by
  have heq : (fun x : ℝ × (Fin n → ℝ) => evalPolyR p x.1 x.2) =
      fun x => ∑ d ∈ p.support, MvPolynomial.eval x.2 (p.coeff d) * x.1 ^ d := by
    ext x; exact evalPolyR_eq_sum p x.1 x.2
  rw [heq]
  exact ContDiff.sum fun d _ =>
    ((contDiff_mvPolynomial_eval (p.coeff d)).comp contDiff_snd).mul
      (contDiff_fst.pow d)

lemma contDiff_evalFlow (Φ : Flow n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × (Fin n → ℝ) => evalFlow Φ x.1 x.2) :=
  contDiff_pi.mpr fun k => contDiff_evalPolyR (Φ k)

lemma poly_ext {p q : Polynomial (PolyR n)}
    (h : ∀ s z, evalPolyR p s z = evalPolyR q s z) : p = q := by
  refine Polynomial.ext fun d => ?_
  refine MvPolynomial.funext fun z => ?_
  have hp : p.map (MvPolynomial.eval z) = q.map (MvPolynomial.eval z) := by
    refine Polynomial.funext (R := ℝ) fun s => ?_
    simpa [evalPolyR, Polynomial.eval_map] using h s z
  have := congr_arg (fun r : Polynomial ℝ => r.coeff d) hp
  simpa using this

noncomputable def idFlow : Flow n := fun k => Polynomial.C (MvPolynomial.X k)

lemma evalFlow_idFlow (s : ℝ) (z : Fin n → ℝ) : evalFlow idFlow s z = z := by
  ext k; simp [evalFlow, idFlow, evalPolyR_C]

noncomputable def pull (Φ : Flow n) : Polynomial (PolyR n) →+* Polynomial (PolyR n) :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval Φ).toRingHom Polynomial.X

lemma pull_C (Φ : Flow n) (P : PolyR n) :
    pull Φ (Polynomial.C P) = MvPolynomial.aeval Φ P := by
  simp [pull]

lemma pull_X (Φ : Flow n) :
    pull Φ Polynomial.X = Polynomial.X := by
  simp [pull]

lemma evalPolyR_aeval (Φ : Flow n) (P : PolyR n) (s : ℝ) (z : Fin n → ℝ) :
    evalPolyR (MvPolynomial.aeval Φ P) s z = MvPolynomial.eval (evalFlow Φ s z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalPolyR_C]
  | add p q hp hq => simp [map_add, evalPolyR_add, hp, hq]
  | mul_X p k hp => simp [map_mul, evalPolyR_mul, hp, evalFlow]

lemma evalPolyR_pull (Φ : Flow n) (Q : Polynomial (PolyR n)) (s : ℝ) (z : Fin n → ℝ) :
    evalPolyR (pull Φ Q) s z = evalPolyR Q s (evalFlow Φ s z) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, evalPolyR_add, hp, hq]
  | monomial d P =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, pull_C, pull_X,
      evalPolyR_mul, evalPolyR_pow, evalPolyR_X, evalPolyR_aeval,
      evalPolyR_mul, evalPolyR_C, evalPolyR_pow, evalPolyR_X]

noncomputable def compFlow (Ψ Φ : Flow n) : Flow n := fun k => pull Φ (Ψ k)

lemma evalFlow_compFlow (Ψ Φ : Flow n) (s : ℝ) (z : Fin n → ℝ) :
    evalFlow (compFlow Ψ Φ) s z = evalFlow Ψ s (evalFlow Φ s z) := by
  ext k; exact evalPolyR_pull Φ (Ψ k) s z

lemma pull_compFlow (Ψ Φ : Flow n) (Q : Polynomial (PolyR n)) :
    pull (compFlow Ψ Φ) Q = pull Φ (pull Ψ Q) := by
  refine poly_ext fun s z => ?_
  rw [evalPolyR_pull, evalPolyR_pull, evalPolyR_pull, evalFlow_compFlow]

lemma pull_idFlow (Q : Polynomial (PolyR n)) : pull idFlow Q = Q := by
  refine poly_ext fun s z => ?_
  rw [evalPolyR_pull, evalFlow_idFlow]

noncomputable def negFlow (Φ : Flow n) : Flow n :=
  fun k => (Φ k).comp (-Polynomial.X)

lemma evalFlow_negFlow (Φ : Flow n) (s : ℝ) (z : Fin n → ℝ) :
    evalFlow (negFlow Φ) s z = evalFlow Φ (-s) z := by
  ext k
  simp only [evalFlow, negFlow, evalPolyR]
  rw [Polynomial.eval₂_comp]
  simp [Polynomial.eval₂_neg, Polynomial.eval₂_X]

/-! Formal integral in `s` and explicit polynomial flow for triangular vector fields -/

noncomputable def polyInt (p : Polynomial (PolyR n)) : Polynomial (PolyR n) :=
  ∑ d ∈ p.support, Polynomial.monomial (d + 1) (MvPolynomial.C ((d + 1 : ℝ)⁻¹) * p.coeff d)

lemma evalPolyR_polyInt_zero (p : Polynomial (PolyR n)) (z : Fin n → ℝ) :
    evalPolyR (polyInt p) 0 z = 0 := by
  simp only [polyInt, evalPolyR_sum, evalPolyR_monomial]
  refine Finset.sum_eq_zero fun d _ => ?_
  simp

lemma hasDerivAt_evalPolyR_polyInt (p : Polynomial (PolyR n)) (s : ℝ) (z : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => evalPolyR (polyInt p) t z) (evalPolyR p s z) s := by
  have heq : (fun t : ℝ => evalPolyR (polyInt p) t z) =
      fun t => ∑ d ∈ p.support, ((d + 1 : ℝ)⁻¹ * MvPolynomial.eval z (p.coeff d)) * t ^ (d + 1) := by
    ext t
    simp only [polyInt, evalPolyR_sum, evalPolyR_monomial, map_mul, MvPolynomial.eval_C]
  rw [heq, evalPolyR_eq_sum]
  have hd : HasDerivAt
      (fun t : ℝ => ∑ d ∈ p.support,
        ((d + 1 : ℝ)⁻¹ * MvPolynomial.eval z (p.coeff d)) * t ^ (d + 1))
      (∑ d ∈ p.support, ((d + 1 : ℝ)⁻¹ * MvPolynomial.eval z (p.coeff d)) *
        (((d + 1 : ℕ) : ℝ) * s ^ d)) s := by
    refine HasDerivAt.fun_sum fun d _ => ?_
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (d + 1) s).const_mul
      ((d + 1 : ℝ)⁻¹ * MvPolynomial.eval z (p.coeff d))
  convert hd using 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have hne : (d + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hne]

lemma polyInt_expansion (p : Polynomial (PolyR n)) :
    ∃ R : Polynomial (PolyR n),
      polyInt p = Polynomial.X * Polynomial.C (p.coeff 0) + Polynomial.X ^ 2 * R := by
  refine ⟨∑ d ∈ p.support.erase 0,
    Polynomial.monomial (d - 1) (MvPolynomial.C ((d + 1 : ℝ)⁻¹) * p.coeff d), ?_⟩
  refine Polynomial.ext fun k => ?_
  simp only [polyInt, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_add]
  cases k with
  | zero =>
    simp
  | succ k =>
    cases k with
    | zero =>
      have hX2 : (Polynomial.X ^ 2 * ∑ d ∈ p.support.erase 0,
          Polynomial.monomial (d - 1) (MvPolynomial.C ((d + 1 : ℝ)⁻¹) * p.coeff d)).coeff 1 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp
      rw [hX2, add_zero, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
      by_cases h0 : (0 : ℕ) ∈ p.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro d _ hd0; simp [hd0]
        · intro h; exact (h h0).elim
      · rw [Polynomial.notMem_support_iff.mp h0]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
        simp [hd0]
    | succ k =>
      have hX1 : (Polynomial.X * Polynomial.C (p.coeff 0)).coeff (k + 1 + 1) = 0 := by
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_C]
        simp
      rw [hX1, zero_add, Polynomial.coeff_X_pow_mul, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial]
      have hne0 : (k + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero k
      by_cases hk : k + 1 ∈ p.support
      · rw [Finset.sum_eq_single (k + 1)]
        · rw [Finset.sum_eq_single (k + 1)]
          · simp
          · intro d hd hdk
            have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
            have : d - 1 ≠ k := by omega
            simp [this]
          · intro hnot
            exact (hnot (Finset.mem_erase.mpr ⟨hne0, hk⟩)).elim
        · intro d _ hdk
          simp [hdk]
        · intro hnot; exact (hnot hk).elim
      · have hL0 : ∑ x ∈ p.support,
            (if x + 1 = k + 1 + 1 then MvPolynomial.C (((x : ℝ) + 1)⁻¹) * p.coeff x else 0) = 0 := by
          refine Finset.sum_eq_zero fun d hd => ?_
          have hdk : d ≠ k + 1 := fun h => hk (h ▸ hd)
          simp [hdk]
        have hR0 : ∑ x ∈ p.support.erase 0,
            (if x - 1 = k then MvPolynomial.C (((x : ℝ) + 1)⁻¹) * p.coeff x else 0) = 0 := by
          refine Finset.sum_eq_zero fun d hd => ?_
          have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
          have hdk : d ≠ k + 1 := fun h => hk (h ▸ (Finset.mem_erase.mp hd).2)
          have : d - 1 ≠ k := by omega
          simp [this]
        rw [hL0, hR0]

/-- Recursive construction of the explicit polynomial flow of a strictly lower-triangular
    polynomial vector field `XP`. -/
noncomputable def flowPolyAux (XP : Fin n → PolyR n) (α : Fin n → ℕ) : ℕ → Flow n
  | 0 => fun _ => 0
  | w + 1 => fun k =>
      if α k ≤ w then flowPolyAux XP α w k
      else if α k = w + 1 then
        Polynomial.C (MvPolynomial.X k) + polyInt (MvPolynomial.aeval (flowPolyAux XP α w) (XP k))
      else 0

lemma flowPolyAux_eq_of_le (XP : Fin n → PolyR n) (α : Fin n → ℕ) {w₁ w₂ : ℕ}
    (hw : w₁ ≤ w₂) {k : Fin n} (hk : α k ≤ w₁) :
    flowPolyAux XP α w₂ k = flowPolyAux XP α w₁ k := by
  induction w₂ with
  | zero =>
    have : w₁ = 0 := Nat.le_zero.mp hw
    subst this; rfl
  | succ w₂ ih =>
    by_cases h : w₁ = w₂ + 1
    · subst h; rfl
    · have hle : w₁ ≤ w₂ := by omega
      have hk2 : α k ≤ w₂ := le_trans hk hle
      simp only [flowPolyAux, hk2, ↓reduceIte]
      exact ih hle

lemma aeval_eq_of_support_lt {P : PolyR n} {Φ Ψ : Flow n}
    (h : ∀ m ∈ P.support, ∀ i : Fin n, m i ≠ 0 → Φ i = Ψ i) :
    MvPolynomial.aeval Φ P = MvPolynomial.aeval Ψ P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [MvPolynomial.aeval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp)]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hmi : m i = 0
  · simp [hmi]
  · rw [h m hm i hmi]

lemma flowPolyAux_eq_step (XP : Fin n → PolyR n) (α : Fin n → ℕ)
    (hα : ∀ i, 1 ≤ α i)
    (hdeg : ∀ k : Fin n, ∀ m ∈ (XP k).support, ∑ i : Fin n, α i * m i = α k - 1)
    {M : ℕ} (hM : ∀ k : Fin n, α k ≤ M) (k : Fin n) :
    flowPolyAux XP α M k =
      Polynomial.C (MvPolynomial.X k) + polyInt (MvPolynomial.aeval (flowPolyAux XP α M) (XP k)) := by
  have hkpos : 1 ≤ α k := hα k
  have h1 : flowPolyAux XP α M k = flowPolyAux XP α (α k) k :=
    flowPolyAux_eq_of_le XP α (hM k) (le_refl _)
  rw [h1]
  obtain ⟨w, hw⟩ : ∃ w, α k = w + 1 := ⟨α k - 1, (Nat.sub_add_cancel hkpos).symm⟩
  have hstep : flowPolyAux XP α (w + 1) k =
      Polynomial.C (MvPolynomial.X k) + polyInt (MvPolynomial.aeval (flowPolyAux XP α w) (XP k)) := by
    simp [flowPolyAux, hw]
  rw [hw, hstep]
  congr 2
  refine aeval_eq_of_support_lt fun m hm i hmi => ?_
  have hsum := hdeg k m hm
  have hi_le : α i * m i ≤ ∑ l : Fin n, α l * m l :=
    Finset.single_le_sum (f := fun l : Fin n => α l * m l) (fun l _ => Nat.zero_le _) (Finset.mem_univ i)
  have hmi1 : 1 ≤ m i := Nat.pos_of_ne_zero hmi
  have hai : α i ≤ w := by
    have : α i ≤ α i * m i := Nat.le_mul_of_pos_right _ hmi1
    omega
  exact (flowPolyAux_eq_of_le XP α (by have := hM k; omega) hai).symm

lemma flowPoly_properties (XP : Fin n → PolyR n) (α : Fin n → ℕ)
    (hα : ∀ i, 1 ≤ α i)
    (hdeg : ∀ k : Fin n, ∀ m ∈ (XP k).support, ∑ i : Fin n, α i * m i = α k - 1) :
    let Φ : Flow n := flowPolyAux XP α (∑ k : Fin n, α k)
    (∀ z, evalFlow Φ 0 z = z) ∧
    (∀ s z k, HasDerivAt (fun t => evalFlow Φ t z k)
      (MvPolynomial.eval (evalFlow Φ s z) (XP k)) s) ∧
    (∀ s t z, evalFlow Φ s (evalFlow Φ t z) = evalFlow Φ (s + t) z) ∧
    (compFlow (negFlow Φ) Φ = idFlow ∧ compFlow Φ (negFlow Φ) = idFlow) ∧
    (∀ k, ∃ R : Polynomial (PolyR n),
      Φ k = Polynomial.C (MvPolynomial.X k) + Polynomial.X * Polynomial.C (XP k) +
        Polynomial.X ^ 2 * R) := by
  intro Φ
  have hM : ∀ k : Fin n, α k ≤ ∑ l : Fin n, α l := fun k =>
    Finset.single_le_sum (fun l _ => Nat.zero_le _) (Finset.mem_univ k)
  have hstep : ∀ k : Fin n,
      Φ k = Polynomial.C (MvPolynomial.X k) + polyInt (MvPolynomial.aeval Φ (XP k)) :=
    flowPolyAux_eq_step XP α hα hdeg hM
  have h0 : ∀ z, evalFlow Φ 0 z = z := by
    intro z; ext k
    simp only [evalFlow, hstep k, evalPolyR_add, evalPolyR_C, MvPolynomial.eval_X,
      evalPolyR_polyInt_zero, add_zero]
  have hderiv : ∀ s z k, HasDerivAt (fun t => evalFlow Φ t z k)
      (MvPolynomial.eval (evalFlow Φ s z) (XP k)) s := by
    intro s z k
    have heq : (fun t => evalFlow Φ t z k) =
        fun t => z k + evalPolyR (polyInt (MvPolynomial.aeval Φ (XP k))) t z := by
      ext t
      simp only [evalFlow, hstep k, evalPolyR_add, evalPolyR_C, MvPolynomial.eval_X]
    rw [heq]
    have hd := (hasDerivAt_evalPolyR_polyInt (MvPolynomial.aeval Φ (XP k)) s z).const_add (z k)
    rwa [evalPolyR_aeval] at hd
  have hgroup : ∀ s t z, evalFlow Φ s (evalFlow Φ t z) = evalFlow Φ (s + t) z := by
    have hcoord : ∀ w : ℕ, ∀ k : Fin n, α k ≤ w → ∀ s t z,
        evalFlow Φ s (evalFlow Φ t z) k = evalFlow Φ (s + t) z k := by
      intro w
      induction w with
      | zero =>
        intro k hk
        have := hα k; omega
      | succ w ih =>
        intro k hk s t z
        let f : ℝ → ℝ := fun u => evalFlow Φ u (evalFlow Φ t z) k - evalFlow Φ (u + t) z k
        have hf0 : f 0 = 0 := by simp [f, h0]
        have hf_hasDeriv : ∀ u : ℝ, HasDerivAt f 0 u := by
          intro u
          have hd1 := hderiv u (evalFlow Φ t z) k
          have hd2 : HasDerivAt (fun r => evalFlow Φ (r + t) z k)
              (MvPolynomial.eval (evalFlow Φ (u + t) z) (XP k)) u :=
            (hderiv (u + t) z k).comp_add_const u t
          have hsub := hd1.fun_sub hd2
          have heq_eval : MvPolynomial.eval (evalFlow Φ u (evalFlow Φ t z)) (XP k) =
              MvPolynomial.eval (evalFlow Φ (u + t) z) (XP k) := by
            rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
            refine Finset.sum_congr rfl fun m hm => ?_
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            by_cases hmi : m i = 0
            · simp [hmi]
            · have hsum := hdeg k m hm
              have hi_le : α i * m i ≤ ∑ l : Fin n, α l * m l :=
                Finset.single_le_sum (f := fun l : Fin n => α l * m l) (fun l _ => Nat.zero_le _) (Finset.mem_univ i)
              have hai : α i ≤ w := by
                have : α i ≤ α i * m i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hmi)
                omega
              rw [ih i hai u t z]
          rw [heq_eval, sub_self] at hsub
          exact hsub
        have hconst : f s = f 0 := is_const_of_deriv_eq_zero
          (fun u => (hf_hasDeriv u).differentiableAt)
          (fun u => (hf_hasDeriv u).deriv) s 0
        linarith [hconst, hf0]
    intro s t z
    ext k
    exact hcoord (α k) k (le_refl _) s t z
  have hinv : compFlow (negFlow Φ) Φ = idFlow ∧ compFlow Φ (negFlow Φ) = idFlow := by
    constructor <;> funext k <;> refine poly_ext fun s z => ?_
    · change evalFlow (compFlow (negFlow Φ) Φ) s z k = evalFlow idFlow s z k
      rw [evalFlow_compFlow, evalFlow_negFlow, hgroup, neg_add_cancel, h0, evalFlow_idFlow]
    · change evalFlow (compFlow Φ (negFlow Φ)) s z k = evalFlow idFlow s z k
      rw [evalFlow_compFlow, evalFlow_negFlow, hgroup, add_neg_cancel, h0, evalFlow_idFlow]
  have hexp : ∀ k, ∃ R : Polynomial (PolyR n),
      Φ k = Polynomial.C (MvPolynomial.X k) + Polynomial.X * Polynomial.C (XP k) +
        Polynomial.X ^ 2 * R := by
    intro k
    obtain ⟨R, hR⟩ := polyInt_expansion (MvPolynomial.aeval Φ (XP k))
    have hc0 : (MvPolynomial.aeval Φ (XP k)).coeff 0 = XP k := by
      refine MvPolynomial.funext fun z => ?_
      rw [← evalPolyR_zero, evalPolyR_aeval, h0]
    refine ⟨R, ?_⟩
    rw [hstep k, hR, hc0, add_assoc]
  exact ⟨h0, hderiv, hgroup, hinv, hexp⟩

/-! ### Section 3: Derivations and the Algebraic Commutator Theorem -/

noncomputable def derivOp (U : Fin n → PolyR n) (P : PolyR n) : PolyR n :=
  ∑ i : Fin n, U i * MvPolynomial.pderiv i P

lemma derivOp_add (U : Fin n → PolyR n) (P Q : PolyR n) :
    derivOp U (P + Q) = derivOp U P + derivOp U Q := by
  simp [derivOp, map_add, mul_add, Finset.sum_add_distrib]

lemma derivOp_C (U : Fin n → PolyR n) (a : ℝ) :
    derivOp U (MvPolynomial.C a) = 0 := by
  simp [derivOp]

lemma derivOp_X (U : Fin n → PolyR n) (k : Fin n) :
    derivOp U (MvPolynomial.X k) = U k := by
  simp only [derivOp, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [hik.symm]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

lemma derivOp_mul (U : Fin n → PolyR n) (P Q : PolyR n) :
    derivOp U (P * Q) = derivOp U P * Q + P * derivOp U Q := by
  simp only [derivOp, MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

noncomputable def polyBracket (U V : Fin n → PolyR n) : Fin n → PolyR n :=
  fun k => derivOp U (V k) - derivOp V (U k)

lemma derivOp_comm (U V : Fin n → PolyR n) (P : PolyR n) :
    derivOp U (derivOp V P) - derivOp V (derivOp U P) = derivOp (polyBracket U V) P := by
  simp only [derivOp, polyBracket, map_sum, MvPolynomial.pderiv_mul, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, U i * (V j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P))) =
      ∑ i : Fin n, ∑ j : Fin n, V i * (U j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv_comm j i P]
    ring
  rw [hswap]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, U i * (MvPolynomial.pderiv i (V j) * MvPolynomial.pderiv j P)) =
      ∑ j : Fin n, (∑ i : Fin n, U i * MvPolynomial.pderiv i (V j)) * MvPolynomial.pderiv j P := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n, V i * (MvPolynomial.pderiv i (U j) * MvPolynomial.pderiv j P)) =
      ∑ j : Fin n, (∑ i : Fin n, V i * MvPolynomial.pderiv i (U j)) * MvPolynomial.pderiv j P := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [← h1, ← h2]
  ring

lemma eval_polyBracket (U V : Fin n → PolyR n) (z : Fin n → ℝ) (k : Fin n) :
    MvPolynomial.eval z (polyBracket U V k) =
      bracket (fun y i => MvPolynomial.eval y (U i))
        (fun y i => MvPolynomial.eval y (V i)) z k := by
  simp only [polyBracket, derivOp, bracket, Pi.sub_apply, map_sub, map_sum, map_mul]
  have hfderiv : ∀ W : Fin n → PolyR n, ∀ v : Fin n → ℝ,
      fderiv ℝ (fun y i => MvPolynomial.eval y (W i)) z v k =
        ∑ i : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv i (W k)) * v i := by
    intro W v
    have hcomp : HasFDerivAt (fun y => MvPolynomial.eval y (W k))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).comp
          (fderiv ℝ (fun y i => MvPolynomial.eval y (W i)) z)) z := by
      have hd : DifferentiableAt ℝ (fun y i => MvPolynomial.eval y (W i)) z :=
        differentiableAt_pi.mpr fun i => (hasFDerivAt_mvPolynomial_eval (W i) z).differentiableAt
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt.comp z
        hd.hasFDerivAt
    have heq := hcomp.fderiv
    have := congr_arg (fun L => L v) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at this
    rw [← this, fderiv_mvPolynomial_eval_apply]
  rw [hfderiv V, hfderiv U]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

noncomputable def derivPoly (U : Fin n → PolyR n) (Q : Polynomial (PolyR n)) :
    Polynomial (PolyR n) :=
  ∑ d ∈ Q.support, Polynomial.monomial d (derivOp U (Q.coeff d))

lemma coeff_derivPoly (U : Fin n → PolyR n) (Q : Polynomial (PolyR n)) (d : ℕ) :
    (derivPoly U Q).coeff d = derivOp U (Q.coeff d) := by
  simp only [derivPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hd : d ∈ Q.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro k _ hkd; simp [hkd]
    · intro h; exact (h hd).elim
  · rw [Polynomial.notMem_support_iff.mp hd]
    have h0 : derivOp U 0 = 0 := by simp [derivOp]
    rw [h0]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkd : k ≠ d := fun h => hd (h ▸ hk)
    simp [hkd]

lemma derivPoly_add (U : Fin n → PolyR n) (P Q : Polynomial (PolyR n)) :
    derivPoly U (P + Q) = derivPoly U P + derivPoly U Q := by
  refine Polynomial.ext fun d => ?_
  simp [coeff_derivPoly, derivOp_add]

lemma derivPoly_C (U : Fin n → PolyR n) (P : PolyR n) :
    derivPoly U (Polynomial.C P) = Polynomial.C (derivOp U P) := by
  refine Polynomial.ext fun d => ?_
  rw [coeff_derivPoly]
  cases d with
  | zero => simp
  | succ d => simp [derivOp]

lemma derivPoly_X_mul (U : Fin n → PolyR n) (Q : Polynomial (PolyR n)) :
    derivPoly U (Polynomial.X * Q) = Polynomial.X * derivPoly U Q := by
  refine Polynomial.ext fun d => ?_
  rw [coeff_derivPoly]
  cases d with
  | zero => simp [derivOp]
  | succ d => simp [coeff_derivPoly]

lemma derivPoly_X_pow_mul (U : Fin n → PolyR n) (k : ℕ) (Q : Polynomial (PolyR n)) :
    derivPoly U (Polynomial.X ^ k * Q) = Polynomial.X ^ k * derivPoly U Q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, derivPoly_X_mul, ih, ← mul_assoc]

lemma derivPoly_comm (U V : Fin n → PolyR n) (Q : Polynomial (PolyR n)) :
    derivPoly U (derivPoly V Q) - derivPoly V (derivPoly U Q) =
      derivPoly (polyBracket U V) Q := by
  refine Polynomial.ext fun d => ?_
  simp [coeff_derivPoly, derivOp_comm]

def HasLeading (Φ : Flow n) (d : ℕ) (U : Fin n → PolyR n) : Prop :=
  ∀ Q : Polynomial (PolyR n), ∃ R : Polynomial (PolyR n),
    pull Φ Q = Q + Polynomial.X ^ d * derivPoly U Q + Polynomial.X ^ (d + 1) * R

lemma hasLeading_of_order_one (Φ : Flow n) (U : Fin n → PolyR n)
    (h : ∀ k, ∃ R : Polynomial (PolyR n),
      Φ k = Polynomial.C (MvPolynomial.X k) + Polynomial.X * Polynomial.C (U k) +
        Polynomial.X ^ 2 * R) :
    HasLeading Φ 1 U := by
  have hC : ∀ P : PolyR n, ∃ R : Polynomial (PolyR n),
      pull Φ (Polynomial.C P) = Polynomial.C P + Polynomial.X * Polynomial.C (derivOp U P) +
        Polynomial.X ^ 2 * R := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, ?_⟩
      simp [pull_C, derivOp_C]
    | add p q hp hq =>
      obtain ⟨Rp, hRp⟩ := hp
      obtain ⟨Rq, hRq⟩ := hq
      refine ⟨Rp + Rq, ?_⟩
      simp only [map_add, hRp, hRq, derivOp_add]
      ring
    | mul_X p k hp =>
      obtain ⟨Rp, hRp⟩ := hp
      obtain ⟨Rk, hRk⟩ := h k
      refine ⟨Polynomial.C (derivOp U p) * Polynomial.C (U k) +
          Polynomial.C p * Rk + Polynomial.X * Polynomial.C (derivOp U p) * Rk +
          Rp * Polynomial.C (MvPolynomial.X k) + Polynomial.X * Rp * Polynomial.C (U k) +
          Polynomial.X ^ 2 * Rp * Rk, ?_⟩
      have hXk : pull Φ (Polynomial.C (MvPolynomial.X k)) = Φ k := by simp [pull_C]
      rw [map_mul, map_mul, hRp, hXk, hRk, derivOp_mul, derivOp_X]
      simp only [map_add, map_mul]
      ring
  intro Q
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Rp, hRp⟩ := hp
    obtain ⟨Rq, hRq⟩ := hq
    refine ⟨Rp + Rq, ?_⟩
    rw [map_add, hRp, hRq, derivPoly_add]
    ring
  | monomial d P =>
    obtain ⟨R, hR⟩ := hC P
    refine ⟨Polynomial.X ^ d * R, ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, pull_X, hR,
      mul_comm (Polynomial.C P) (Polynomial.X ^ d), derivPoly_X_pow_mul, derivPoly_C]
    ring

lemma hasLeading_comm {Fpos Fneg Gpos Gneg : Flow n} {p q : ℕ} {U V : Fin n → PolyR n}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hF : HasLeading Fpos p U) (hG : HasLeading Gpos q V)
    (hFinv1 : compFlow Fneg Fpos = idFlow) (_hFinv2 : compFlow Fpos Fneg = idFlow)
    (hGinv1 : compFlow Gneg Gpos = idFlow) (_hGinv2 : compFlow Gpos Gneg = idFlow) :
    HasLeading (compFlow Gneg (compFlow Fneg (compFlow Gpos Fpos))) (p + q) (polyBracket U V) := by
  let a := pull Fpos
  let ai := pull Fneg
  let b := pull Gpos
  let bi := pull Gneg
  let sX : Polynomial (PolyR n) := Polynomial.X
  have hai : ∀ Q, a (ai Q) = Q := fun Q => by
    change pull Fpos (pull Fneg Q) = Q
    rw [← pull_compFlow, hFinv1, pull_idFlow]
  have hbi : ∀ Q, b (bi Q) = Q := fun Q => by
    change pull Gpos (pull Gneg Q) = Q
    rw [← pull_compFlow, hGinv1, pull_idFlow]
  have ha_sub : ∀ Q, ∃ S, ai Q = Q + sX * S := by
    intro Q
    obtain ⟨R, hR⟩ := hF (ai Q)
    rw [hai Q] at hR
    refine ⟨-(sX ^ (p - 1) * derivPoly U (ai Q) + sX ^ p * R), ?_⟩
    have hpow : sX ^ p = sX * sX ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ, mul_comm]
    have hpow2 : sX ^ (p + 1) = sX * sX ^ p := by
      rw [pow_succ, mul_comm]
    change Q = ai Q + sX ^ p * derivPoly U (ai Q) + sX ^ (p + 1) * R at hR
    rw [hpow, hpow2] at hR
    linear_combination -hR
  have hb_sub : ∀ Q, ∃ S, bi Q = Q + sX * S := by
    intro Q
    obtain ⟨R, hR⟩ := hG (bi Q)
    rw [hbi Q] at hR
    refine ⟨-(sX ^ (q - 1) * derivPoly V (bi Q) + sX ^ q * R), ?_⟩
    have hpow : sX ^ q = sX * sX ^ (q - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
    have hpow2 : sX ^ (q + 1) = sX * sX ^ q := by
      rw [pow_succ, mul_comm]
    change Q = bi Q + sX ^ q * derivPoly V (bi Q) + sX ^ (q + 1) * R at hR
    rw [hpow, hpow2] at hR
    linear_combination -hR
  intro Q
  let Q' := ai (bi Q)
  have hbaQ' : b (a Q') = Q := by simp [Q', hai, hbi]
  have hpullH : pull (compFlow Gneg (compFlow Fneg (compFlow Gpos Fpos))) Q = a (b Q') := by
    simp only [pull_compFlow, a, ai, b, bi, Q']
  obtain ⟨rB1, hrB1⟩ := hG Q'
  obtain ⟨rA2, hrA2⟩ := hF (derivPoly V Q')
  obtain ⟨rA3, hrA3⟩ := hF rB1
  have hab : a (b Q') = a Q' + sX ^ q * derivPoly V Q' +
      sX ^ (p + q) * derivPoly U (derivPoly V Q') + sX ^ (q + 1) * rB1 +
      sX ^ (p + q + 1) * (rA2 + derivPoly U rB1 + sX * rA3) := by
    have h1 : a (b Q') = a Q' + sX ^ q * a (derivPoly V Q') + sX ^ (q + 1) * a rB1 := by
      rw [hrB1, map_add, map_add, map_mul, map_mul, map_pow, map_pow, pull_X]
    rw [h1, hrA2, hrA3]
    have hpq1 : sX ^ q * sX ^ p = sX ^ (p + q) := by rw [← pow_add, add_comm]
    have hpq2 : sX ^ q * sX ^ (p + 1) = sX ^ (p + q + 1) := by rw [← pow_add]; congr 1; omega
    have hpq3 : sX ^ (q + 1) * sX ^ p = sX ^ (p + q + 1) := by rw [← pow_add]; congr 1; omega
    have hpq4 : sX ^ (q + 1) * sX ^ (p + 1) = sX ^ (p + q + 1) * sX := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    calc a Q' + sX ^ q * (derivPoly V Q' + sX ^ p * derivPoly U (derivPoly V Q') +
            sX ^ (p + 1) * rA2) +
          sX ^ (q + 1) * (rB1 + sX ^ p * derivPoly U rB1 + sX ^ (p + 1) * rA3)
        = a Q' + sX ^ q * derivPoly V Q' +
          (sX ^ q * sX ^ p) * derivPoly U (derivPoly V Q') +
          (sX ^ q * sX ^ (p + 1)) * rA2 + sX ^ (q + 1) * rB1 +
          (sX ^ (q + 1) * sX ^ p) * derivPoly U rB1 +
          (sX ^ (q + 1) * sX ^ (p + 1)) * rA3 := by ring
      _ = _ := by rw [hpq1, hpq2, hpq3, hpq4]; ring
  obtain ⟨rA1, hrA1⟩ := hF Q'
  obtain ⟨rB2, hrB2⟩ := hG (derivPoly U Q')
  obtain ⟨rB3, hrB3⟩ := hG rA1
  have hba : b (a Q') = b Q' + sX ^ p * derivPoly U Q' +
      sX ^ (p + q) * derivPoly V (derivPoly U Q') + sX ^ (p + 1) * rA1 +
      sX ^ (p + q + 1) * (rB2 + derivPoly V rA1 + sX * rB3) := by
    have h1 : b (a Q') = b Q' + sX ^ p * b (derivPoly U Q') + sX ^ (p + 1) * b rA1 := by
      rw [hrA1, map_add, map_add, map_mul, map_mul, map_pow, map_pow, pull_X]
    rw [h1, hrB2, hrB3]
    have hpq1 : sX ^ p * sX ^ q = sX ^ (p + q) := by rw [← pow_add]
    have hpq2 : sX ^ p * sX ^ (q + 1) = sX ^ (p + q + 1) := by rw [← pow_add, add_assoc]
    have hpq3 : sX ^ (p + 1) * sX ^ q = sX ^ (p + q + 1) := by rw [← pow_add]; congr 1; omega
    have hpq4 : sX ^ (p + 1) * sX ^ (q + 1) = sX ^ (p + q + 1) * sX := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    calc b Q' + sX ^ p * (derivPoly U Q' + sX ^ q * derivPoly V (derivPoly U Q') +
            sX ^ (q + 1) * rB2) +
          sX ^ (p + 1) * (rA1 + sX ^ q * derivPoly V rA1 + sX ^ (q + 1) * rB3)
        = b Q' + sX ^ p * derivPoly U Q' +
          (sX ^ p * sX ^ q) * derivPoly V (derivPoly U Q') +
          (sX ^ p * sX ^ (q + 1)) * rB2 + sX ^ (p + 1) * rA1 +
          (sX ^ (p + 1) * sX ^ q) * derivPoly V rA1 +
          (sX ^ (p + 1) * sX ^ (q + 1)) * rB3 := by ring
      _ = _ := by rw [hpq1, hpq2, hpq3, hpq4]; ring
  obtain ⟨S1, hS1⟩ := hb_sub Q
  obtain ⟨S2, hS2⟩ := ha_sub (bi Q)
  have hQ' : Q' = Q + sX * (S1 + S2) := by
    dsimp only [Q']; rw [hS2, hS1]; ring
  have hdQ' : derivPoly (polyBracket U V) Q' =
      derivPoly (polyBracket U V) Q + sX * derivPoly (polyBracket U V) (S1 + S2) := by
    rw [hQ', derivPoly_add, derivPoly_X_mul]
  refine ⟨(rA2 + derivPoly U rB1 + sX * rA3) -
      (rB2 + derivPoly V rA1 + sX * rB3) +
      derivPoly (polyBracket U V) (S1 + S2), ?_⟩
  rw [hpullH]
  have hdiff : a (b Q') - b (a Q') =
      sX ^ (p + q) * derivPoly (polyBracket U V) Q' +
      sX ^ (p + q + 1) *
        ((rA2 + derivPoly U rB1 + sX * rA3) -
          (rB2 + derivPoly V rA1 + sX * rB3)) := by
    rw [← derivPoly_comm U V Q']
    change a Q' = Q' + sX ^ p * derivPoly U Q' + sX ^ (p + 1) * rA1 at hrA1
    change b Q' = Q' + sX ^ q * derivPoly V Q' + sX ^ (q + 1) * rB1 at hrB1
    linear_combination hab - hba + hrA1 - hrB1
  rw [hbaQ', hdQ'] at hdiff
  have hpow : sX ^ (p + q) * sX = sX ^ (p + q + 1) := by rw [pow_succ]
  change a (b Q') = Q + sX ^ (p + q) * derivPoly (polyBracket U V) Q +
    sX ^ (p + q + 1) * ((rA2 + derivPoly U rB1 + sX * rA3) -
      (rB2 + derivPoly V rA1 + sX * rB3) + derivPoly (polyBracket U V) (S1 + S2))
  linear_combination hdiff + hpow * derivPoly (polyBracket U V) (S1 + S2)

end PolyFlow

/-! ### Section 4: Reachability and Bracket Words -/

section ReachWords

variable {n m : ℕ}

lemma reaches_refl (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    Reaches X x x 0 := by
  refine ⟨le_refl 0, fun _ => x, fun _ _ => 0, continuous_const, measurable_const, ?_, rfl, ?_⟩
  · intro _; simp
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0; simp

lemma reaches_trans {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hX : ∀ j, Continuous (X j))
    {x y z : Fin n → ℝ} {T₁ T₂ : ℝ}
    (h1 : Reaches X x y T₁) (h2 : Reaches X y z T₂) :
    Reaches X x z (T₁ + T₂) := by
  obtain ⟨hT₁, γ₁, u₁, hc₁, hm₁, hb₁, hy₁, hint₁⟩ := h1
  obtain ⟨hT₂, γ₂, u₂, hc₂, hm₂, hb₂, hz₂, hint₂⟩ := h2
  have hγ₂0 : γ₂ 0 = y := by
    have := hint₂ 0 ⟨le_refl 0, hT₂⟩
    simpa using this
  let γ : ℝ → Fin n → ℝ := fun t => if t ≤ T₁ then γ₁ t else γ₂ (t - T₁)
  let u : ℝ → Fin m → ℝ := fun s => if s ≤ T₁ then u₁ s else u₂ (s - T₁)
  have hcγ : Continuous γ := by
    refine Continuous.if_le hc₁ (hc₂.comp (continuous_sub_right (G := ℝ) T₁))
      continuous_id continuous_const fun t ht => ?_
    rw [ht, sub_self, hy₁, hγ₂0]
  have hmu : Measurable u :=
    Measurable.ite measurableSet_Iic hm₁ (hm₂.comp (measurable_id.sub_const T₁))
  have hbu : ∀ s, ∑ j, u s j ^ 2 ≤ 1 := by
    intro s; dsimp only [u]; split_ifs
    · exact hb₁ s
    · exact hb₂ (s - T₁)
  have hγend : γ (T₁ + T₂) = z := by
    dsimp only [γ]
    by_cases hT₂0 : T₂ = 0
    · subst hT₂0
      simp only [add_zero, le_refl, ↓reduceIte, hy₁]
      exact hγ₂0.symm.trans hz₂
    · have hlt : ¬(T₁ + T₂ ≤ T₁) := by linarith [lt_of_le_of_ne hT₂ (Ne.symm hT₂0)]
      simp [hlt, hz₂]
  have hint_able : ∀ (γ' : ℝ → Fin n → ℝ) (u' : ℝ → Fin m → ℝ),
      Continuous γ' → Measurable u' → (∀ s, ∑ j, u' s j ^ 2 ≤ 1) →
      ∀ a b : ℝ, IntervalIntegrable (fun s => ∑ j, u' s j • X j (γ' s)) volume a b := by
    intro γ' u' hc' hm' hb' a b
    have hterm : ∀ j : Fin m, IntervalIntegrable (fun s => u' s j • X j (γ' s)) volume a b := by
      intro j
      have hmeas : AEStronglyMeasurable (fun s => u' s j • X j (γ' s))
          (volume.restrict (Set.uIoc a b)) :=
        (((measurable_pi_apply j).comp hm').aestronglyMeasurable).smul
          (((hX j).comp hc').aestronglyMeasurable)
      have hbound_cont : Continuous (fun s => ‖X j (γ' s)‖) := ((hX j).comp hc').norm
      obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (f := fun s => ‖X j (γ' s)‖)
        hbound_cont.continuousOn
      refine (intervalIntegrable_const (c := C)).mono_fun hmeas ?_
      refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs => ?_
      have hu1 : |u' s j| ≤ 1 := by
        have hsq : u' s j ^ 2 ≤ 1 :=
          (Finset.single_le_sum (fun i _ => sq_nonneg (u' s i)) (Finset.mem_univ j)).trans (hb' s)
        nlinarith [sq_abs (u' s j), abs_nonneg (u' s j)]
      have hns : ‖X j (γ' s)‖ ≤ C := by
        have := hC s (Set.uIoc_subset_uIcc hs)
        rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      calc ‖u' s j • X j (γ' s)‖ = |u' s j| * ‖X j (γ' s)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖X j (γ' s)‖ := mul_le_mul_of_nonneg_right hu1 (norm_nonneg _)
        _ = ‖X j (γ' s)‖ := one_mul _
        _ ≤ C := hns
        _ ≤ ‖C‖ := le_abs_self C
    have heq : (fun s => ∑ j : Fin m, u' s j • X j (γ' s)) =
        ∑ j : Fin m, fun s => u' s j • X j (γ' s) := by
      funext s; simp [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum (Finset.univ : Finset (Fin m)) (fun j _ => hterm j)
  refine ⟨add_nonneg hT₁ hT₂, γ, u, hcγ, hmu, hbu, hγend, ?_⟩
  intro t ht
  by_cases hle : t ≤ T₁
  · have hcongr : ∫ s in (0 : ℝ)..t, ∑ j, u s j • X j (γ s) =
        ∫ s in (0 : ℝ)..t, ∑ j, u₁ s j • X j (γ₁ s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hs1 : s ≤ T₁ := hs.2.trans hle
      simp [u, γ, hs1]
    rw [hcongr]
    simpa [γ, hle] using hint₁ t ⟨ht.1, hle⟩
  · have hgt_lt : T₁ < t := lt_of_not_ge hle
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_able γ u hcγ hmu hbu 0 T₁) (hint_able γ u hcγ hmu hbu T₁ t)
    rw [← hsplit]
    have hpart1 : ∫ s in (0 : ℝ)..T₁, ∑ j, u s j • X j (γ s) =
        ∫ s in (0 : ℝ)..T₁, ∑ j, u₁ s j • X j (γ₁ s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hT₁] at hs
      simp [u, γ, hs.2]
    have hpart2 : ∫ s in T₁..t, ∑ j, u s j • X j (γ s) =
        ∫ s in T₁..t, ∑ j, u₂ (s - T₁) j • X j (γ₂ (s - T₁)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le hgt_lt.le] at hs
      have hs1 : ¬(s ≤ T₁) := not_le.mpr hs.1
      simp [u, γ, hs1]
    have hshift : ∫ s in T₁..t, ∑ j, u₂ (s - T₁) j • X j (γ₂ (s - T₁)) =
        ∫ s in (0 : ℝ)..(t - T₁), ∑ j, u₂ s j • X j (γ₂ s) := by
      simpa [sub_self] using intervalIntegral.integral_comp_sub_right
        (fun s => ∑ j, u₂ s j • X j (γ₂ s)) T₁ (a := T₁) (b := t)
    rw [hpart1, hpart2, hshift]
    have h1eq := hint₁ T₁ ⟨hT₁, le_refl T₁⟩
    rw [hy₁] at h1eq
    have h2eq := hint₂ (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
    have hgt : ¬(t ≤ T₁) := not_le.mpr hgt_lt
    simp only [γ, hgt, ↓reduceIte]
    rw [h2eq, h1eq]
    abel

lemma reaches_flow_pos {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hX : ∀ j, Continuous (X j)) (Φ : Flow n) (j : Fin m)
    (h0 : ∀ z, evalFlow Φ 0 z = z)
    (hderiv : ∀ s z k, HasDerivAt (fun t => evalFlow Φ t z k) (X j (evalFlow Φ s z) k) s)
    {s : ℝ} (hs : 0 ≤ s) (z : Fin n → ℝ) :
    Reaches X z (evalFlow Φ s z) s := by
  let e_j : Fin m → ℝ := Pi.single j 1
  refine ⟨hs, fun t => evalFlow Φ t z, fun _ => e_j, ?_, measurable_const, ?_, rfl, ?_⟩
  · exact (contDiff_evalFlow Φ).continuous.comp (continuous_id.prodMk continuous_const)
  · intro _
    rw [Finset.sum_eq_single j]
    · simp [e_j]
    · intro k _ hkj; simp [e_j, Pi.single_eq_of_ne hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro t _
    have hsum : ∀ r, ∑ k : Fin m, e_j k • X k (evalFlow Φ r z) = X j (evalFlow Φ r z) := fun r => by
      rw [Finset.sum_eq_single j]
      · simp [e_j]
      · intro k _ hkj; simp [e_j, Pi.single_eq_of_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    simp_rw [hsum]
    have hcont : Continuous (fun r => X j (evalFlow Φ r z)) :=
      (hX j).comp ((contDiff_evalFlow Φ).continuous.comp (continuous_id.prodMk continuous_const))
    have hder : ∀ r, HasDerivAt (fun u => evalFlow Φ u z) (X j (evalFlow Φ r z)) r := fun r =>
      hasDerivAt_pi.mpr fun k => hderiv r z k
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hder r) (hcont.intervalIntegrable 0 t)
    rw [h0] at hftc
    rw [hftc]
    abel

lemma reaches_flow_neg {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hX : ∀ j, Continuous (X j)) (Φ : Flow n) (j : Fin m)
    (h0 : ∀ z, evalFlow Φ 0 z = z)
    (hderiv : ∀ s z k, HasDerivAt (fun t => evalFlow Φ t z k) (X j (evalFlow Φ s z) k) s)
    {s : ℝ} (hs : 0 ≤ s) (z : Fin n → ℝ) :
    Reaches X z (evalFlow (negFlow Φ) s z) s := by
  rw [evalFlow_negFlow]
  let e_j : Fin m → ℝ := -(Pi.single j (1 : ℝ))
  refine ⟨hs, fun t => evalFlow Φ (-t) z, fun _ => e_j, ?_, measurable_const, ?_, rfl, ?_⟩
  · exact (contDiff_evalFlow Φ).continuous.comp (continuous_neg.prodMk continuous_const)
  · intro _
    rw [Finset.sum_eq_single j]
    · simp [e_j]
    · intro k _ hkj; simp [e_j, Pi.single_eq_of_ne hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro t _
    have hsum : ∀ r, ∑ k : Fin m, e_j k • X k (evalFlow Φ (-r) z) = -X j (evalFlow Φ (-r) z) := fun r => by
      rw [Finset.sum_eq_single j]
      · simp [e_j]
      · intro k _ hkj; simp [e_j, Pi.single_eq_of_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    simp_rw [hsum]
    have hcont : Continuous (fun r => -X j (evalFlow Φ (-r) z)) :=
      ((hX j).comp ((contDiff_evalFlow Φ).continuous.comp
        (continuous_neg.prodMk continuous_const))).neg
    have hder : ∀ r, HasDerivAt (fun u => evalFlow Φ (-u) z) (-X j (evalFlow Φ (-r) z)) r := fun r => by
      refine hasDerivAt_pi.mpr fun k => ?_
      change HasDerivAt ((fun t => evalFlow Φ t z k) ∘ Neg.neg) (-X j (evalFlow Φ (-r) z) k) r
      have := (hderiv (-r) z k).comp r (hasDerivAt_neg r)
      simpa using this
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hder r) (hcont.intervalIntegrable 0 t)
    rw [neg_zero, h0] at hftc
    rw [hftc]
    abel

inductive BWord (m : ℕ) where
  | gen (j : Fin m) : BWord m
  | br (U V : BWord m) : BWord m

def BWord.len : BWord m → ℕ
  | .gen _ => 1
  | .br U V => U.len + V.len

lemma BWord.len_pos (w : BWord m) : 1 ≤ w.len := by
  induction w with
  | gen _ => exact le_refl 1
  | br U V ihU ihV => simp [BWord.len]; omega

def BWord.timeConst : BWord m → ℝ
  | .gen _ => 1
  | .br U V => 2 * U.timeConst + 2 * V.timeConst

lemma BWord.timeConst_pos (w : BWord m) : 0 < w.timeConst := by
  induction w with
  | gen _ => simp [BWord.timeConst]
  | br U V ihU ihV => simp [BWord.timeConst]; linarith

noncomputable def BWord.eval (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) :
    BWord m → (Fin n → ℝ) → Fin n → ℝ
  | .gen j => X j
  | .br U V => bracket (U.eval X) (V.eval X)

noncomputable def BWord.evalPoly (XP : Fin m → Fin n → PolyR n) :
    BWord m → Fin n → PolyR n
  | .gen j => XP j
  | .br U V => polyBracket (U.evalPoly XP) (V.evalPoly XP)

lemma BWord.evalPoly_correct (X : Fin m → (Fin n → ℝ) → Fin n → ℝ)
    (XP : Fin m → Fin n → PolyR n)
    (hXP : ∀ j z k, X j z k = MvPolynomial.eval z (XP j k))
    (w : BWord m) :
    ∀ z k, MvPolynomial.eval z (w.evalPoly XP k) = w.eval X z k := by
  induction w with
  | gen j => intro z k; exact (hXP j z k).symm
  | br U V ihU ihV =>
    intro z k
    simp only [BWord.evalPoly, BWord.eval]
    rw [eval_polyBracket]
    have hU : (fun y i => MvPolynomial.eval y (U.evalPoly XP i)) = U.eval X := by
      ext y i; exact ihU y i
    have hV : (fun y i => MvPolynomial.eval y (V.evalPoly XP i)) = V.eval X := by
      ext y i; exact ihV y i
    rw [hU, hV]

noncomputable def BWord.flows (Φg : Fin m → Flow n) : BWord m → Flow n × Flow n
  | .gen j => (Φg j, negFlow (Φg j))
  | .br U V =>
      let u := U.flows Φg
      let v := V.flows Φg
      (compFlow v.2 (compFlow u.2 (compFlow v.1 u.1)),
       compFlow u.2 (compFlow v.2 (compFlow u.1 v.1)))

noncomputable def BWord.flowPos (Φg : Fin m → Flow n) (w : BWord m) : Flow n :=
  (w.flows Φg).1

noncomputable def BWord.flowNeg (Φg : Fin m → Flow n) (w : BWord m) : Flow n :=
  (w.flows Φg).2

lemma BWord.flow_invariants {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hX : ∀ j, Continuous (X j))
    (XP : Fin m → Fin n → PolyR n) (Φg : Fin m → Flow n)
    (h0 : ∀ j z, evalFlow (Φg j) 0 z = z)
    (hderiv : ∀ j s z k, HasDerivAt (fun t => evalFlow (Φg j) t z k) (X j (evalFlow (Φg j) s z) k) s)
    (hinv : ∀ j, compFlow (negFlow (Φg j)) (Φg j) = idFlow ∧ compFlow (Φg j) (negFlow (Φg j)) = idFlow)
    (hlead : ∀ j, HasLeading (Φg j) 1 (XP j))
    (w : BWord m) :
    (compFlow (w.flowNeg Φg) (w.flowPos Φg) = idFlow ∧
      compFlow (w.flowPos Φg) (w.flowNeg Φg) = idFlow) ∧
    HasLeading (w.flowPos Φg) w.len (w.evalPoly XP) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ z,
      Reaches X z (evalFlow (w.flowPos Φg) s z) (w.timeConst * s) ∧
      Reaches X z (evalFlow (w.flowNeg Φg) s z) (w.timeConst * s)) := by
  induction w with
  | gen j =>
    refine ⟨hinv j, hlead j, fun s hs z => ?_⟩
    simp only [BWord.flowPos, BWord.flowNeg, BWord.flows, BWord.timeConst, one_mul]
    exact ⟨reaches_flow_pos hX (Φg j) j (h0 j) (hderiv j) hs z,
           reaches_flow_neg hX (Φg j) j (h0 j) (hderiv j) hs z⟩
  | br U V ihU ihV =>
    obtain ⟨⟨hU1, hU2⟩, hUlead, hUreach⟩ := ihU
    obtain ⟨⟨hV1, hV2⟩, hVlead, hVreach⟩ := ihV
    have hU1e : ∀ s z, evalFlow (U.flows Φg).2 s (evalFlow (U.flows Φg).1 s z) = z := fun s z => by
      change evalFlow (U.flowNeg Φg) s (evalFlow (U.flowPos Φg) s z) = z
      rw [← evalFlow_compFlow, hU1, evalFlow_idFlow]
    have hU2e : ∀ s z, evalFlow (U.flows Φg).1 s (evalFlow (U.flows Φg).2 s z) = z := fun s z => by
      change evalFlow (U.flowPos Φg) s (evalFlow (U.flowNeg Φg) s z) = z
      rw [← evalFlow_compFlow, hU2, evalFlow_idFlow]
    have hV1e : ∀ s z, evalFlow (V.flows Φg).2 s (evalFlow (V.flows Φg).1 s z) = z := fun s z => by
      change evalFlow (V.flowNeg Φg) s (evalFlow (V.flowPos Φg) s z) = z
      rw [← evalFlow_compFlow, hV1, evalFlow_idFlow]
    have hV2e : ∀ s z, evalFlow (V.flows Φg).1 s (evalFlow (V.flows Φg).2 s z) = z := fun s z => by
      change evalFlow (V.flowPos Φg) s (evalFlow (V.flowNeg Φg) s z) = z
      rw [← evalFlow_compFlow, hV2, evalFlow_idFlow]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · funext k; refine poly_ext fun s z => ?_
      change evalFlow (compFlow ((BWord.br U V).flowNeg Φg) ((BWord.br U V).flowPos Φg)) s z k =
        evalFlow idFlow s z k
      simp only [BWord.flowPos, BWord.flowNeg, BWord.flows, evalFlow_compFlow]
      rw [hV2e, hU2e, hV1e, hU1e, evalFlow_idFlow]
    · funext k; refine poly_ext fun s z => ?_
      change evalFlow (compFlow ((BWord.br U V).flowPos Φg) ((BWord.br U V).flowNeg Φg)) s z k =
        evalFlow idFlow s z k
      simp only [BWord.flowPos, BWord.flowNeg, BWord.flows, evalFlow_compFlow]
      rw [hU2e, hV2e, hU1e, hV1e, evalFlow_idFlow]
    · exact hasLeading_comm U.len_pos V.len_pos hUlead hVlead hU1 hU2 hV1 hV2
    · intro s hs z
      simp only [BWord.flowPos, BWord.flowNeg, BWord.flows, BWord.timeConst, evalFlow_compFlow]
      have htime : U.timeConst * s + V.timeConst * s + U.timeConst * s + V.timeConst * s =
          (2 * U.timeConst + 2 * V.timeConst) * s := by ring
      have htime2 : V.timeConst * s + U.timeConst * s + V.timeConst * s + U.timeConst * s =
          (2 * U.timeConst + 2 * V.timeConst) * s := by ring
      constructor
      · rw [← htime]
        exact reaches_trans hX (reaches_trans hX (reaches_trans hX
          (hUreach s hs z).1 (hVreach s hs _).1) (hUreach s hs _).2) (hVreach s hs _).2
      · rw [← htime2]
        exact reaches_trans hX (reaches_trans hX (reaches_trans hX
          (hVreach s hs z).1 (hUreach s hs _).1) (hVreach s hs _).2) (hUreach s hs _).2

lemma hasLeading_coord_expansion {Φ : Flow n} {d : ℕ} {U : Fin n → PolyR n}
    (h : HasLeading Φ d U) (k : Fin n) :
    ∃ R : Polynomial (PolyR n),
      Φ k = Polynomial.C (MvPolynomial.X k) + Polynomial.X ^ d * Polynomial.C (U k) +
        Polynomial.X ^ (d + 1) * R := by
  obtain ⟨R, hR⟩ := h (Polynomial.C (MvPolynomial.X k))
  rw [pull_C, MvPolynomial.aeval_X, derivPoly_C, derivOp_X] at hR
  exact ⟨R, hR⟩

end ReachWords

/-! ### Section 5: Box Map Derivative, Injectivity, and Volume Lower Bound -/

section BoxVolume

variable {n : ℕ}

noncomputable def applyList (Φ : Fin n → Flow n) (L : List (Fin n))
    (s : Fin n → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  L.foldl (fun acc j => evalFlow (Φ j) (s j) acc) z

lemma applyList_nil (Φ : Fin n → Flow n) (s z : Fin n → ℝ) :
    applyList Φ [] s z = z := rfl

lemma applyList_append (Φ : Fin n → Flow n) (L₁ L₂ : List (Fin n)) (s z : Fin n → ℝ) :
    applyList Φ (L₁ ++ L₂) s z = applyList Φ L₂ s (applyList Φ L₁ s z) := by
  simp [applyList, List.foldl_append]

lemma applyList_cons (Φ : Fin n → Flow n) (j : Fin n) (L : List (Fin n)) (s z : Fin n → ℝ) :
    applyList Φ (j :: L) s z = applyList Φ L s (evalFlow (Φ j) (s j) z) := rfl

lemma applyList_zero (Φ : Fin n → Flow n) (h0 : ∀ j z, evalFlow (Φ j) 0 z = z)
    (L : List (Fin n)) (z : Fin n → ℝ) :
    applyList Φ L 0 z = z := by
  induction L generalizing z with
  | nil => rfl
  | cons j L ih => simp [applyList_cons, h0, ih]

lemma applyList_update_of_not_mem (Φ : Fin n → Flow n) {L : List (Fin n)} {i : Fin n}
    (hi : i ∉ L) (s : Fin n → ℝ) (t : ℝ) (z : Fin n → ℝ) :
    applyList Φ L (Function.update s i t) z = applyList Φ L s z := by
  induction L generalizing z with
  | nil => rfl
  | cons j L ih =>
    have hji : j ≠ i := fun h => hi (h ▸ List.mem_cons_self)
    have hiL : i ∉ L := fun h => hi (List.mem_cons_of_mem j h)
    simp only [applyList_cons, Function.update_of_ne hji]
    exact ih hiL _

lemma contDiff_applyList (Φ : Fin n → Flow n) (L : List (Fin n)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin n → ℝ) => applyList Φ L p.1 p.2) := by
  induction L with
  | nil => exact contDiff_snd
  | cons j L ih =>
    have hstep : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1, evalFlow (Φ j) (p.1 j) p.2)) :=
      contDiff_fst.prodMk
        ((contDiff_evalFlow (Φ j)).comp
          (((contDiff_apply ℝ ℝ j).comp contDiff_fst).prodMk contDiff_snd))
    exact ih.comp hstep

lemma finRange_split (i : Fin n) :
    ∃ L₁ L₂ : List (Fin n),
      List.finRange n = L₁ ++ i :: L₂ ∧ i ∉ L₁ ∧ i ∉ L₂ := by
  refine ⟨(List.finRange n).take i.val, (List.finRange n).drop (i.val + 1), ?_, ?_, ?_⟩
  · have hlt : i.val < (List.finRange n).length := by simp
    have hget : (List.finRange n)[i.val]'hlt = i := by simp
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange n)]
    congr 1
    rw [List.drop_eq_getElem_cons hlt, hget]
  · intro hmem
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨k, hk, heq⟩ := hmem
    have hkn : k < n := by simp at hk; omega
    have hki : k < i.val := by simp at hk; omega
    simp only [List.getElem_take, List.getElem_finRange] at heq
    have := congr_arg Fin.val heq
    dsimp at this
    omega
  · intro hmem
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨k, hk, heq⟩ := hmem
    simp only [List.length_drop, List.length_finRange] at hk
    simp only [List.getElem_drop, List.getElem_finRange] at heq
    have := congr_arg Fin.val heq
    dsimp at this
    omega

lemma hasDerivAt_evalPolyR_t (p : Polynomial (PolyR n)) (t : ℝ) (z : Fin n → ℝ) :
    HasDerivAt (fun s => evalPolyR p s z) (evalPolyR p.derivative t z) t := by
  have heq : (fun s => evalPolyR p s z) = fun s => (p.map (MvPolynomial.eval z)).eval s := by
    ext s; simp [evalPolyR, Polynomial.eval_map]
  rw [heq]
  have hd := Polynomial.hasDerivAt (p.map (MvPolynomial.eval z)) t
  have hder : (p.map (MvPolynomial.eval z)).derivative.eval t = evalPolyR p.derivative t z := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    rfl
  rwa [hder] at hd

lemma continuous_fderiv_second {g : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ (fun z => g (p.1, z)) p.2) := by
  have h1 : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      fderiv ℝ (fun z => g (p.1, z)) p.2 =
        (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ)) := by
    intro p
    have hd1 : HasFDerivAt (fun z => (p.1, z))
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hd2 : HasFDerivAt (fun z => g (p.1, z))
        ((fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ))) p.2 :=
      (hg.differentiable (by simp) p).hasFDerivAt.comp p.2 hd1
    exact hd2.fderiv
  simp_rw [h1]
  have htop_le : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by norm_cast
  have hcont_fd : Continuous (fderiv ℝ g) := (hg.fderiv_right htop_le).continuous
  exact ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin n → ℝ)) (Fin n → ℝ)).flip
    (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ))).continuous.comp hcont_fd

lemma reaches_applyList {m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hX : ∀ j, Continuous (X j))
    (Φ : Fin n → Flow n) (C : Fin n → ℝ)
    (hreach : ∀ j s z, 0 ≤ s → Reaches X z (evalFlow (Φ j) s z) (C j * s))
    (L : List (Fin n)) (s : Fin n → ℝ) (hs : ∀ j, 0 ≤ s j) (z : Fin n → ℝ) :
    Reaches X z (applyList Φ L s z) ((L.map (fun j => C j * s j)).sum) := by
  induction L generalizing z with
  | nil => exact reaches_refl X z
  | cons j L ih =>
    simp only [applyList_cons, List.map_cons, List.sum_cons]
    exact reaches_trans hX (hreach j (s j) z (hs j)) (ih (evalFlow (Φ j) (s j) z))

lemma linearIndependent_clm_bounds (v : Fin n → Fin n → ℝ)
    (hv : LinearIndependent ℝ v) :
    let M : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight (v i)
    M.det ≠ 0 ∧ ∃ cM : ℝ, 0 < cM ∧ ∀ w : Fin n → ℝ, cM * ‖w‖ ≤ ‖M w‖ := by
  intro M
  have hinj : Function.Injective M.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    ext w
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hw
      have hsum : ∑ i : Fin n, w i • v i = 0 := by
        simpa [M] using hw
      have h0 := Fintype.linearIndependent_iff.mp hv w hsum
      ext i; exact h0 i
    · intro hw; rw [hw, map_zero]
  have hsurj : Function.Surjective M.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective M.toLinearMap ⟨hinj, hsurj⟩
  let ec : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := e.toContinuousLinearEquiv
  have hdet : M.det ≠ 0 := by
    have hmul : e.toLinearMap.det * e.symm.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext w; simp
      rw [hcomp, LinearMap.det_id]
    have hne : e.toLinearMap.det ≠ 0 := left_ne_zero_of_mul_eq_one hmul
    exact hne
  have hnorm : ∃ cM : ℝ, 0 < cM ∧ ∀ w : Fin n → ℝ, cM * ‖w‖ ≤ ‖M w‖ := by
    let B : ℝ := ‖ec.symm.toContinuousLinearMap‖ + 1
    have hB : 0 < B := by positivity
    refine ⟨B⁻¹, inv_pos.mpr hB, fun w => ?_⟩
    have h1 : ‖w‖ = ‖ec.symm (M w)‖ := by
      have : ec.symm (M w) = w := ec.symm_apply_apply w
      rw [this]
    have h2 : ‖ec.symm (M w)‖ ≤ ‖ec.symm.toContinuousLinearMap‖ * ‖M w‖ :=
      ec.symm.toContinuousLinearMap.le_opNorm (M w)
    have h3 : ‖ec.symm.toContinuousLinearMap‖ * ‖M w‖ ≤ B * ‖M w‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h4 : ‖w‖ ≤ B * ‖M w‖ := by linarith
    rw [inv_mul_le_iff₀ hB]
    exact h4
  exact ⟨hdet, hnorm⟩

end BoxVolume

/-! ### Section 6: Final Proof of `OMA.R_mo_396196_R1.H2` -/

theorem h2_proof : OMA.R_mo_396196_R1.H2 := by
  intro n m X α hn _hnot2 hX hhom _hrank x Y d hd hS hlin
  obtain ⟨hα, hXP_exists⟩ := homogeneous_coord_poly X α hX hhom
  choose XP hXP_eval hXP_deg using hXP_exists
  have hX_cont : ∀ j, Continuous (X j) := fun j => (hX j).continuous
  let Φg : Fin m → Flow n := fun j => flowPolyAux (XP j) α (∑ k : Fin n, α k)
  have hΦg : ∀ j,
      (∀ z, evalFlow (Φg j) 0 z = z) ∧
      (∀ s z k, HasDerivAt (fun t => evalFlow (Φg j) t z k) (X j (evalFlow (Φg j) s z) k) s) ∧
      (compFlow (negFlow (Φg j)) (Φg j) = idFlow ∧ compFlow (Φg j) (negFlow (Φg j)) = idFlow) ∧
      HasLeading (Φg j) 1 (XP j) := by
    intro j
    obtain ⟨h0, hder, _, hinv, hexp⟩ := flowPoly_properties (XP j) α hα (hXP_deg j)
    refine ⟨h0, fun s z k => ?_, hinv, hasLeading_of_order_one (Φg j) (XP j) hexp⟩
    simpa [hXP_eval j] using hder s z k
  let S_words : ℕ → Set ((Fin n → ℝ) → Fin n → ℝ) :=
    fun k => {f | ∃ w : BWord m, w.len = k ∧ w.eval X = f}
  have hW_exists : ∀ i : Fin n, ∃ w : BWord m, w.len = d i ∧ w.eval X = Y i := by
    refine hS S_words (fun j => ⟨.gen j, rfl, rfl⟩) ?_
    rintro p q U V ⟨wU, rfl, rfl⟩ ⟨wV, rfl, rfl⟩
    exact ⟨.br wU wV, rfl, rfl⟩
  choose W hW_len hW_eval using hW_exists
  let Φ : Fin n → Flow n := fun i => (W i).flowPos Φg
  have hW_inv : ∀ i,
      HasLeading (Φ i) (d i) ((W i).evalPoly XP) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ z, Reaches X z (evalFlow (Φ i) s z) ((W i).timeConst * s)) := by
    intro i
    obtain ⟨_, hlead, hreach⟩ := BWord.flow_invariants hX_cont XP Φg
      (fun j => (hΦg j).1) (fun j => (hΦg j).2.1) (fun j => (hΦg j).2.2.1) (fun j => (hΦg j).2.2.2)
      (W i)
    rw [hW_len i] at hlead
    exact ⟨hlead, fun s hs z => (hreach s hs z).1⟩
  have hΦ_exp : ∀ i k, ∃ R : Polynomial (PolyR n),
      Φ i k = Polynomial.C (MvPolynomial.X k) +
        Polynomial.X ^ (d i) * Polynomial.C ((W i).evalPoly XP k) +
        Polynomial.X ^ (d i + 1) * R :=
    fun i k => hasLeading_coord_expansion (hW_inv i).1 k
  choose Rem hRem using hΦ_exp
  have hΦ0 : ∀ i z, evalFlow (Φ i) 0 z = z := by
    intro i z; ext k
    simp only [evalFlow, hRem i k, evalPolyR_add, evalPolyR_mul, evalPolyR_C,
      evalPolyR_pow, evalPolyR_X, MvPolynomial.eval_X,
      zero_pow (Nat.pos_iff_ne_zero.mp (hd i)), zero_pow (Nat.succ_ne_zero (d i)),
      zero_mul, add_zero]
  have hY_eval : ∀ i z k, MvPolynomial.eval z ((W i).evalPoly XP k) = Y i z k := by
    intro i z k
    rw [BWord.evalPoly_correct X XP (fun j z k => hXP_eval j k z) (W i) z k, hW_eval i]
  let F : (Fin n → ℝ) → Fin n → ℝ := fun s => applyList Φ (List.finRange n) s x
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contDiff_applyList Φ (List.finRange n)).comp (contDiff_id.prodMk contDiff_const)
  have hF_diff : Differentiable ℝ F := hF_smooth.differentiable (by simp)
  have hA_exists : ∀ i : Fin n, ∃ A : (Fin n → ℝ) → Fin n → ℝ,
      Continuous A ∧ A 0 = Y i x ∧
      ∀ s : Fin n → ℝ, fderiv ℝ F s (Pi.single i 1) =
        ((d i : ℝ) * (s i) ^ (d i - 1)) • A s := by
    intro i
    obtain ⟨L₁, L₂, hsplit, hi1, hi2⟩ := finRange_split i
    let before : (Fin n → ℝ) → Fin n → ℝ := fun s => applyList Φ L₁ s x
    let after : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ := fun p => applyList Φ L₂ p.1 p.2
    have hbefore_cont : Continuous before :=
      ((contDiff_applyList Φ L₁).comp (contDiff_id.prodMk contDiff_const)).continuous
    have hafter_smooth : ContDiff ℝ (⊤ : ℕ∞) after := contDiff_applyList Φ L₂
    let v : ℝ → (Fin n → ℝ) → Fin n → ℝ := fun t z k =>
      Y i z k + t * ((((d i + 1 : ℕ) : ℝ) / (d i : ℝ)) * evalPolyR (Rem i k) t z +
        (t / (d i : ℝ)) * evalPolyR (Rem i k).derivative t z)
    have hv_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => v p.1 p.2) := by
      refine continuous_pi fun k => ?_
      have hY_cont : Continuous (fun z => Y i z k) := by
        have heq : (fun z => Y i z k) = fun z => MvPolynomial.eval z ((W i).evalPoly XP k) := by
          ext z; exact (hY_eval i z k).symm
        rw [heq]
        exact (contDiff_mvPolynomial_eval _).continuous
      exact (hY_cont.comp continuous_snd).add (continuous_fst.mul
        ((continuous_const.mul (contDiff_evalPolyR (Rem i k)).continuous).add
          ((continuous_fst.div_const _).mul (contDiff_evalPolyR (Rem i k).derivative).continuous)))
    have hstep_deriv : ∀ t z, HasDerivAt (fun r => evalFlow (Φ i) r z)
        (((d i : ℝ) * t ^ (d i - 1)) • v t z) t := by
      intro t z
      refine hasDerivAt_pi.mpr fun k => ?_
      have heq : (fun r => evalFlow (Φ i) r z k) =
          fun r => z k + r ^ (d i) * Y i z k + r ^ (d i + 1) * evalPolyR (Rem i k) r z := by
        ext r
        simp only [evalFlow, hRem i k, evalPolyR_add, evalPolyR_mul, evalPolyR_C,
          evalPolyR_pow, evalPolyR_X, MvPolynomial.eval_X, hY_eval]
      rw [heq]
      have hd1 : HasDerivAt (fun r => z k + r ^ (d i) * Y i z k)
          (((d i : ℝ) * t ^ (d i - 1)) * Y i z k) t := by
        simpa using ((hasDerivAt_pow (d i) t).mul_const (Y i z k)).const_add (z k)
      have hd2 : HasDerivAt (fun r => r ^ (d i + 1) * evalPolyR (Rem i k) r z)
          ((((d i + 1 : ℕ) : ℝ) * t ^ (d i)) * evalPolyR (Rem i k) t z +
            t ^ (d i + 1) * evalPolyR (Rem i k).derivative t z) t := by
        have hmul := (hasDerivAt_pow (d i + 1) t).fun_mul (hasDerivAt_evalPolyR_t (Rem i k) t z)
        simpa [Nat.add_sub_cancel] using hmul
      have hadd := hd1.fun_add hd2
      have hval : ((d i : ℝ) * t ^ (d i - 1)) * Y i z k +
          ((((d i + 1 : ℕ) : ℝ) * t ^ (d i)) * evalPolyR (Rem i k) t z +
            t ^ (d i + 1) * evalPolyR (Rem i k).derivative t z) =
          (((d i : ℝ) * t ^ (d i - 1)) • v t z) k := by
        have hdi : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hd i))
        have hpow1 : t ^ (d i) = t ^ (d i - 1) * t := by
          conv_lhs => rw [← Nat.sub_add_cancel (hd i), pow_succ]
        have hpow2 : t ^ (d i + 1) = t ^ (d i - 1) * t * t := by
          rw [pow_succ, hpow1]
        dsimp only [v]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hpow1, hpow2]
        field_simp [hdi]
      rwa [hval] at hadd
    let A : (Fin n → ℝ) → Fin n → ℝ := fun s =>
      fderiv ℝ (fun z => after (s, z)) (evalFlow (Φ i) (s i) (before s))
        (v (s i) (before s))
    refine ⟨A, ?_, ?_, ?_⟩
    · have hfd_cont : Continuous (fun s =>
          fderiv ℝ (fun z => after (s, z)) (evalFlow (Φ i) (s i) (before s))) :=
        (continuous_fderiv_second hafter_smooth).comp
          (continuous_id.prodMk ((contDiff_evalFlow (Φ i)).continuous.comp
            ((continuous_apply i).prodMk hbefore_cont)))
      have hv_s_cont : Continuous (fun s => v (s i) (before s)) :=
        hv_cont.comp ((continuous_apply i).prodMk hbefore_cont)
      exact hfd_cont.clm_apply hv_s_cont
    · dsimp only [A, before, after]
      rw [applyList_zero Φ hΦ0 L₁ x, Pi.zero_apply, hΦ0 i x]
      have ha0 : (fun z => applyList Φ L₂ 0 z) = id := by
        funext z; exact applyList_zero Φ hΦ0 L₂ z
      rw [ha0, fderiv_id]
      ext k
      simp [v]
    · intro s
      have hline : HasDerivAt (fun r => F (s + (r - s i) • Pi.single i 1))
          (fderiv ℝ F s (Pi.single i 1)) (s i) := by
        have h1 : HasDerivAt (fun r : ℝ => s + (r - s i) • Pi.single i (1 : ℝ))
            (Pi.single i 1) (s i) := by
          simpa using (((hasDerivAt_id (s i)).sub_const (s i)).smul_const
            (Pi.single i (1 : ℝ))).const_add s
        have hs0 : s + (s i - s i) • Pi.single i (1 : ℝ) = s := by simp
        have hF' : HasFDerivAt F (fderiv ℝ F s) (s + (s i - s i) • Pi.single i (1 : ℝ)) := by
          rw [hs0]; exact (hF_diff s).hasFDerivAt
        exact hF'.comp_hasDerivAt (s i) h1
      have hupd : ∀ r : ℝ, s + (r - s i) • Pi.single i 1 = Function.update s i r := by
        intro r; ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj, Function.update_of_ne hj]
      have hcurve : (fun r => F (s + (r - s i) • Pi.single i 1)) =
          fun r => after (s, evalFlow (Φ i) r (before s)) := by
        ext r
        rw [hupd r]
        dsimp only [F, after, before]
        rw [hsplit, applyList_append, applyList_cons,
          applyList_update_of_not_mem Φ hi1, applyList_update_of_not_mem Φ hi2,
          Function.update_self]
      rw [hcurve] at hline
      have hafter_diff : DifferentiableAt ℝ (fun z => after (s, z))
          (evalFlow (Φ i) (s i) (before s)) :=
        ((hafter_smooth.differentiable (by simp)).comp
          ((differentiable_const s).prodMk differentiable_id)) _
      have hchain : HasDerivAt (fun r => after (s, evalFlow (Φ i) r (before s)))
          (fderiv ℝ (fun z => after (s, z)) (evalFlow (Φ i) (s i) (before s))
            (((d i : ℝ) * (s i) ^ (d i - 1)) • v (s i) (before s))) (s i) := by
        change HasDerivAt ((fun z => after (s, z)) ∘ fun r => evalFlow (Φ i) r (before s)) _ (s i)
        exact hafter_diff.hasFDerivAt.comp_hasDerivAt (s i) (hstep_deriv (s i) (before s))
      have heq := hline.unique hchain
      rw [map_smul] at heq
      exact heq
  choose A hA_cont hA0 hF_partial using hA_exists
  let L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun s =>
    ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight (A i s)
  let M : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight (Y i x)
  have hL_cont : Continuous L :=
    continuous_finsetSum _ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) (Fin n → ℝ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)).continuous.comp (hA_cont i)
  have hL0 : L 0 = M := by
    simp [L, M, hA0]
  obtain ⟨hM_det, cM, hcM_pos, hcM_bound⟩ := linearIndependent_clm_bounds (fun i => Y i x) hlin
  have hdet_pos : 0 < |M.det| := abs_pos.mpr hM_det
  have hδ1_ex : ∃ δ₁ > 0, ∀ s : Fin n → ℝ, ‖s‖ < δ₁ → ‖L s - M‖ ≤ cM / 2 := by
    have hcont : Continuous (fun s => ‖L s - M‖) := (hL_cont.sub continuous_const).norm
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : Fin n → ℝ)))
      (cM / 2) (by positivity)
    refine ⟨δ₁, hδ₁, fun s hs => ?_⟩
    have := hball (by simpa [dist_zero_right] using hs)
    rw [hL0, sub_self, norm_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact this.le
  have hδ2_ex : ∃ δ₂ > 0, ∀ s : Fin n → ℝ, ‖s‖ < δ₂ → |M.det| / 2 ≤ |(L s).det| := by
    have hdet_cont : Continuous (fun T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => T.det) := by
      have heq : (fun T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => T.det) =
          fun T => ∑ σ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, T (Pi.single i 1) (σ i) := by
        ext T
        rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Units.smul_def, zsmul_eq_mul, LinearMap.toMatrix'_apply]
      rw [heq]
      refine continuous_finsetSum _ fun σ _ => continuous_const.mul <|
        continuous_finsetProd _ fun i _ => ?_
      exact (continuous_apply (σ i)).comp
        (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single i 1)).continuous
    have hcont : Continuous (fun s => |(L s).det|) := (hdet_cont.comp hL_cont).abs
    obtain ⟨δ₂, hδ₂, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : Fin n → ℝ)))
      (|M.det| / 2) (by positivity)
    refine ⟨δ₂, hδ₂, fun s hs => ?_⟩
    have := hball (by simpa [dist_zero_right] using hs)
    rw [hL0, Real.dist_eq] at this
    linarith [abs_sub_le_iff.mp this.le]
  obtain ⟨δ₁, hδ₁, hbound_op⟩ := hδ1_ex
  obtain ⟨δ₂, hδ₂, hbound_det⟩ := hδ2_ex
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  let Ctot : ℝ := ∑ i : Fin n, (W i).timeConst
  have hCtot_nonneg : 0 ≤ Ctot :=
    Finset.sum_nonneg fun i _ => ((W i).timeConst_pos).le
  let c₁ : ℝ := 1 / (4 * (Ctot + 1))
  have hc₁_pos : 0 < c₁ := by positivity
  let ε : ℝ := δ / (4 * c₁)
  have hε_pos : 0 < ε := by positivity
  let c : ℝ := (|M.det| / 2) * ∏ i : Fin n, ((2 ^ (d i) - 1 : ℝ) * c₁ ^ (d i))
  have hc_pos : 0 < c := by
    refine mul_pos (by positivity) (Finset.prod_pos fun i _ => mul_pos ?_ (pow_pos hc₁_pos _))
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (d i) := pow_le_pow_right₀ (by norm_num) (hd i)
    linarith
  refine ⟨c, ε, hc_pos, hε_pos, ?_⟩
  intro r hr hre
  let a : Fin n → ℝ := fun i => (c₁ * r) ^ (d i)
  let b : Fin n → ℝ := fun i => (2 * c₁ * r) ^ (d i)
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ fun i => Set.Ioo (a i) (b i)
  let φ : (Fin n → ℝ) → Fin n → ℝ := fun u i => (u i) ^ ((d i : ℝ)⁻¹)
  let G : (Fin n → ℝ) → Fin n → ℝ := F ∘ φ
  have hφ_mem : ∀ u ∈ Q, ∀ i : Fin n, c₁ * r < φ u i ∧ φ u i < 2 * c₁ * r := by
    intro u hu i
    have hui := hu i (Set.mem_univ i)
    have hpos_a : 0 < c₁ * r := mul_pos hc₁_pos hr
    have hpos_b : 0 < 2 * c₁ * r := by linarith
    have hdi_pos : (0 : ℝ) < (d i : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hd i))
    have hdi_ne : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hd i))
    have hpa : (a i) ^ ((d i : ℝ)⁻¹) = c₁ * r := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_a.le, mul_inv_cancel₀ hdi_ne, Real.rpow_one]
    have hpb : (b i) ^ ((d i : ℝ)⁻¹) = 2 * c₁ * r := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_b.le, mul_inv_cancel₀ hdi_ne, Real.rpow_one]
    constructor
    · rw [← hpa]
      exact Real.rpow_lt_rpow (pow_nonneg hpos_a.le _) hui.1 hdi_pos
    · rw [← hpb]
      exact Real.rpow_lt_rpow (lt_trans (pow_pos hpos_a _) hui.1).le hui.2 hdi_pos
  have hφ_norm : ∀ u ∈ Q, ‖φ u‖ < δ := by
    intro u hu
    rw [pi_norm_lt_iff hδ_pos]
    intro i
    obtain ⟨h1, h2⟩ := hφ_mem u hu i
    have hpos : 0 < φ u i := lt_trans (mul_pos hc₁_pos hr) h1
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    have : 2 * c₁ * r < δ / 2 := by
      have h1' : 4 * c₁ * r < δ := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at hre
      linarith
    linarith
  have hsub : G '' Q ⊆ ball X x r := by
    rintro y ⟨u, hu, rfl⟩
    have hreach := reaches_applyList hX_cont Φ (fun i => (W i).timeConst)
      (fun i s z hs => (hW_inv i).2 s hs z) (List.finRange n) (φ u)
      (fun i => (lt_trans (mul_pos hc₁_pos hr) (hφ_mem u hu i).1).le) x
    refine ⟨((List.finRange n).map (fun i => (W i).timeConst * φ u i)).sum, ?_, hreach⟩
    have hsum_eq : ((List.finRange n).map (fun i => (W i).timeConst * φ u i)).sum =
        ∑ i : Fin n, (W i).timeConst * φ u i := by
      rw [← Fin.sum_univ_def]
    rw [hsum_eq]
    have hle : ∑ i : Fin n, (W i).timeConst * φ u i ≤ ∑ i : Fin n, (W i).timeConst * (2 * c₁ * r) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hφ_mem u hu i).2.le ((W i).timeConst_pos).le
    rw [← Finset.sum_mul] at hle
    have hstrict : Ctot * (2 * c₁ * r) < r := by
      dsimp only [c₁]
      have h1 : Ctot * (2 * (1 / (4 * (Ctot + 1))) * r) = (Ctot / (2 * (Ctot + 1))) * r := by
        field_simp; ring
      rw [h1]
      have h2 : Ctot / (2 * (Ctot + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      nlinarith
    exact lt_of_le_of_lt hle hstrict
  have hG_deriv : ∀ u ∈ Q, HasFDerivAt G (L (φ u)) u := by
    intro u hu
    let Dφ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i =>
      (((d i : ℝ)⁻¹ * (u i) ^ ((d i : ℝ)⁻¹ - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
    have hφ_deriv : HasFDerivAt φ Dφ u := by
      refine hasFDerivAt_pi.mpr fun i => ?_
      have hui_pos : 0 < u i := lt_trans (pow_pos (mul_pos hc₁_pos hr) _) (hu i (Set.mem_univ i)).1
      have hrp : HasDerivAt (fun t : ℝ => t ^ ((d i : ℝ)⁻¹))
          ((d i : ℝ)⁻¹ * (u i) ^ ((d i : ℝ)⁻¹ - 1)) (u i) :=
        Real.hasDerivAt_rpow_const (Or.inl hui_pos.ne')
      have hproj : HasFDerivAt (fun w : Fin n → ℝ => w i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      exact hrp.comp_hasFDerivAt u hproj
    have hcomp : HasFDerivAt G ((fderiv ℝ F (φ u)).comp Dφ) u :=
      (hF_diff (φ u)).hasFDerivAt.comp u hφ_deriv
    have hLeq : L (φ u) = (fderiv ℝ F (φ u)).comp Dφ := by
      ext v
      have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      simp only [L, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpi : Dφ (Pi.single i 1) =
          ((d i : ℝ)⁻¹ * (u i) ^ ((d i : ℝ)⁻¹ - 1)) • Pi.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [Dφ]
        · simp [Dφ, Pi.single_eq_of_ne hj]
      rw [hpi, map_smul, hF_partial i (φ u), smul_smul]
      have hui_pos : 0 < u i := lt_trans (pow_pos (mul_pos hc₁_pos hr) _) (hu i (Set.mem_univ i)).1
      have hdi_ne : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hd i))
      have hcancel : ((d i : ℝ)⁻¹ * (u i) ^ ((d i : ℝ)⁻¹ - 1)) *
          ((d i : ℝ) * (φ u i) ^ (d i - 1)) = 1 := by
        dsimp only [φ]
        rw [← Real.rpow_natCast ((u i) ^ ((d i : ℝ)⁻¹)), ← Real.rpow_mul hui_pos.le]
        have hmul : ((d i : ℝ)⁻¹ * (u i) ^ ((d i : ℝ)⁻¹ - 1)) *
            ((d i : ℝ) * (u i) ^ ((d i : ℝ)⁻¹ * (d i - 1 : ℕ))) =
            ((d i : ℝ)⁻¹ * (d i : ℝ)) *
              ((u i) ^ ((d i : ℝ)⁻¹ - 1) * (u i) ^ ((d i : ℝ)⁻¹ * (d i - 1 : ℕ))) := by ring
        rw [hmul, inv_mul_cancel₀ hdi_ne, one_mul, ← Real.rpow_add hui_pos]
        have hexp : (d i : ℝ)⁻¹ - 1 + (d i : ℝ)⁻¹ * (d i - 1 : ℕ) = 0 := by
          rw [Nat.cast_sub (hd i), Nat.cast_one]
          field_simp [hdi_ne]
          ring
        rw [hexp, Real.rpow_zero]
      simp only [Pi.smul_apply, smul_eq_mul]
      calc v i * A i (φ u) _
          = v i * 1 * A i (φ u) _ := by ring
        _ = v i * (((d i : ℝ)⁻¹ * (u i) ^ ((d i : ℝ)⁻¹ - 1)) *
              ((d i : ℝ) * (φ u i) ^ (d i - 1))) * A i (φ u) _ := by rw [hcancel]
        _ = (v i * ((d i : ℝ)⁻¹ * (u i) ^ ((d i : ℝ)⁻¹ - 1))) *
              ((d i : ℝ) * (φ u i) ^ (d i - 1) * A i (φ u) _) := by ring
    rw [hLeq]
    exact hcomp
  have hQ_conv : Convex ℝ Q := convex_pi fun i _ => convex_Ioo (a i) (b i)
  have hG_inj : Set.InjOn G Q := by
    intro u₁ hu₁ u₂ hu₂ hEq
    let H : (Fin n → ℝ) → Fin n → ℝ := fun u => G u - M u
    have hH_deriv : ∀ u ∈ Q, HasFDerivAt H (L (φ u) - M) u := fun u hu =>
      (hG_deriv u hu).sub M.hasFDerivAt
    have hH_bound : ∀ u ∈ Q, ‖fderiv ℝ H u‖ ≤ cM / 2 := by
      intro u hu
      rw [(hH_deriv u hu).fderiv]
      exact hbound_op (φ u) (lt_of_lt_of_le (hφ_norm u hu) (min_le_left _ _))
    have hmvt := hQ_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => (hH_deriv u hu).differentiableAt) hH_bound hu₂ hu₁
    have hsubH : H u₁ - H u₂ = -M (u₁ - u₂) := by
      dsimp only [H]; rw [hEq, map_sub]; abel
    rw [hsubH, norm_neg] at hmvt
    have hlow := hcM_bound (u₁ - u₂)
    have hnorm0 : ‖u₁ - u₂‖ = 0 := by nlinarith [norm_nonneg (u₁ - u₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQ_meas
    (fun u hu => (hG_deriv u hu).hasFDerivWithinAt) hG_inj (fun _ => 1)
  simp only [mul_one, setLIntegral_one] at hjac
  have hvol_le : volume (G '' Q) ≤ volume (ball X x r) := measure_mono hsub
  have hdet_low : ∀ u ∈ Q, ENNReal.ofReal (|M.det| / 2) ≤ ENNReal.ofReal |(L (φ u)).det| := by
    intro u hu
    exact ENNReal.ofReal_le_ofReal
      (hbound_det (φ u) (lt_of_lt_of_le (hφ_norm u hu) (min_le_right _ _)))
  have hlint_low : ENNReal.ofReal (|M.det| / 2) * volume Q ≤
      ∫⁻ u in Q, ENNReal.ofReal |(L (φ u)).det| ∂volume := by
    calc ENNReal.ofReal (|M.det| / 2) * volume Q
        = ∫⁻ _ in Q, ENNReal.ofReal (|M.det| / 2) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ u in Q, ENNReal.ofReal |(L (φ u)).det| ∂volume :=
          setLIntegral_mono' hQ_meas fun u hu => hdet_low u hu
  have hvolQ : volume Q = ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
    simpa [Q] using Real.volume_pi_Ioo (a := a) (b := b)
  have hba_eq : ∀ i : Fin n, b i - a i = ((2 ^ (d i) - 1 : ℝ) * c₁ ^ (d i)) * r ^ (d i) := by
    intro i
    dsimp only [a, b]
    rw [mul_pow, mul_pow, mul_pow]
    ring
  have hba_nonneg : ∀ i : Fin n, 0 ≤ b i - a i := by
    intro i
    rw [hba_eq i]
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (d i) := pow_le_pow_right₀ (by norm_num) (hd i)
    exact mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hc₁_pos.le _)) (pow_nonneg hr.le _)
  have hprod_ofReal : ∏ i : Fin n, ENNReal.ofReal (b i - a i) =
      ENNReal.ofReal (∏ i : Fin n, (b i - a i)) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hba_nonneg i)]
  have hprod_val : ∏ i : Fin n, (b i - a i) =
      (∏ i : Fin n, ((2 ^ (d i) - 1 : ℝ) * c₁ ^ (d i))) * r ^ (∑ i : Fin n, d i) := by
    simp_rw [hba_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc ENNReal.ofReal (c * r ^ (∑ i, d i))
      = ENNReal.ofReal (|M.det| / 2) * ENNReal.ofReal (∏ i : Fin n, (b i - a i)) := by
        rw [← ENNReal.ofReal_mul (by positivity), hprod_val]
        congr 1; dsimp only [c]; ring
    _ = ENNReal.ofReal (|M.det| / 2) * volume Q := by rw [hvolQ, hprod_ofReal]
    _ ≤ ∫⁻ u in Q, ENNReal.ofReal |(L (φ u)).det| ∂volume := hlint_low
    _ = volume (G '' Q) := hjac.symm
    _ ≤ volume (ball X x r) := hvol_le

end OMA.P_mo_396196_R1_H2

theorem OMA.solution : OMA.R_mo_396196_R1.H2 :=
  OMA.P_mo_396196_R1_H2.h2_proof
