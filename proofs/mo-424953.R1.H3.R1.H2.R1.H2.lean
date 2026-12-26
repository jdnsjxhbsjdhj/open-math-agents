import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1

-- Step mo-424953.R1.H3.R1.H2.R1.H2: Smoothability of finite closed triangulated surfaces
-- Credit: @ordinarybob

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H2

open Set Topology Filter Finset
open scoped Manifold ContDiff Real Classical

/-! ### Part 1: Complex equilateral geometry and real-power maps -/

noncomputable def om : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)

lemma om_re : om.re = 1 / 2 := by
  rw [om, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]

lemma om_im : om.im = Real.sqrt 3 / 2 := by
  rw [om, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]

lemma om_norm : ‖om‖ = 1 := by
  rw [om, Complex.norm_exp_ofReal_mul_I]

lemma om_conj_mul : om * (starRingEnd ℂ) om = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, om_norm]
  norm_num

lemma om_add_conj : om + (starRingEnd ℂ) om = 1 := by
  apply Complex.ext
  · simp [om_re]; norm_num
  · simp [om_im]

lemma one_sub_om : (1 : ℂ) - om = (starRingEnd ℂ) om := by
  have h := om_add_conj
  linear_combination -h

lemma one_sub_conj_om : (1 : ℂ) - (starRingEnd ℂ) om = om := by
  have h := om_add_conj
  linear_combination -h

lemma sq_norm_bary (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * om‖ ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((a : ℂ) + (b : ℂ) * om).re = a + b / 2 := by
    simp [om_re]; ring
  have him : ((a : ℂ) + (b : ℂ) * om).im = b * Real.sqrt 3 / 2 := by
    simp [om_im]; ring
  rw [hre, him]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma bary_re (a b : ℝ) : ((a : ℂ) + (b : ℂ) * om).re = a + b / 2 := by
  simp [om_re]; ring

lemma bary_im (a b : ℝ) : ((a : ℂ) + (b : ℂ) * om).im = b * Real.sqrt 3 / 2 := by
  simp [om_im]; ring

lemma bary_conj_re (a b : ℝ) : ((a : ℂ) + (b : ℂ) * (starRingEnd ℂ) om).re = a + b / 2 := by
  simp [om_re]; ring

lemma bary_conj_im (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * (starRingEnd ℂ) om).im = -(b * Real.sqrt 3 / 2) := by
  simp [om_im]; ring

lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma bary_arg_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    0 ≤ ((a : ℂ) + (b : ℂ) * om).arg ∧ ((a : ℂ) + (b : ℂ) * om).arg ≤ Real.pi / 3 := by
  set z : ℂ := (a : ℂ) + (b : ℂ) * om
  have hzre : 0 < z.re := by rw [bary_re]; linarith
  have hzim : 0 ≤ z.im := by
    rw [bary_im]
    exact div_nonneg (mul_nonneg hb (le_of_lt sqrt3_pos)) (by norm_num)
  have hz0 : z ≠ 0 := fun h => by rw [h] at hzre; simp at hzre
  have harg_nonneg : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hzim
  have harg_lt : z.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hzre)
  refine ⟨harg_nonneg, ?_⟩
  have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hrot : z * Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I) =
      (a : ℂ) * (starRingEnd ℂ) om + (b : ℂ) := by
    have hexp : Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I) = (starRingEnd ℂ) om := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three]; simp [om_re]
      · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_three]; simp [om_im]
    rw [hexp]
    change ((a : ℂ) + (b : ℂ) * om) * (starRingEnd ℂ) om = _
    rw [add_mul, mul_assoc, om_conj_mul, mul_one]
  have hrot_im_le : (z * Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I)).im ≤ 0 := by
    rw [hrot]
    have him' : ((a : ℂ) * (starRingEnd ℂ) om + (b : ℂ)).im = -(a * (Real.sqrt 3 / 2)) := by
      simp [om_im]
    rw [him']
    have hnn : 0 ≤ a * (Real.sqrt 3 / 2) := mul_nonneg ha (div_nonneg sqrt3_pos.le (by norm_num))
    linarith
  have hrot_polar : (z * Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I)).im =
      ‖z‖ * Real.sin (z.arg - Real.pi / 3) := by
    conv_lhs => rw [hpolar]
    rw [mul_assoc, ← Complex.exp_add]
    have heq : (z.arg : ℂ) * Complex.I + ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        ((z.arg - Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  rw [hrot_polar] at hrot_im_le
  have hsin_le : Real.sin (z.arg - Real.pi / 3) ≤ 0 :=
    nonpos_of_mul_nonpos_right hrot_im_le (norm_pos_iff.mpr hz0)
  by_contra hgt
  push Not at hgt
  have hpos : 0 < Real.sin (z.arg - Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  linarith

lemma bary_arg_lt_pi_div_three {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ ((a : ℂ) + (b : ℂ) * om).arg ∧ ((a : ℂ) + (b : ℂ) * om).arg < Real.pi / 3 := by
  have hbnds := bary_arg_bounds (le_of_lt ha) hb (by linarith)
  refine ⟨hbnds.1, lt_of_le_of_ne hbnds.2 ?_⟩
  intro heq
  set z : ℂ := (a : ℂ) + (b : ℂ) * om
  have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hrot : z * Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I) =
      (a : ℂ) * (starRingEnd ℂ) om + (b : ℂ) := by
    have hexp : Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I) = (starRingEnd ℂ) om := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three]; simp [om_re]
      · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_three]; simp [om_im]
    rw [hexp]
    change ((a : ℂ) + (b : ℂ) * om) * (starRingEnd ℂ) om = _
    rw [add_mul, mul_assoc, om_conj_mul, mul_one]
  have h1 : (z * Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I)).im = 0 := by
    conv_lhs => rw [hpolar]
    rw [heq, mul_assoc, ← Complex.exp_add]
    have h0 : ((Real.pi / 3 : ℝ) : ℂ) * Complex.I + ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, mul_one]
    simp
  rw [hrot] at h1
  simp [om_im] at h1
  have hpos : 0 < a * (Real.sqrt 3 / 2) := mul_pos ha (div_pos sqrt3_pos (by norm_num))
  linarith

noncomputable def powReal (α : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp (Complex.log z * (α : ℂ))

lemma powReal_zero (α : ℝ) : powReal α 0 = 0 := by
  simp [powReal]

lemma powReal_of_ne_zero (α : ℝ) {z : ℂ} (hz : z ≠ 0) :
    powReal α z = Complex.exp (Complex.log z * (α : ℂ)) := by
  simp [powReal, hz]

lemma powReal_polar (α : ℝ) {r θ : ℝ} (hr : 0 < r) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    powReal α ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((r ^ α : ℝ) : ℂ) * Complex.exp (((α * θ : ℝ) : ℂ) * Complex.I) := by
  have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  rw [powReal_of_ne_zero α hz]
  have hexp_eq : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  rw [hexp_eq]
  have him : ((Real.log r : ℂ) + (θ : ℂ) * Complex.I).im = θ := by simp
  rw [Complex.log_exp (by rwa [him]) (by rwa [him])]
  have hmul : ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) * (α : ℂ) =
      ((Real.log r * α : ℝ) : ℂ) + ((α * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hr]

lemma norm_powReal {α : ℝ} (hα : 0 < α) (z : ℂ) : ‖powReal α z‖ = ‖z‖ ^ α := by
  by_cases hz : z = 0
  · subst hz
    simp [powReal_zero, Real.zero_rpow hα.ne']
  · rw [powReal_of_ne_zero α hz, Complex.norm_exp]
    have hre : (Complex.log z * (α : ℂ)).re = Real.log ‖z‖ * α := by
      simp [Complex.log_re]
    rw [hre, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

lemma powReal_eq_zero_iff (α : ℝ) (z : ℂ) : powReal α z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    rw [powReal_of_ne_zero α hz] at h
    exact Complex.exp_ne_zero _ h
  · intro h; subst h; exact powReal_zero α

lemma contDiff_realAffine (c₀ c₁ c₂ : ℂ) :
    ContDiff ℝ ∞ (fun z : ℂ => c₀ + (z.re : ℂ) * c₁ + (z.im : ℂ) * c₂) :=
  (contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).mul contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)

lemma contDiffAt_powReal (α : ℝ) {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (powReal α) z₀ := by
  have hne : z₀ ≠ 0 := Complex.slitPlane_ne_zero hz₀
  have hev : powReal α =ᶠ[𝓝 z₀] fun z => Complex.exp (Complex.log z * (α : ℂ)) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with z hz
    exact powReal_of_ne_zero α hz
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hlog : ContDiffAt ℂ ∞ Complex.log z₀ := Complex.contDiffAt_log hz₀
  exact ((hlog.mul contDiffAt_const).cexp).restrict_scalars ℝ

lemma continuousAt_powReal_zero {α : ℝ} (hα : 0 < α) : ContinuousAt (powReal α) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε ^ (1 / α), Real.rpow_pos_of_pos hε _, ?_⟩
  intro z hz
  rw [powReal_zero, dist_zero_right, norm_powReal hα]
  rw [dist_zero_right] at hz
  calc ‖z‖ ^ α < (ε ^ (1 / α)) ^ α :=
        Real.rpow_lt_rpow (norm_nonneg z) hz hα
    _ = ε ^ ((1 / α) * α) := (Real.rpow_mul (le_of_lt hε) _ _).symm
    _ = ε := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]

lemma continuousAt_powReal_slit {α : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.slitPlane) :
    ContinuousAt (powReal α) z₀ :=
  (contDiffAt_powReal α hz₀).continuousAt

lemma continuousOn_powReal_halfplane {α : ℝ} (hα : 0 < α) :
    ContinuousOn (powReal α) { z : ℂ | 0 ≤ z.re ∧ (z.re = 0 → z.im = 0) } := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    exact (continuousAt_powReal_zero hα).continuousWithinAt
  · have hpos : 0 < z.re := by
      rcases lt_or_eq_of_le hz.1 with hlt | heq
      · exact hlt
      · exfalso
        exact hz0 (Complex.ext heq.symm (hz.2 heq.symm))
    exact (continuousAt_powReal_slit (Or.inl hpos)).continuousWithinAt

/-! ### Part 2: Triangulated surface combinatorics and compactness -/

section Surface

variable {m : ℕ} (T : Finset (Finset (Fin m)))
  (hcard : ∀ t ∈ T, t.card = 3)
  (hlink : ∀ v : Fin m, ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩}))

abbrev Surf (T : Finset (Finset (Fin m))) : Type :=
  { x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t }

lemma surf_compact : CompactSpace (Surf T) := by
  rw [← isCompact_univ_iff]
  have hsub : IsCompact { x : Fin m → ℝ |
      (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t } := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    · have hc1 : IsClosed { x : Fin m → ℝ | ∀ v, 0 ≤ x v } := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun v : Fin m =>
          isClosed_le continuous_const (continuous_apply v)
      have hc2 : IsClosed { x : Fin m → ℝ | ∑ v, x v = 1 } :=
        isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
      have hc3 : IsClosed { x : Fin m → ℝ | ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t } := by
        have heq : { x : Fin m → ℝ | ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t } =
            ⋃ t ∈ (T : Set (Finset (Fin m))), ⋂ v ∈ (Finset.univ \ t : Finset (Fin m)),
              { x : Fin m → ℝ | x v = 0 } := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Set.mem_iInter,
            Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, ht, hx⟩
            exact ⟨t, ht, fun v hv => by_contra fun hne => hv (hx v hne)⟩
          · rintro ⟨t, ht, hx⟩
            exact ⟨t, ht, fun v hne => by_contra fun hv => hne (hx v hv)⟩
        rw [heq]
        exact T.finite_toSet.isClosed_biUnion fun t _ =>
          isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const
      exact hc1.inter (hc2.inter hc3)
    · intro x ⟨hnn, hsum, _⟩ v _
      refine ⟨hnn v, ?_⟩
      have hle : x v ≤ ∑ u : Fin m, x u :=
        Finset.single_le_sum (fun u _ => hnn u) (Finset.mem_univ v)
      linarith
  exact isCompact_iff_isCompact_univ.mp hsub

noncomputable def linkDeg (v : Fin m) : ℕ :=
  (hlink v).choose

lemma linkDeg_ge (v : Fin m) : 3 ≤ linkDeg T hlink v :=
  (hlink v).choose_spec.choose

noncomputable def linkCyc (v : Fin m) : Fin (linkDeg T hlink v) → Fin m :=
  (hlink v).choose_spec.choose_spec.choose

lemma linkCyc_inj (v : Fin m) : Function.Injective (linkCyc T hlink v) :=
  (hlink v).choose_spec.choose_spec.choose_spec.1

lemma linkCyc_ne (v : Fin m) (k : Fin (linkDeg T hlink v)) : linkCyc T hlink v k ≠ v :=
  (hlink v).choose_spec.choose_spec.choose_spec.2.1 k

def cycNext {d : ℕ} (hd : 0 < d) (k : Fin d) : Fin d :=
  ⟨(k.val + 1) % d, Nat.mod_lt _ hd⟩

def cycPrev {d : ℕ} (hd : 0 < d) (k : Fin d) : Fin d :=
  ⟨(k.val + d - 1) % d, Nat.mod_lt _ hd⟩

lemma cycNext_prev {d : ℕ} (hd : 0 < d) (k : Fin d) :
    cycNext hd (cycPrev hd k) = k := by
  apply Fin.ext
  dsimp [cycNext, cycPrev]
  have hk := k.2
  by_cases h0 : k.val = 0
  · simp [h0, Nat.sub_add_cancel hd]
  · have h1 : (k.val + d - 1) % d = k.val - 1 := by
      have : k.val + d - 1 = (k.val - 1) + d := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk]

lemma cycPrev_next {d : ℕ} (hd : 0 < d) (k : Fin d) :
    cycPrev hd (cycNext hd k) = k := by
  apply Fin.ext
  dsimp [cycNext, cycPrev]
  have hk := k.2
  by_cases hlast : k.val + 1 = d
  · simp [hlast, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
    omega
  · have h1 : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : k.val + 1 + d - 1 = k.val + d := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

lemma cycNext_ne_self {d : ℕ} (hd : 3 ≤ d) (k : Fin d) :
    cycNext (by omega) k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cycNext] at hv
  have hk := k.2
  by_cases hlast : k.val + 1 = d
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma cycPrev_ne_self {d : ℕ} (hd : 3 ≤ d) (k : Fin d) :
    cycPrev (by omega) k ≠ k := by
  intro h
  have := congrArg (cycNext (by omega)) h
  rw [cycNext_prev] at this
  exact cycNext_ne_self hd k this.symm

lemma cycPrev_ne_next {d : ℕ} (hd : 3 ≤ d) (k : Fin d) :
    cycPrev (by omega) k ≠ cycNext (by omega) k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cycPrev, cycNext] at hv
  have hk := k.2
  by_cases h0 : k.val = 0
  · rw [h0] at hv
    simp only [Nat.zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega : d - 1 < d), Nat.mod_eq_of_lt (by omega : 1 < d)] at hv
    omega
  · by_cases hlast : k.val + 1 = d
    · have h1 : (k.val + d - 1) % d = k.val - 1 := by
        rw [show k.val + d - 1 = (k.val - 1) + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, hlast, Nat.mod_self] at hv; omega
    · have h1 : (k.val + d - 1) % d = k.val - 1 := by
        rw [show k.val + d - 1 = (k.val - 1) + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma cycNext_cycNext_ne {d : ℕ} (hd : 3 ≤ d) (k : Fin d) :
    cycNext (by omega) (cycNext (by omega) k) ≠ k := by
  intro h
  have hprev := congrArg (cycPrev (by omega)) h
  rw [cycPrev_next] at hprev
  exact cycPrev_ne_next hd k hprev.symm

noncomputable def linkTri (v : Fin m) (k : Fin (linkDeg T hlink v)) : Finset (Fin m) :=
  {v, linkCyc T hlink v k, linkCyc T hlink v (cycNext (by have := linkDeg_ge T hlink v; omega) k)}

lemma mem_T_iff_linkTri (v : Fin m) (t : Finset (Fin m)) :
    (t ∈ T ∧ v ∈ t) ↔ ∃ k : Fin (linkDeg T hlink v), t = linkTri T hlink v k :=
  (hlink v).choose_spec.choose_spec.choose_spec.2.2 t

lemma linkTri_mem (v : Fin m) (k : Fin (linkDeg T hlink v)) : linkTri T hlink v k ∈ T :=
  ((mem_T_iff_linkTri T hlink v (linkTri T hlink v k)).mpr ⟨k, rfl⟩).1

def IsEdge (u v : Fin m) : Prop := u ≠ v ∧ ∃ t ∈ T, u ∈ t ∧ v ∈ t

lemma isEdge_exists_idx {u v : Fin m} (he : IsEdge T u v) :
    ∃ j : Fin (linkDeg T hlink u), linkCyc T hlink u j = v := by
  obtain ⟨hne, t, htT, hu, hv⟩ := he
  obtain ⟨k, rfl⟩ := (mem_T_iff_linkTri T hlink u t).mp ⟨htT, hu⟩
  simp only [linkTri, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | h1 | h2
  · exact absurd rfl hne
  · exact ⟨k, h1.symm⟩
  · exact ⟨cycNext _ k, h2.symm⟩

noncomputable def edgeIdx {u v : Fin m} (he : IsEdge T u v) : Fin (linkDeg T hlink u) :=
  (isEdge_exists_idx T hlink he).choose

lemma edgeIdx_spec {u v : Fin m} (he : IsEdge T u v) :
    linkCyc T hlink u (edgeIdx T hlink he) = v :=
  (isEdge_exists_idx T hlink he).choose_spec

noncomputable def edgeW1 {u v : Fin m} (he : IsEdge T u v) : Fin m :=
  linkCyc T hlink u (cycNext (by have := linkDeg_ge T hlink u; omega) (edgeIdx T hlink he))

noncomputable def edgeW2 {u v : Fin m} (he : IsEdge T u v) : Fin m :=
  linkCyc T hlink u (cycPrev (by have := linkDeg_ge T hlink u; omega) (edgeIdx T hlink he))

lemma edge_tri1_mem {u v : Fin m} (he : IsEdge T u v) :
    ({u, v, edgeW1 T hlink he} : Finset (Fin m)) ∈ T := by
  have h := linkTri_mem T hlink u (edgeIdx T hlink he)
  rwa [linkTri, edgeIdx_spec] at h

lemma edge_tri2_mem {u v : Fin m} (he : IsEdge T u v) :
    ({u, v, edgeW2 T hlink he} : Finset (Fin m)) ∈ T := by
  have hd : 0 < linkDeg T hlink u := by have := linkDeg_ge T hlink u; omega
  have h := linkTri_mem T hlink u (cycPrev hd (edgeIdx T hlink he))
  rw [linkTri, cycNext_prev, edgeIdx_spec] at h
  have hcomm : ({u, linkCyc T hlink u (cycPrev hd (edgeIdx T hlink he)), v} : Finset (Fin m)) =
      {u, v, edgeW2 T hlink he} := by
    unfold edgeW2
    ext x; simp; tauto
  rwa [hcomm] at h

lemma edge_distinct {u v : Fin m} (he : IsEdge T u v) :
    u ≠ v ∧ u ≠ edgeW1 T hlink he ∧ u ≠ edgeW2 T hlink he ∧
    v ≠ edgeW1 T hlink he ∧ v ≠ edgeW2 T hlink he ∧
    edgeW1 T hlink he ≠ edgeW2 T hlink he := by
  have hd := linkDeg_ge T hlink u
  have hinj := linkCyc_inj T hlink u
  refine ⟨he.1, (linkCyc_ne T hlink u _).symm, (linkCyc_ne T hlink u _).symm, ?_, ?_, ?_⟩
  · intro h
    exact cycNext_ne_self hd _ (hinj ((edgeIdx_spec T hlink he).trans h)).symm
  · intro h
    exact cycPrev_ne_self hd _ (hinj ((edgeIdx_spec T hlink he).trans h)).symm
  · exact fun h => cycPrev_ne_next hd _ (hinj h).symm

lemma edge_only_two_tris {u v : Fin m} (he : IsEdge T u v) {t : Finset (Fin m)}
    (ht : t ∈ T) (hu : u ∈ t) (hv : v ∈ t) :
    t = {u, v, edgeW1 T hlink he} ∨ t = {u, v, edgeW2 T hlink he} := by
  obtain ⟨k, rfl⟩ := (mem_T_iff_linkTri T hlink u t).mp ⟨ht, hu⟩
  have hd : 0 < linkDeg T hlink u := by have := linkDeg_ge T hlink u; omega
  simp only [linkTri, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | h1 | h2
  · exact absurd rfl he.1
  · have hk : k = edgeIdx T hlink he :=
      linkCyc_inj T hlink u (h1.symm.trans (edgeIdx_spec T hlink he).symm)
    left
    subst hk
    simp [linkTri, edgeIdx_spec, edgeW1]
  · have hk : cycNext hd k = edgeIdx T hlink he :=
      linkCyc_inj T hlink u (h2.symm.trans (edgeIdx_spec T hlink he).symm)
    have hk' : k = cycPrev hd (edgeIdx T hlink he) := by
      rw [← hk, cycPrev_next]
    right
    subst hk'
    rw [linkTri, cycNext_prev, edgeIdx_spec]
    ext x; simp [edgeW2]; tauto

lemma edge_symm {u v : Fin m} (he : IsEdge T u v) : IsEdge T v u :=
  ⟨he.1.symm, let ⟨t, ht, hu, hv⟩ := he.2; ⟨t, ht, hv, hu⟩⟩

lemma edge_opp_symm {u v : Fin m} (he : IsEdge T u v) :
    (edgeW1 T hlink (edge_symm T he) = edgeW2 T hlink he ∧
     edgeW2 T hlink (edge_symm T he) = edgeW1 T hlink he) ∨
    (edgeW1 T hlink (edge_symm T he) = edgeW1 T hlink he ∧
     edgeW2 T hlink (edge_symm T he) = edgeW2 T hlink he) := by
  have he' := edge_symm T he
  have h1 := edge_tri1_mem T hlink he'
  have h2 := edge_tri2_mem T hlink he'
  have hd1 := edge_distinct T hlink he
  have hd2 := edge_distinct T hlink he'
  have hm1 := edge_only_two_tris T hlink he h1 (by simp) (by simp)
  have hm2 := edge_only_two_tris T hlink he h2 (by simp) (by simp)
  have hw1 : edgeW1 T hlink he' = edgeW1 T hlink he ∨ edgeW1 T hlink he' = edgeW2 T hlink he := by
    rcases hm1 with h | h
    · left
      have hmem : edgeW1 T hlink he' ∈ ({u, v, edgeW1 T hlink he} : Finset (Fin m)) := by
        rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' | h'
      · exact absurd h'.symm hd2.2.2.2.1
      · exact absurd h'.symm hd2.2.1
      · exact h'
    · right
      have hmem : edgeW1 T hlink he' ∈ ({u, v, edgeW2 T hlink he} : Finset (Fin m)) := by
        rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' | h'
      · exact absurd h'.symm hd2.2.2.2.1
      · exact absurd h'.symm hd2.2.1
      · exact h'
  have hw2 : edgeW2 T hlink he' = edgeW1 T hlink he ∨ edgeW2 T hlink he' = edgeW2 T hlink he := by
    rcases hm2 with h | h
    · left
      have hmem : edgeW2 T hlink he' ∈ ({u, v, edgeW1 T hlink he} : Finset (Fin m)) := by
        rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' | h'
      · exact absurd h'.symm hd2.2.2.2.2.1
      · exact absurd h'.symm hd2.2.2.1
      · exact h'
    · right
      have hmem : edgeW2 T hlink he' ∈ ({u, v, edgeW2 T hlink he} : Finset (Fin m)) := by
        rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' | h'
      · exact absurd h'.symm hd2.2.2.2.2.1
      · exact absurd h'.symm hd2.2.2.1
      · exact h'
  rcases hw1 with h1' | h1' <;> rcases hw2 with h2' | h2'
  · exact absurd (h1'.trans h2'.symm) hd2.2.2.2.2.2
  · exact Or.inr ⟨h1', h2'⟩
  · exact Or.inl ⟨h1', h2'⟩
  · exact absurd (h1'.trans h2'.symm) hd2.2.2.2.2.2

lemma surf_sum_of_supp {x : Surf T} {t : Finset (Fin m)} (ht : ∀ v, x.1 v ≠ 0 → v ∈ t) :
    ∑ v ∈ t, x.1 v = 1 := by
  trans (∑ v : Fin m, x.1 v)
  · apply Finset.sum_subset (Finset.subset_univ t)
    intro v _ hv
    by_contra hne
    exact hv (ht v hne)
  · exact x.2.2.1

lemma surf_edge_dichotomy {u v : Fin m} (he : IsEdge T u v) {x : Surf T}
    (hu : 0 < x.1 u) (hv : 0 < x.1 v) :
    (∀ w, w ∉ ({u, v, edgeW1 T hlink he} : Finset (Fin m)) → x.1 w = 0) ∨
    (∀ w, w ∉ ({u, v, edgeW2 T hlink he} : Finset (Fin m)) → x.1 w = 0) := by
  obtain ⟨t, htT, hsupp⟩ := x.2.2.2
  have hu' : u ∈ t := hsupp u (ne_of_gt hu)
  have hv' : v ∈ t := hsupp v (ne_of_gt hv)
  rcases edge_only_two_tris T hlink he htT hu' hv' with rfl | rfl
  · left; intro w hw; by_contra hne; exact hw (hsupp w hne)
  · right; intro w hw; by_contra hne; exact hw (hsupp w hne)

lemma surf_edge_sum_and_zero {u v : Fin m} (he : IsEdge T u v) {x : Surf T}
    (hu : 0 < x.1 u) (hv : 0 < x.1 v) :
    (x.1 (edgeW1 T hlink he) = 0 ∨ x.1 (edgeW2 T hlink he) = 0) ∧
    x.1 u + x.1 v + x.1 (edgeW1 T hlink he) + x.1 (edgeW2 T hlink he) = 1 := by
  have hd := edge_distinct T hlink he
  rcases surf_edge_dichotomy T hlink he hu hv with h1 | h2
  · have hw2 : x.1 (edgeW2 T hlink he) = 0 := by
      apply h1
      simp [hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm]
    have hsum := surf_sum_of_supp T (t := {u, v, edgeW1 T hlink he}) (fun w hne => by_contra fun hn => hne (h1 w hn))
    rw [Finset.sum_insert (by simp [hd.1, hd.2.1]), Finset.sum_insert (by simp [hd.2.2.2.1]),
      Finset.sum_singleton] at hsum
    exact ⟨Or.inr hw2, by linarith⟩
  · have hw1 : x.1 (edgeW1 T hlink he) = 0 := by
      apply h2
      simp [hd.2.1.symm, hd.2.2.2.1.symm, hd.2.2.2.2.2]
    have hsum := surf_sum_of_supp T (t := {u, v, edgeW2 T hlink he}) (fun w hne => by_contra fun hn => hne (h2 w hn))
    rw [Finset.sum_insert (by simp [hd.1, hd.2.2.1]), Finset.sum_insert (by simp [hd.2.2.2.2.1]),
      Finset.sum_singleton] at hsum
    exact ⟨Or.inl hw1, by linarith⟩

/-! ### Part 3: Edge charts (open rhombus in `ℂ`) -/

def rhombSet : Set ℂ :=
  { z : ℂ | |z.im| / Real.sqrt 3 < z.re ∧ z.re + |z.im| / Real.sqrt 3 < 1 }

lemma isOpen_rhombSet : IsOpen rhombSet := by
  have h1 : Continuous (fun z : ℂ => |z.im| / Real.sqrt 3) :=
    (continuous_abs.comp Complex.continuous_im).div_const _
  exact (isOpen_lt h1 Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.add h1) continuous_const)

lemma rhombSet_re_pos {z : ℂ} (hz : z ∈ rhombSet) : 0 < z.re := by
  have hnn : 0 ≤ |z.im| / Real.sqrt 3 := div_nonneg (abs_nonneg _) (le_of_lt sqrt3_pos)
  linarith [hz.1]

lemma rhombSet_re_lt_one {z : ℂ} (hz : z ∈ rhombSet) : z.re < 1 := by
  have hnn : 0 ≤ |z.im| / Real.sqrt 3 := div_nonneg (abs_nonneg _) (le_of_lt sqrt3_pos)
  linarith [hz.2]

lemma rhombSet_arg_lt {z : ℂ} (hz : z ∈ rhombSet) :
    -(Real.pi / 3) < z.arg ∧ z.arg < Real.pi / 3 := by
  have hs3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  by_cases him : 0 ≤ z.im
  · have ha : 0 < z.re - z.im / Real.sqrt 3 := by
      have h1 := hz.1
      rw [abs_of_nonneg him] at h1
      linarith
    have hb : 0 ≤ 2 * z.im / Real.sqrt 3 := div_nonneg (by linarith) (le_of_lt sqrt3_pos)
    have hzeq : z = ((z.re - z.im / Real.sqrt 3 : ℝ) : ℂ) + ((2 * z.im / Real.sqrt 3 : ℝ) : ℂ) * om := by
      apply Complex.ext
      · rw [bary_re]; field_simp; ring
      · rw [bary_im]; field_simp
    rw [hzeq]
    have hbnd := bary_arg_lt_pi_div_three ha hb
    exact ⟨by linarith [Real.pi_pos], hbnd.2⟩
  · push Not at him
    have ha : 0 < z.re + z.im / Real.sqrt 3 := by
      have h1 := hz.1
      rw [abs_of_neg him, neg_div] at h1
      linarith
    have hb : 0 ≤ -(2 * z.im / Real.sqrt 3) := by
      have h1 : 0 ≤ -z.im := by linarith
      have h2 : 0 ≤ 2 * (-z.im) / Real.sqrt 3 := div_nonneg (by linarith) (le_of_lt sqrt3_pos)
      rw [mul_neg, neg_div] at h2
      linarith
    have hzeq : (starRingEnd ℂ) z =
        ((z.re + z.im / Real.sqrt 3 : ℝ) : ℂ) + ((-(2 * z.im / Real.sqrt 3) : ℝ) : ℂ) * om := by
      apply Complex.ext
      · rw [bary_re]; simp; field_simp; ring
      · rw [bary_im]; simp; field_simp
    have hbnd := bary_arg_lt_pi_div_three ha hb
    rw [← hzeq] at hbnd
    have harg_conj : ((starRingEnd ℂ) z).arg = -z.arg := by
      rw [Complex.arg_conj, if_neg]
      intro hpi
      have hzre := rhombSet_re_pos hz
      have hle : z.re ≤ 0 := (Complex.arg_eq_pi_iff.mp hpi).1.le
      linarith
    rw [harg_conj] at hbnd
    exact ⟨by linarith, by linarith [Real.pi_pos]⟩

noncomputable def edgeToFun {u v : Fin m} (he : IsEdge T u v) (x : Surf T) : ℂ :=
  (x.1 v : ℂ) + (x.1 (edgeW1 T hlink he) : ℂ) * om +
    (x.1 (edgeW2 T hlink he) : ℂ) * (starRingEnd ℂ) om

noncomputable def edgeInvCoords {u v : Fin m} (he : IsEdge T u v) (z : ℂ) (w : Fin m) : ℝ :=
  if w = u then 1 - z.re - |z.im| / Real.sqrt 3
  else if w = v then z.re - |z.im| / Real.sqrt 3
  else if w = edgeW1 T hlink he then max 0 (2 * z.im / Real.sqrt 3)
  else if w = edgeW2 T hlink he then max 0 (-(2 * z.im / Real.sqrt 3))
  else 0

lemma edgeInvCoords_mem {u v : Fin m} (he : IsEdge T u v) {z : ℂ} (hz : z ∈ rhombSet) :
    (∀ w, 0 ≤ edgeInvCoords T hlink he z w) ∧
    (∑ w, edgeInvCoords T hlink he z w = 1) ∧
    ∃ t ∈ T, ∀ w, edgeInvCoords T hlink he z w ≠ 0 → w ∈ t := by
  have hd := edge_distinct T hlink he
  have h1 := hz.1
  have h2 := hz.2
  have hs3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  have hnn : ∀ w, 0 ≤ edgeInvCoords T hlink he z w := by
    intro w
    unfold edgeInvCoords
    split_ifs
    · linarith
    · linarith
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_rfl
  have hsum : ∑ w : Fin m, edgeInvCoords T hlink he z w = 1 := by
    let S : Finset (Fin m) := {u, v, edgeW1 T hlink he, edgeW2 T hlink he}
    have hsub : ∑ w : Fin m, edgeInvCoords T hlink he z w = ∑ w ∈ S, edgeInvCoords T hlink he z w := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro w _ hw
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [edgeInvCoords, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    rw [hsub]
    rw [Finset.sum_insert (by simp [hd.1, hd.2.1, hd.2.2.1]),
      Finset.sum_insert (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
      Finset.sum_insert (by simp [hd.2.2.2.2.2]), Finset.sum_singleton]
    simp only [edgeInvCoords, ite_true, hd.1.symm, hd.2.1.symm, hd.2.2.1.symm,
      hd.2.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm, ite_false]
    by_cases him : 0 ≤ z.im
    · have hpos : 0 ≤ 2 * z.im / Real.sqrt 3 := div_nonneg (by linarith) (le_of_lt sqrt3_pos)
      rw [abs_of_nonneg him, max_eq_right hpos, max_eq_left (by linarith)]
      ring
    · push Not at him
      have hneg : 2 * z.im / Real.sqrt 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt sqrt3_pos)
      rw [abs_of_neg him, max_eq_left hneg, max_eq_right (by linarith)]
      ring
  refine ⟨hnn, hsum, ?_⟩
  by_cases him : 0 ≤ z.im
  · refine ⟨{u, v, edgeW1 T hlink he}, edge_tri1_mem T hlink he, fun w hne => ?_⟩
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hne
    simp only [edgeInvCoords, hnot.1, hnot.2.1, hnot.2.2, ite_false]
    split_ifs
    · exact max_eq_left (by
        have : 0 ≤ 2 * z.im / Real.sqrt 3 := div_nonneg (by linarith) (le_of_lt sqrt3_pos)
        linarith)
    · rfl
  · push Not at him
    refine ⟨{u, v, edgeW2 T hlink he}, edge_tri2_mem T hlink he, fun w hne => ?_⟩
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hne
    simp only [edgeInvCoords, hnot.1, hnot.2.1, ite_false]
    split_ifs
    · exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt sqrt3_pos))
    · exact absurd ‹w = edgeW2 T hlink he› hnot.2.2
    · rfl

noncomputable def edgeInvFun {u v : Fin m} (he : IsEdge T u v) (z : ℂ) : Surf T :=
  if hz : z ∈ rhombSet then
    ⟨edgeInvCoords T hlink he z, edgeInvCoords_mem T hlink he hz⟩
  else
    ⟨fun w => if w = u then (1 : ℝ) else 0, by
      refine ⟨fun w => by by_cases hwu : w = u <;> simp [hwu], by simp, ?_⟩
      obtain ⟨t, htT, hu, _⟩ := he.2
      exact ⟨t, htT, fun w hne => by
        by_cases hwu : w = u
        · exact hwu ▸ hu
        · simp [hwu] at hne⟩⟩

noncomputable def edgeChart {u v : Fin m} (he : IsEdge T u v) :
    OpenPartialHomeomorph (Surf T) ℂ where
  toFun := edgeToFun T hlink he
  invFun := edgeInvFun T hlink he
  source := { x : Surf T | 0 < x.1 u ∧ 0 < x.1 v }
  target := rhombSet
  map_source' := by
    intro x ⟨hu, hv⟩
    obtain ⟨hz0, hsum⟩ := surf_edge_sum_and_zero T hlink he hu hv
    have hs3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
    rcases hz0 with hw1 | hw2
    · have hre : (edgeToFun T hlink he x).re = x.1 v + x.1 (edgeW2 T hlink he) / 2 := by
        simp [edgeToFun, hw1, om_re]; ring
      have him : (edgeToFun T hlink he x).im = -(x.1 (edgeW2 T hlink he) * Real.sqrt 3 / 2) := by
        simp [edgeToFun, hw1, om_im]; ring
      have habs : |(edgeToFun T hlink he x).im| / Real.sqrt 3 = x.1 (edgeW2 T hlink he) / 2 := by
        rw [him, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (x.2.1 _) (le_of_lt sqrt3_pos)) (by norm_num))]
        field_simp
      exact ⟨by rw [hre, habs]; linarith, by rw [hre, habs]; linarith⟩
    · have hre : (edgeToFun T hlink he x).re = x.1 v + x.1 (edgeW1 T hlink he) / 2 := by
        simp [edgeToFun, hw2, om_re]; ring
      have him : (edgeToFun T hlink he x).im = x.1 (edgeW1 T hlink he) * Real.sqrt 3 / 2 := by
        simp [edgeToFun, hw2, om_im]; ring
      have habs : |(edgeToFun T hlink he x).im| / Real.sqrt 3 = x.1 (edgeW1 T hlink he) / 2 := by
        rw [him, abs_of_nonneg (div_nonneg (mul_nonneg (x.2.1 _) (le_of_lt sqrt3_pos)) (by norm_num))]
        field_simp
      exact ⟨by rw [hre, habs]; linarith, by rw [hre, habs]; linarith⟩
  map_target' := by
    intro z hz
    have hd := edge_distinct T hlink he
    simp only [edgeInvFun, dif_pos hz, Set.mem_ofPred_eq, edgeInvCoords, ite_true, hd.1.symm, ite_false]
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  left_inv' := by
    intro x ⟨hu, hv⟩
    have hmap : edgeToFun T hlink he x ∈ rhombSet := by
      obtain ⟨hz0, hsum⟩ := surf_edge_sum_and_zero T hlink he hu hv
      have hs3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
      rcases hz0 with hw1 | hw2
      · have hre : (edgeToFun T hlink he x).re = x.1 v + x.1 (edgeW2 T hlink he) / 2 := by
          simp [edgeToFun, hw1, om_re]; ring
        have him : (edgeToFun T hlink he x).im = -(x.1 (edgeW2 T hlink he) * Real.sqrt 3 / 2) := by
          simp [edgeToFun, hw1, om_im]; ring
        have habs : |(edgeToFun T hlink he x).im| / Real.sqrt 3 = x.1 (edgeW2 T hlink he) / 2 := by
          rw [him, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (x.2.1 _) (le_of_lt sqrt3_pos)) (by norm_num))]
          field_simp
        exact ⟨by rw [hre, habs]; linarith, by rw [hre, habs]; linarith⟩
      · have hre : (edgeToFun T hlink he x).re = x.1 v + x.1 (edgeW1 T hlink he) / 2 := by
          simp [edgeToFun, hw2, om_re]; ring
        have him : (edgeToFun T hlink he x).im = x.1 (edgeW1 T hlink he) * Real.sqrt 3 / 2 := by
          simp [edgeToFun, hw2, om_im]; ring
        have habs : |(edgeToFun T hlink he x).im| / Real.sqrt 3 = x.1 (edgeW1 T hlink he) / 2 := by
          rw [him, abs_of_nonneg (div_nonneg (mul_nonneg (x.2.1 _) (le_of_lt sqrt3_pos)) (by norm_num))]
          field_simp
        exact ⟨by rw [hre, habs]; linarith, by rw [hre, habs]; linarith⟩
    apply Subtype.ext
    funext w
    simp only [edgeInvFun, dif_pos hmap]
    obtain ⟨hz0, hsum⟩ := surf_edge_sum_and_zero T hlink he hu hv
    have hdich := surf_edge_dichotomy T hlink he hu hv
    have hs3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
    have hd := edge_distinct T hlink he
    rcases hz0 with hw1 | hw2
    · have hre : (edgeToFun T hlink he x).re = x.1 v + x.1 (edgeW2 T hlink he) / 2 := by
        simp [edgeToFun, hw1, om_re]; ring
      have him : (edgeToFun T hlink he x).im = -(x.1 (edgeW2 T hlink he) * Real.sqrt 3 / 2) := by
        simp [edgeToFun, hw1, om_im]; ring
      have habs : |(edgeToFun T hlink he x).im| / Real.sqrt 3 = x.1 (edgeW2 T hlink he) / 2 := by
        rw [him, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (x.2.1 _) (le_of_lt sqrt3_pos)) (by norm_num))]
        field_simp
      have h2im : 2 * (edgeToFun T hlink he x).im / Real.sqrt 3 = -x.1 (edgeW2 T hlink he) := by
        rw [him]; field_simp
      unfold edgeInvCoords
      split_ifs with hwu hwv hww1 hww2
      · subst hwu; rw [hre, habs]; linarith
      · subst hwv; rw [hre, habs]; linarith
      · subst hww1; rw [h2im, hw1, max_eq_left (by linarith [x.2.1 (edgeW2 T hlink he)])]
      · subst hww2; rw [h2im, neg_neg, max_eq_right (x.2.1 _)]
      · symm
        rcases hdich with h1 | h2
        · exact h1 w (by simp [hwu, hwv, hww1])
        · exact h2 w (by simp [hwu, hwv, hww2])
    · have hre : (edgeToFun T hlink he x).re = x.1 v + x.1 (edgeW1 T hlink he) / 2 := by
        simp [edgeToFun, hw2, om_re]; ring
      have him : (edgeToFun T hlink he x).im = x.1 (edgeW1 T hlink he) * Real.sqrt 3 / 2 := by
        simp [edgeToFun, hw2, om_im]; ring
      have habs : |(edgeToFun T hlink he x).im| / Real.sqrt 3 = x.1 (edgeW1 T hlink he) / 2 := by
        rw [him, abs_of_nonneg (div_nonneg (mul_nonneg (x.2.1 _) (le_of_lt sqrt3_pos)) (by norm_num))]
        field_simp
      have h2im : 2 * (edgeToFun T hlink he x).im / Real.sqrt 3 = x.1 (edgeW1 T hlink he) := by
        rw [him]; field_simp
      unfold edgeInvCoords
      split_ifs with hwu hwv hww1 hww2
      · subst hwu; rw [hre, habs]; linarith
      · subst hwv; rw [hre, habs]; linarith
      · subst hww1; rw [h2im, max_eq_right (x.2.1 _)]
      · subst hww2; rw [h2im, hw2, max_eq_left (by linarith [x.2.1 (edgeW1 T hlink he)])]
      · symm
        rcases hdich with h1 | h2
        · exact h1 w (by simp [hwu, hwv, hww1])
        · exact h2 w (by simp [hwu, hwv, hww2])
  right_inv' := by
    intro z hz
    have hd := edge_distinct T hlink he
    have hs3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
    simp only [edgeToFun, edgeInvFun, dif_pos hz, edgeInvCoords,
      hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm,
      ite_true, ite_false]
    apply Complex.ext
    · by_cases him : 0 ≤ z.im
      · have hp : 0 ≤ 2 * z.im / Real.sqrt 3 := div_nonneg (by linarith) (le_of_lt sqrt3_pos)
        rw [abs_of_nonneg him, max_eq_right hp, max_eq_left (by linarith)]
        simp [om_re]; field_simp; ring
      · push Not at him
        have hn : 2 * z.im / Real.sqrt 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt sqrt3_pos)
        rw [abs_of_neg him, max_eq_left hn, max_eq_right (by linarith)]
        simp [om_re]; field_simp; ring
    · by_cases him : 0 ≤ z.im
      · have hp : 0 ≤ 2 * z.im / Real.sqrt 3 := div_nonneg (by linarith) (le_of_lt sqrt3_pos)
        rw [max_eq_right hp, max_eq_left (by linarith)]
        simp [om_im]; field_simp
      · push Not at him
        have hn : 2 * z.im / Real.sqrt 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt sqrt3_pos)
        rw [max_eq_left hn, max_eq_right (by linarith)]
        simp [om_im]; field_simp
  open_source := by
    have hcu : Continuous (fun x : Surf T => x.1 u) := (continuous_apply u).comp continuous_subtype_val
    have hcv : Continuous (fun x : Surf T => x.1 v) := (continuous_apply v).comp continuous_subtype_val
    exact (isOpen_lt continuous_const hcu).inter (isOpen_lt continuous_const hcv)
  open_target := isOpen_rhombSet
  continuousOn_toFun := by
    have hc : Continuous (edgeToFun T hlink he) := by
      unfold edgeToFun
      have h1 : Continuous (fun x : Surf T => (x.1 v : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_apply v).comp continuous_subtype_val)
      have h2 : Continuous (fun x : Surf T => (x.1 (edgeW1 T hlink he) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_subtype_val)
      have h3 : Continuous (fun x : Surf T => (x.1 (edgeW2 T hlink he) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_subtype_val)
      exact (h1.add (h2.mul continuous_const)).add (h3.mul continuous_const)
    exact hc.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun w => ?_
    have heq : (fun a : rhombSet => (edgeInvFun T hlink he a.1).1 w) =
        fun a : rhombSet => edgeInvCoords T hlink he a.1 w := by
      funext a
      simp [edgeInvFun]
    change Continuous (fun a : rhombSet => (edgeInvFun T hlink he a.1).1 w)
    rw [heq]
    unfold edgeInvCoords
    split_ifs
    · exact ((continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)).sub
        ((continuous_abs.comp (Complex.continuous_im.comp continuous_subtype_val)).div_const _))
    · exact ((Complex.continuous_re.comp continuous_subtype_val).sub
        ((continuous_abs.comp (Complex.continuous_im.comp continuous_subtype_val)).div_const _))
    · exact (continuous_const.max ((continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)).div_const _))
    · exact (continuous_const.max (((continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)).div_const _).neg))
    · exact continuous_const

lemma edgeChart_symm_val {u v : Fin m} (he : IsEdge T u v) {z : ℂ} (hz : z ∈ rhombSet) (w : Fin m) :
    ((edgeChart T hlink he).symm z).1 w = edgeInvCoords T hlink he z w := by
  change (edgeInvFun T hlink he z).1 w = edgeInvCoords T hlink he z w
  simp [edgeInvFun, hz]

/-! ### Part 4: Vertex charts (conformal power map to open disk in `ℂ`) -/

noncomputable def vertRad (v : Fin m) : ℝ :=
  (1 / 3 : ℝ) ^ ((6 : ℝ) / (linkDeg T hlink v : ℝ))

lemma vertRad_pos (v : Fin m) : 0 < vertRad T hlink v :=
  Real.rpow_pos_of_pos (by norm_num) _

noncomputable def sectorRot (d : ℕ) (k : Fin d) : ℂ :=
  Complex.exp (((2 * Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)

lemma norm_sectorRot (d : ℕ) (k : Fin d) : ‖sectorRot d k‖ = 1 := by
  rw [sectorRot, Complex.norm_exp_ofReal_mul_I]

noncomputable def sectorCoord (v : Fin m) (k : Fin (linkDeg T hlink v)) (x : Surf T) : ℂ :=
  let hd : 0 < linkDeg T hlink v := by have := linkDeg_ge T hlink v; omega
  (x.1 (linkCyc T hlink v k) : ℂ) + (x.1 (linkCyc T hlink v (cycNext hd k)) : ℂ) * om

noncomputable def sectorMap (v : Fin m) (k : Fin (linkDeg T hlink v)) (x : Surf T) : ℂ :=
  sectorRot (linkDeg T hlink v) k *
    powReal ((6 : ℝ) / (linkDeg T hlink v : ℝ)) (sectorCoord T hlink v k x)

def vertSectorClosed (v : Fin m) (k : Fin (linkDeg T hlink v)) : Set (Surf T) :=
  let hd : 0 < linkDeg T hlink v := by have := linkDeg_ge T hlink v; omega
  { x : Surf T |
    (∀ u, u ∉ linkTri T hlink v k → x.1 u = 0) ∧
    (x.1 (linkCyc T hlink v k)) ^ 2 +
      x.1 (linkCyc T hlink v k) * x.1 (linkCyc T hlink v (cycNext hd k)) +
      (x.1 (linkCyc T hlink v (cycNext hd k))) ^ 2 ≤ 1 / 9 }

def vertClosed (v : Fin m) : Set (Surf T) :=
  ⋃ k : Fin (linkDeg T hlink v), vertSectorClosed T hlink v k

lemma isClosed_vertSectorClosed (v : Fin m) (k : Fin (linkDeg T hlink v)) :
    IsClosed (vertSectorClosed T hlink v k) := by
  have hc1 : IsClosed { x : Surf T | ∀ u, u ∉ linkTri T hlink v k → x.1 u = 0 } := by
    have heq : { x : Surf T | ∀ u, u ∉ linkTri T hlink v k → x.1 u = 0 } =
        ⋂ u ∈ (Finset.univ \ linkTri T hlink v k : Finset (Fin m)), { x : Surf T | x.1 u = 0 } := by
      ext x; simp
    rw [heq]
    exact isClosed_biInter fun u _ =>
      isClosed_eq ((continuous_apply u).comp continuous_subtype_val) continuous_const
  have ha : Continuous (fun x : Surf T => x.1 (linkCyc T hlink v k)) :=
    (continuous_apply _).comp continuous_subtype_val
  have hb : Continuous (fun x : Surf T => x.1 (linkCyc T hlink v (cycNext (by have := linkDeg_ge T hlink v; omega) k))) :=
    (continuous_apply _).comp continuous_subtype_val
  have hc2 : IsClosed { x : Surf T |
      (x.1 (linkCyc T hlink v k)) ^ 2 +
      x.1 (linkCyc T hlink v k) * x.1 (linkCyc T hlink v (cycNext (by have := linkDeg_ge T hlink v; omega) k)) +
      (x.1 (linkCyc T hlink v (cycNext (by have := linkDeg_ge T hlink v; omega) k))) ^ 2 ≤ 1 / 9 } :=
    isClosed_le (((ha.pow 2).add (ha.mul hb)).add (hb.pow 2)) continuous_const
  exact hc1.inter hc2

lemma isClosed_vertClosed (v : Fin m) : IsClosed (vertClosed T hlink v) :=
  isClosed_iUnion_of_finite fun k => isClosed_vertSectorClosed T hlink v k

lemma vertClosed_compact (v : Fin m) : CompactSpace (vertClosed T hlink v) := by
  have : CompactSpace (Surf T) := surf_compact T
  exact isCompact_iff_compactSpace.mp (isClosed_vertClosed T hlink v).isCompact

lemma vertSectorClosed_val_gt_half {v : Fin m} {k : Fin (linkDeg T hlink v)} {x : Surf T}
    (hx : x ∈ vertSectorClosed T hlink v k) : 1 / 2 < x.1 v := by
  have hd := linkDeg_ge T hlink v
  have hd0 : 0 < linkDeg T hlink v := by omega
  have hsum := surf_sum_of_supp T (t := linkTri T hlink v k)
    (fun u hne => by_contra fun hn => hne (hx.1 u hn))
  have hne1 : v ≠ linkCyc T hlink v k := (linkCyc_ne T hlink v k).symm
  have hne2 : v ≠ linkCyc T hlink v (cycNext hd0 k) := (linkCyc_ne T hlink v _).symm
  have hne3 : linkCyc T hlink v k ≠ linkCyc T hlink v (cycNext hd0 k) :=
    fun h => cycNext_ne_self hd k (linkCyc_inj T hlink v h).symm
  rw [linkTri, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton] at hsum
  have ha := x.2.1 (linkCyc T hlink v k)
  have hb := x.2.1 (linkCyc T hlink v (cycNext hd0 k))
  have hq := hx.2
  have hsq : (x.1 (linkCyc T hlink v k) + x.1 (linkCyc T hlink v (cycNext hd0 k))) ^ 2 < 1 / 4 := by
    nlinarith
  have hlt : x.1 (linkCyc T hlink v k) + x.1 (linkCyc T hlink v (cycNext hd0 k)) < 1 / 2 := by
    nlinarith
  linarith

lemma sectorMap_agree {v : Fin m} {k₁ k₂ : Fin (linkDeg T hlink v)} {x : Surf T}
    (h1 : ∀ u, u ∉ linkTri T hlink v k₁ → x.1 u = 0)
    (h2 : ∀ u, u ∉ linkTri T hlink v k₂ → x.1 u = 0) :
    sectorMap T hlink v k₁ x = sectorMap T hlink v k₂ x := by
  have hd := linkDeg_ge T hlink v
  have hd0 : 0 < linkDeg T hlink v := by omega
  have hα : 0 < (6 : ℝ) / (linkDeg T hlink v : ℝ) := by positivity
  by_cases hk : k₁ = k₂
  · subst hk; rfl
  have hcase : ∀ a b : Fin (linkDeg T hlink v),
      a ≠ b →
      (∀ u, u ∉ linkTri T hlink v a → x.1 u = 0) →
      (∀ u, u ∉ linkTri T hlink v b → x.1 u = 0) →
      b = cycNext hd0 a →
      sectorMap T hlink v a x = sectorMap T hlink v b x := by
    intro a b _ ha hb hba
    have hca : x.1 (linkCyc T hlink v a) = 0 := by
      apply hb
      simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨linkCyc_ne T hlink v a, fun h => ?_, fun h => ?_⟩
      · exact cycNext_ne_self hd a ((linkCyc_inj T hlink v h).trans hba).symm
      · have hinj := linkCyc_inj T hlink v h
        rw [hba] at hinj
        exact cycNext_cycNext_ne hd a hinj.symm
    have hcb : x.1 (linkCyc T hlink v (cycNext hd0 b)) = 0 := by
      apply ha
      simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨linkCyc_ne T hlink v _, fun h => ?_, fun h => ?_⟩
      · have hinj := linkCyc_inj T hlink v h
        rw [hba] at hinj
        exact cycNext_cycNext_ne hd a hinj
      · exact cycNext_ne_self hd b ((linkCyc_inj T hlink v h).trans hba.symm)
    set r : ℝ := x.1 (linkCyc T hlink v b)
    have hr_nn : 0 ≤ r := x.2.1 _
    have hza : sectorCoord T hlink v a x = (r : ℂ) * om := by
      simp [sectorCoord, hca, ← hba, r]
    have hzb : sectorCoord T hlink v b x = (r : ℂ) := by
      simp [sectorCoord, hcb, r]
    by_cases hr0 : r = 0
    · simp [sectorMap, hza, hzb, hr0, powReal_zero]
    · have hrpos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      unfold sectorMap
      rw [hza, hzb]
      have h1' : powReal ((6 : ℝ) / (linkDeg T hlink v : ℝ)) ((r : ℂ) * om) =
          ((r ^ ((6 : ℝ) / (linkDeg T hlink v : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((((2 * Real.pi / (linkDeg T hlink v : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        rw [om, powReal_polar _ hrpos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        congr 2
        push_cast; ring
      have h2' : powReal ((6 : ℝ) / (linkDeg T hlink v : ℝ)) (r : ℂ) =
          ((r ^ ((6 : ℝ) / (linkDeg T hlink v : ℝ)) : ℝ) : ℂ) := by
        have h0 : (r : ℂ) = (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by simp
        rw [h0, powReal_polar _ hrpos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        simp
      rw [h1', h2']
      have hrot : sectorRot (linkDeg T hlink v) a *
          Complex.exp ((((2 * Real.pi / (linkDeg T hlink v : ℝ)) : ℝ) : ℂ) * Complex.I) =
          sectorRot (linkDeg T hlink v) b := by
        unfold sectorRot
        rw [← Complex.exp_add]
        have hdpos : (0 : ℝ) < (linkDeg T hlink v : ℝ) := by positivity
        have hbv : (b.val : ℝ) = if a.val + 1 = linkDeg T hlink v then 0 else (a.val : ℝ) + 1 := by
          have hv := congrArg Fin.val hba
          dsimp [cycNext] at hv
          split_ifs with hlast
          · rw [hlast, Nat.mod_self] at hv; simp [hv]
          · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < linkDeg T hlink v)] at hv
            rw [hv]; push_cast; ring
        by_cases hlast : a.val + 1 = linkDeg T hlink v
        · rw [if_pos hlast] at hbv
          rw [hbv]
          have harg : (((2 * Real.pi * (a.val : ℝ) / (linkDeg T hlink v : ℝ) : ℝ) : ℂ) * Complex.I +
              (((2 * Real.pi / (linkDeg T hlink v : ℝ)) : ℝ) : ℂ) * Complex.I) =
              2 * Real.pi * Complex.I := by
            have ha1c : (a.val : ℂ) + 1 = (linkDeg T hlink v : ℂ) := by exact_mod_cast hlast
            have hdne : (linkDeg T hlink v : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
            push_cast
            field_simp [hdne]
            rw [ha1c]
          rw [harg, Complex.exp_two_pi_mul_I]
          simp
        · rw [if_neg hlast] at hbv
          congr 1
          rw [hbv]
          push_cast; ring
      calc sectorRot (linkDeg T hlink v) a *
            (((r ^ ((6 : ℝ) / (linkDeg T hlink v : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((((2 * Real.pi / (linkDeg T hlink v : ℝ)) : ℝ) : ℂ) * Complex.I))
          = (sectorRot (linkDeg T hlink v) a *
              Complex.exp ((((2 * Real.pi / (linkDeg T hlink v : ℝ)) : ℝ) : ℂ) * Complex.I)) *
              ((r ^ ((6 : ℝ) / (linkDeg T hlink v : ℝ)) : ℝ) : ℂ) := by ring
        _ = sectorRot (linkDeg T hlink v) b * ((r ^ ((6 : ℝ) / (linkDeg T hlink v : ℝ)) : ℝ) : ℂ) := by
            rw [hrot]
  by_cases h12 : k₂ = cycNext hd0 k₁
  · exact hcase k₁ k₂ hk h1 h2 h12
  by_cases h21 : k₁ = cycNext hd0 k₂
  · exact (hcase k₂ k₁ (Ne.symm hk) h2 h1 h21).symm
  -- Neither adjacent: both sectorCoords are 0!
  have hz1 : sectorCoord T hlink v k₁ x = 0 := by
    have ha : x.1 (linkCyc T hlink v k₁) = 0 := by
      apply h2
      simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨linkCyc_ne T hlink v k₁, fun h => hk (linkCyc_inj T hlink v h),
        fun h => h21 (linkCyc_inj T hlink v h)⟩
    have hb : x.1 (linkCyc T hlink v (cycNext hd0 k₁)) = 0 := by
      apply h2
      simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨linkCyc_ne T hlink v _, fun h => h12 (linkCyc_inj T hlink v h).symm, fun h => ?_⟩
      have heq := linkCyc_inj T hlink v h
      have hprev := congrArg (cycPrev hd0) heq
      rw [cycPrev_next, cycPrev_next] at hprev
      exact hk hprev
    simp [sectorCoord, ha, hb]
  have hz2 : sectorCoord T hlink v k₂ x = 0 := by
    have ha : x.1 (linkCyc T hlink v k₂) = 0 := by
      apply h1
      simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨linkCyc_ne T hlink v k₂, fun h => hk (linkCyc_inj T hlink v h).symm,
        fun h => h12 (linkCyc_inj T hlink v h)⟩
    have hb : x.1 (linkCyc T hlink v (cycNext hd0 k₂)) = 0 := by
      apply h1
      simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨linkCyc_ne T hlink v _, fun h => h21 (linkCyc_inj T hlink v h).symm, fun h => ?_⟩
      have heq := linkCyc_inj T hlink v h
      have hprev := congrArg (cycPrev hd0) heq
      rw [cycPrev_next, cycPrev_next] at hprev
      exact hk hprev.symm
    simp [sectorCoord, ha, hb]
  simp [sectorMap, hz1, hz2, powReal_zero]

noncomputable def vertToFun (v : Fin m) (x : Surf T) : ℂ :=
  if hx : ∃ k : Fin (linkDeg T hlink v), ∀ u, u ∉ linkTri T hlink v k → x.1 u = 0 then
    sectorMap T hlink v hx.choose x
  else 0

lemma vertToFun_eq_sectorMap {v : Fin m} {k : Fin (linkDeg T hlink v)} {x : Surf T}
    (hk : ∀ u, u ∉ linkTri T hlink v k → x.1 u = 0) :
    vertToFun T hlink v x = sectorMap T hlink v k x := by
  have hex : ∃ j : Fin (linkDeg T hlink v), ∀ u, u ∉ linkTri T hlink v j → x.1 u = 0 := ⟨k, hk⟩
  rw [vertToFun, dif_pos hex]
  exact sectorMap_agree T hlink hex.choose_spec hk

lemma continuousOn_sectorMap (v : Fin m) (k : Fin (linkDeg T hlink v)) :
    ContinuousOn (sectorMap T hlink v k) (vertSectorClosed T hlink v k) := by
  have hd : 0 < linkDeg T hlink v := by have := linkDeg_ge T hlink v; omega
  have hα : 0 < (6 : ℝ) / (linkDeg T hlink v : ℝ) := by positivity
  have hcoord : Continuous (sectorCoord T hlink v k) := by
    unfold sectorCoord
    have h1 : Continuous (fun x : Surf T => (x.1 (linkCyc T hlink v k) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_subtype_val)
    have h2 : Continuous (fun x : Surf T => (x.1 (linkCyc T hlink v (cycNext hd k)) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_subtype_val)
    exact h1.add (h2.mul continuous_const)
  have hmaps : MapsTo (sectorCoord T hlink v k) (vertSectorClosed T hlink v k)
      { z : ℂ | 0 ≤ z.re ∧ (z.re = 0 → z.im = 0) } := by
    intro x _
    have ha := x.2.1 (linkCyc T hlink v k)
    have hb := x.2.1 (linkCyc T hlink v (cycNext hd k))
    refine ⟨by rw [sectorCoord, bary_re]; linarith, fun hre => ?_⟩
    rw [sectorCoord, bary_re] at hre
    have hb0 : x.1 (linkCyc T hlink v (cycNext hd k)) = 0 := by linarith
    rw [sectorCoord, bary_im, hb0]
    ring
  exact continuousOn_const.mul ((continuousOn_powReal_halfplane hα).comp hcoord.continuousOn hmaps)

lemma continuousOn_vertToFun (v : Fin m) :
    ContinuousOn (vertToFun T hlink v) (vertClosed T hlink v) := by
  rw [vertClosed]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun k => isClosed_vertSectorClosed T hlink v k) fun k => ?_
  refine (continuousOn_sectorMap T hlink v k).congr ?_
  intro x hx
  exact vertToFun_eq_sectorMap T hlink hx.1

lemma vertToFun_norm_le {v : Fin m} {x : Surf T} (hx : x ∈ vertClosed T hlink v) :
    ‖vertToFun T hlink v x‖ ≤ vertRad T hlink v := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  rw [vertToFun_eq_sectorMap T hlink hk.1, sectorMap, norm_mul, norm_sectorRot, one_mul]
  have hd : 0 < linkDeg T hlink v := by have := linkDeg_ge T hlink v; omega
  have hα : 0 < (6 : ℝ) / (linkDeg T hlink v : ℝ) := by positivity
  rw [norm_powReal hα]
  have hnorm_le : ‖sectorCoord T hlink v k x‖ ≤ 1 / 3 := by
    have hsq : ‖sectorCoord T hlink v k x‖ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [sectorCoord, sq_norm_bary]
      linarith [hk.2]
    nlinarith [norm_nonneg (sectorCoord T hlink v k x)]
  exact Real.rpow_le_rpow (norm_nonneg _) hnorm_le (le_of_lt hα)

lemma vertToFun_mem_closedBall {v : Fin m} (x : vertClosed T hlink v) :
    vertToFun T hlink v x.1 ∈ Metric.closedBall (0 : ℂ) (vertRad T hlink v) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact vertToFun_norm_le T hlink x.2

lemma vertToFun_bijective (v : Fin m) :
    Function.Bijective (fun x : vertClosed T hlink v =>
      (⟨vertToFun T hlink v x.1, vertToFun_mem_closedBall T hlink x⟩ :
        Metric.closedBall (0 : ℂ) (vertRad T hlink v))) := by
  have hd := linkDeg_ge T hlink v
  have hd0 : 0 < linkDeg T hlink v := by omega
  have hα : 0 < (6 : ℝ) / (linkDeg T hlink v : ℝ) := by positivity
  have hβ : 0 < (linkDeg T hlink v : ℝ) / 6 := by positivity
  have hdR : (0 : ℝ) < (linkDeg T hlink v : ℝ) := by positivity
  -- Helper: polar characterization of sectorMap for nonzero points
  have hpolar_sec : ∀ (k : Fin (linkDeg T hlink v)) (x : Surf T),
      let z := sectorCoord T hlink v k x
      z ≠ 0 →
      sectorMap T hlink v k x =
        ((‖z‖ ^ ((6 : ℝ) / (linkDeg T hlink v : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (k.val : ℝ) / (linkDeg T hlink v : ℝ) +
            (6 : ℝ) / (linkDeg T hlink v : ℝ) * z.arg : ℝ) : ℂ) * Complex.I) := by
    intro k x z hz
    have hzm : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    have ha := x.2.1 (linkCyc T hlink v k)
    have hb := x.2.1 (linkCyc T hlink v (cycNext hd0 k))
    have hab : 0 < x.1 (linkCyc T hlink v k) + x.1 (linkCyc T hlink v (cycNext hd0 k)) := by
      by_contra hle; push Not at hle
      have ha0 : x.1 (linkCyc T hlink v k) = 0 := by linarith
      have hb0 : x.1 (linkCyc T hlink v (cycNext hd0 k)) = 0 := by linarith
      exact hz (by simp [z, sectorCoord, ha0, hb0])
    have hbnd : 0 ≤ z.arg ∧ z.arg ≤ Real.pi / 3 := bary_arg_bounds ha hb hab
    unfold sectorMap
    change sectorRot (linkDeg T hlink v) k * powReal _ z = _
    conv_lhs => rw [hzm]
    rw [powReal_polar _ (norm_pos_iff.mpr hz) (by linarith [Real.pi_pos, hbnd.1])
      (by linarith [Real.pi_pos, hbnd.2])]
    unfold sectorRot
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  constructor
  · -- Injectivity
    intro x₁ x₂ heq
    have hval : vertToFun T hlink v x₁.1 = vertToFun T hlink v x₂.1 := congrArg Subtype.val heq
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp x₁.2
    obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp x₂.2
    rw [vertToFun_eq_sectorMap T hlink hk₁.1, vertToFun_eq_sectorMap T hlink hk₂.1] at hval
    have hcoord_eq_of_same : ∀ (k : Fin (linkDeg T hlink v)) (y₁ y₂ : Surf T),
        (∀ u, u ∉ linkTri T hlink v k → y₁.1 u = 0) →
        (∀ u, u ∉ linkTri T hlink v k → y₂.1 u = 0) →
        sectorCoord T hlink v k y₁ = sectorCoord T hlink v k y₂ →
        y₁ = y₂ := by
      intro k y₁ y₂ hy₁ hy₂ hcz
      have him := congrArg Complex.im hcz
      have hre := congrArg Complex.re hcz
      simp only [sectorCoord, bary_re, bary_im] at hre him
      have hs3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
      have hb : y₁.1 (linkCyc T hlink v (cycNext hd0 k)) = y₂.1 (linkCyc T hlink v (cycNext hd0 k)) := by
        have hmul : y₁.1 (linkCyc T hlink v (cycNext hd0 k)) * Real.sqrt 3 =
            y₂.1 (linkCyc T hlink v (cycNext hd0 k)) * Real.sqrt 3 := by linarith
        exact mul_right_cancel₀ hs3 hmul
      have ha : y₁.1 (linkCyc T hlink v k) = y₂.1 (linkCyc T hlink v k) := by linarith
      have hne1 : v ≠ linkCyc T hlink v k := (linkCyc_ne T hlink v k).symm
      have hne2 : v ≠ linkCyc T hlink v (cycNext hd0 k) := (linkCyc_ne T hlink v _).symm
      have hne3 : linkCyc T hlink v k ≠ linkCyc T hlink v (cycNext hd0 k) :=
        fun h => cycNext_ne_self hd k (linkCyc_inj T hlink v h).symm
      have hsum1 := surf_sum_of_supp T (t := linkTri T hlink v k) (fun u hne => by_contra fun hn => hne (hy₁ u hn))
      have hsum2 := surf_sum_of_supp T (t := linkTri T hlink v k) (fun u hne => by_contra fun hn => hne (hy₂ u hn))
      rw [linkTri, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
        Finset.sum_singleton] at hsum1 hsum2
      have hv' : y₁.1 v = y₂.1 v := by linarith
      apply Subtype.ext; funext u
      by_cases hu : u ∈ linkTri T hlink v k
      · simp only [linkTri, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [hy₁ u hu, hy₂ u hu]
    by_cases hz1 : sectorCoord T hlink v k₁ x₁.1 = 0
    · have hz2 : sectorCoord T hlink v k₂ x₂.1 = 0 := by
        rw [sectorMap, hz1, powReal_zero, mul_zero] at hval
        have h0 : powReal ((6 : ℝ) / (linkDeg T hlink v : ℝ)) (sectorCoord T hlink v k₂ x₂.1) = 0 := by
          have hne : sectorRot (linkDeg T hlink v) k₂ ≠ 0 := Complex.exp_ne_zero _
          exact (mul_eq_zero.mp hval.symm).resolve_left hne
        exact (powReal_eq_zero_iff _ _).mp h0
      have hx1_v : ∀ u, u ≠ v → x₁.1.1 u = 0 := by
        intro u huv
        by_cases hu : u ∈ linkTri T hlink v k₁
        · simp only [linkTri, Finset.mem_insert, Finset.mem_singleton] at hu
          have hre := congrArg Complex.re hz1
          simp only [sectorCoord, bary_re, Complex.zero_re] at hre
          have ha := x₁.1.2.1 (linkCyc T hlink v k₁)
          have hb := x₁.1.2.1 (linkCyc T hlink v (cycNext hd0 k₁))
          rcases hu with rfl | rfl | rfl
          · exact absurd rfl huv
          · linarith
          · linarith
        · exact hk₁.1 u hu
      have hx2_v : ∀ u, u ≠ v → x₂.1.1 u = 0 := by
        intro u huv
        by_cases hu : u ∈ linkTri T hlink v k₂
        · simp only [linkTri, Finset.mem_insert, Finset.mem_singleton] at hu
          have hre := congrArg Complex.re hz2
          simp only [sectorCoord, bary_re, Complex.zero_re] at hre
          have ha := x₂.1.2.1 (linkCyc T hlink v k₂)
          have hb := x₂.1.2.1 (linkCyc T hlink v (cycNext hd0 k₂))
          rcases hu with rfl | rfl | rfl
          · exact absurd rfl huv
          · linarith
          · linarith
        · exact hk₂.1 u hu
      apply Subtype.ext; apply Subtype.ext; funext u
      by_cases huv : u = v
      · rw [huv]
        have h1 : x₁.1.1 v = 1 := by
          have hs := x₁.1.2.2.1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hs
          have hz : ∑ w ∈ Finset.univ.erase v, x₁.1.1 w = 0 :=
            Finset.sum_eq_zero fun w hw => hx1_v w (Finset.ne_of_mem_erase hw)
          linarith
        have h2 : x₂.1.1 v = 1 := by
          have hs := x₂.1.2.2.1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hs
          have hz : ∑ w ∈ Finset.univ.erase v, x₂.1.1 w = 0 :=
            Finset.sum_eq_zero fun w hw => hx2_v w (Finset.ne_of_mem_erase hw)
          linarith
        rw [h1, h2]
      · exact (hx1_v u huv).trans (hx2_v u huv).symm
    · have hz2 : sectorCoord T hlink v k₂ x₂.1 ≠ 0 := by
        intro h0
        unfold sectorMap at hval
        rw [h0, powReal_zero, mul_zero] at hval
        have hne : sectorRot (linkDeg T hlink v) k₁ ≠ 0 := Complex.exp_ne_zero _
        exact hz1 ((powReal_eq_zero_iff _ _).mp ((mul_eq_zero.mp hval).resolve_left hne))
      have hn12 : ‖sectorCoord T hlink v k₁ x₁.1‖ = ‖sectorCoord T hlink v k₂ x₂.1‖ := by
        have hn := congrArg norm hval
        simp only [sectorMap, norm_mul, norm_sectorRot, one_mul, norm_powReal hα] at hn
        have h1 := congrArg (fun r : ℝ => r ^ ((linkDeg T hlink v : ℝ) / 6)) hn
        rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
          show (6 : ℝ) / (linkDeg T hlink v : ℝ) * ((linkDeg T hlink v : ℝ) / 6) = 1 by field_simp [hdR.ne'],
          Real.rpow_one, Real.rpow_one] at h1
        exact h1
      rw [hpolar_sec k₁ x₁.1 hz1, hpolar_sec k₂ x₂.1 hz2, hn12] at hval
      have hrpos : 0 < ‖sectorCoord T hlink v k₂ x₂.1‖ ^ ((6 : ℝ) / (linkDeg T hlink v : ℝ)) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr hz2) _
      have hexp_eq :
          Complex.exp (((2 * Real.pi * (k₁.val : ℝ) / (linkDeg T hlink v : ℝ) +
            (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₁ x₁.1).arg : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * (k₂.val : ℝ) / (linkDeg T hlink v : ℝ) +
            (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₂ x₂.1).arg : ℝ) : ℂ) * Complex.I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hrpos.ne') hval
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
      obtain ⟨n, hn⟩ := hexp_eq
      have hab1 : 0 < x₁.1.1 (linkCyc T hlink v k₁) + x₁.1.1 (linkCyc T hlink v (cycNext hd0 k₁)) := by
        by_contra hle; push Not at hle
        exact hz1 (by
          have ha := x₁.1.2.1 (linkCyc T hlink v k₁)
          have hb := x₁.1.2.1 (linkCyc T hlink v (cycNext hd0 k₁))
          have h1' : x₁.1.1 (linkCyc T hlink v k₁) = 0 := by linarith
          have h2' : x₁.1.1 (linkCyc T hlink v (cycNext hd0 k₁)) = 0 := by linarith
          simp [sectorCoord, h1', h2'])
      have hab2 : 0 < x₂.1.1 (linkCyc T hlink v k₂) + x₂.1.1 (linkCyc T hlink v (cycNext hd0 k₂)) := by
        by_contra hle; push Not at hle
        exact hz2 (by
          have ha := x₂.1.2.1 (linkCyc T hlink v k₂)
          have hb := x₂.1.2.1 (linkCyc T hlink v (cycNext hd0 k₂))
          have h1' : x₂.1.1 (linkCyc T hlink v k₂) = 0 := by linarith
          have h2' : x₂.1.1 (linkCyc T hlink v (cycNext hd0 k₂)) = 0 := by linarith
          simp [sectorCoord, h1', h2'])
      have hbnd1 : 0 ≤ (sectorCoord T hlink v k₁ x₁.1).arg ∧
          (sectorCoord T hlink v k₁ x₁.1).arg ≤ Real.pi / 3 :=
        bary_arg_bounds (x₁.1.2.1 _) (x₁.1.2.1 _) hab1
      have hbnd2 : 0 ≤ (sectorCoord T hlink v k₂ x₂.1).arg ∧
          (sectorCoord T hlink v k₂ x₂.1).arg ≤ Real.pi / 3 :=
        bary_arg_bounds (x₂.1.2.1 _) (x₂.1.2.1 _) hab2
      set θ₁ : ℝ := 2 * Real.pi * (k₁.val : ℝ) / (linkDeg T hlink v : ℝ) +
          (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₁ x₁.1).arg
      set θ₂ : ℝ := 2 * Real.pi * (k₂.val : ℝ) / (linkDeg T hlink v : ℝ) +
          (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₂ x₂.1).arg
      have hθ1_lo : 0 ≤ θ₁ := add_nonneg (by positivity) (mul_nonneg hα.le hbnd1.1)
      have hθ2_lo : 0 ≤ θ₂ := add_nonneg (by positivity) (mul_nonneg hα.le hbnd2.1)
      have hθ1_hi : θ₁ ≤ 2 * Real.pi := by
        have hk1le : (k₁.val : ℝ) + 1 ≤ (linkDeg T hlink v : ℝ) := by exact_mod_cast k₁.2
        have hterm : (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₁ x₁.1).arg ≤
            2 * Real.pi / (linkDeg T hlink v : ℝ) := by
          have : (6 : ℝ) / (linkDeg T hlink v : ℝ) * (Real.pi / 3) = 2 * Real.pi / (linkDeg T hlink v : ℝ) := by ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left hbnd1.2 (le_of_lt hα)
        have hdist : 2 * Real.pi * (k₁.val : ℝ) / (linkDeg T hlink v : ℝ) + 2 * Real.pi / (linkDeg T hlink v : ℝ) =
            2 * Real.pi * ((k₁.val : ℝ) + 1) / (linkDeg T hlink v : ℝ) := by ring
        have hcomb : θ₁ ≤ 2 * Real.pi * ((k₁.val : ℝ) + 1) / (linkDeg T hlink v : ℝ) := by
          dsimp [θ₁]; linarith
        calc θ₁ ≤ 2 * Real.pi * ((k₁.val : ℝ) + 1) / (linkDeg T hlink v : ℝ) := hcomb
          _ ≤ 2 * Real.pi * (linkDeg T hlink v : ℝ) / (linkDeg T hlink v : ℝ) := by
              gcongr
          _ = 2 * Real.pi := by field_simp
      have hθ2_hi : θ₂ ≤ 2 * Real.pi := by
        have hk2le : (k₂.val : ℝ) + 1 ≤ (linkDeg T hlink v : ℝ) := by exact_mod_cast k₂.2
        have hterm : (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₂ x₂.1).arg ≤
            2 * Real.pi / (linkDeg T hlink v : ℝ) := by
          have : (6 : ℝ) / (linkDeg T hlink v : ℝ) * (Real.pi / 3) = 2 * Real.pi / (linkDeg T hlink v : ℝ) := by ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left hbnd2.2 (le_of_lt hα)
        have hdist : 2 * Real.pi * (k₂.val : ℝ) / (linkDeg T hlink v : ℝ) + 2 * Real.pi / (linkDeg T hlink v : ℝ) =
            2 * Real.pi * ((k₂.val : ℝ) + 1) / (linkDeg T hlink v : ℝ) := by ring
        have hcomb : θ₂ ≤ 2 * Real.pi * ((k₂.val : ℝ) + 1) / (linkDeg T hlink v : ℝ) := by
          dsimp [θ₂]; linarith
        calc θ₂ ≤ 2 * Real.pi * ((k₂.val : ℝ) + 1) / (linkDeg T hlink v : ℝ) := hcomb
          _ ≤ 2 * Real.pi * (linkDeg T hlink v : ℝ) / (linkDeg T hlink v : ℝ) := by
              gcongr
          _ = 2 * Real.pi := by field_simp
      have hdiff : θ₁ = θ₂ + (n : ℝ) * (2 * Real.pi) := by
        have hre_n : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
          have : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this]; simp
        have h1' := congrArg Complex.im hn
        rw [Complex.add_im, hre_n] at h1'
        have him1 : ((((2 * Real.pi * (k₁.val : ℝ) / (linkDeg T hlink v : ℝ) +
            (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₁ x₁.1).arg : ℝ) : ℂ) * Complex.I)).im = θ₁ := by
          simp [θ₁]
        have him2 : ((((2 * Real.pi * (k₂.val : ℝ) / (linkDeg T hlink v : ℝ) +
            (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₂ x₂.1).arg : ℝ) : ℂ) * Complex.I)).im = θ₂ := by
          simp [θ₂]
        rw [him1, him2] at h1'
        exact h1'
      have hn_cases : n = 0 ∨ n = 1 ∨ n = -1 := by
        have h1' : -(2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) := by linarith
        have h2' : (n : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by linarith
        have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
        have hlo : (-1 : ℝ) ≤ (n : ℝ) := by nlinarith
        have hhi : (n : ℝ) ≤ 1 := by nlinarith
        have hloZ : (-1 : ℤ) ≤ n := by exact_mod_cast hlo
        have hhiZ : n ≤ 1 := by exact_mod_cast hhi
        omega
      have hray_eq : ∀ (a b : Fin (linkDeg T hlink v)) (y₁ y₂ : Surf T),
          (∀ u, u ∉ linkTri T hlink v a → y₁.1 u = 0) →
          (∀ u, u ∉ linkTri T hlink v b → y₂.1 u = 0) →
          ‖sectorCoord T hlink v a y₁‖ = ‖sectorCoord T hlink v b y₂‖ →
          (sectorCoord T hlink v a y₁).arg = Real.pi / 3 →
          (sectorCoord T hlink v b y₂).arg = 0 →
          b = cycNext hd0 a →
          y₁ = y₂ := by
        intro a b y₁ y₂ hy₁ hy₂ hnr harg1 harg2 hba
        have ha1_0 : y₁.1 (linkCyc T hlink v a) = 0 := by
          by_contra hne
          have hpos : 0 < y₁.1 (linkCyc T hlink v a) := lt_of_le_of_ne (y₁.2.1 _) (Ne.symm hne)
          have hlt : (sectorCoord T hlink v a y₁).arg < Real.pi / 3 :=
            (bary_arg_lt_pi_div_three hpos (y₁.2.1 (linkCyc T hlink v (cycNext hd0 a)))).2
          linarith
        have hb2_0 : y₂.1 (linkCyc T hlink v (cycNext hd0 b)) = 0 := by
          have him0 : (sectorCoord T hlink v b y₂).im = 0 := by
            have hpolar := (Complex.norm_mul_exp_arg_mul_I (sectorCoord T hlink v b y₂)).symm
            rw [harg2] at hpolar
            have := congrArg Complex.im hpolar
            simpa using this
          rw [sectorCoord, bary_im] at him0
          have hs3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
          exact (mul_eq_zero.mp (by linarith : y₂.1 (linkCyc T hlink v (cycNext hd0 b)) * (Real.sqrt 3 / 2) = 0)).resolve_right hs3
        have hy1_in_b : ∀ u, u ∉ linkTri T hlink v b → y₁.1 u = 0 := by
          intro u hu
          by_cases hu1 : u ∈ linkTri T hlink v a
          · simp only [linkTri, Finset.mem_insert, Finset.mem_singleton] at hu1 hu
            push Not at hu
            rcases hu1 with rfl | rfl | rfl
            · exact absurd rfl hu.1
            · exact ha1_0
            · exact absurd (by rw [hba]) hu.2.1
          · exact hy₁ u hu1
        apply hcoord_eq_of_same b y₁ y₂ hy1_in_b hy₂
        have hz1' : sectorCoord T hlink v a y₁ = (y₁.1 (linkCyc T hlink v b) : ℂ) * om := by
          simp [sectorCoord, ha1_0, ← hba]
        have hz2' : sectorCoord T hlink v b y₂ = (y₂.1 (linkCyc T hlink v b) : ℂ) := by
          simp [sectorCoord, hb2_0]
        have hcb1 : sectorCoord T hlink v b y₁ = (y₁.1 (linkCyc T hlink v b) : ℂ) := by
          have h0' : y₁.1 (linkCyc T hlink v (cycNext hd0 b)) = 0 := by
            apply hy₁
            simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨linkCyc_ne T hlink v _, fun h => ?_, fun h => ?_⟩
            · have hinj := linkCyc_inj T hlink v h
              rw [hba] at hinj
              exact cycNext_cycNext_ne hd a hinj
            · exact cycNext_ne_self hd b ((linkCyc_inj T hlink v h).trans hba.symm)
          simp [sectorCoord, h0']
        rw [hcb1, hz2']
        rw [hz1', hz2', norm_mul, om_norm, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (y₁.2.1 _), Real.norm_of_nonneg (y₂.2.1 _)] at hnr
        rw [hnr]
      rcases hn_cases with rfl | rfl | rfl
      · -- n = 0: θ₁ = θ₂
        simp only [Int.cast_zero, zero_mul, add_zero] at hdiff
        have hθeq : θ₁ = θ₂ := hdiff
        have hscaled : (k₁.val : ℝ) + (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg =
            (k₂.val : ℝ) + (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg := by
          have hmul := congrArg (fun r : ℝ => r * (linkDeg T hlink v : ℝ) / (2 * Real.pi)) hθeq
          have h1' : (2 * Real.pi * (k₁.val : ℝ) / (linkDeg T hlink v : ℝ) +
              (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₁ x₁.1).arg) *
              (linkDeg T hlink v : ℝ) / (2 * Real.pi) =
              (k₁.val : ℝ) + (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg := by
            field_simp [hdR.ne', Real.pi_ne_zero]; ring
          have h2' : (2 * Real.pi * (k₂.val : ℝ) / (linkDeg T hlink v : ℝ) +
              (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₂ x₂.1).arg) *
              (linkDeg T hlink v : ℝ) / (2 * Real.pi) =
              (k₂.val : ℝ) + (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg := by
            field_simp [hdR.ne', Real.pi_ne_zero]; ring
          dsimp [θ₁, θ₂] at hmul
          linarith
        have hfrac1 : 0 ≤ (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg ∧
            (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg ≤ 1 := by
          refine ⟨mul_nonneg (by positivity) hbnd1.1, ?_⟩
          calc (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg
              ≤ (3 / Real.pi) * (Real.pi / 3) := mul_le_mul_of_nonneg_left hbnd1.2 (by positivity)
            _ = 1 := by field_simp [Real.pi_ne_zero]
        have hfrac2 : 0 ≤ (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg ∧
            (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg ≤ 1 := by
          refine ⟨mul_nonneg (by positivity) hbnd2.1, ?_⟩
          calc (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg
              ≤ (3 / Real.pi) * (Real.pi / 3) := mul_le_mul_of_nonneg_left hbnd2.2 (by positivity)
            _ = 1 := by field_simp [Real.pi_ne_zero]
        by_cases hk12 : k₁ = k₂
        · subst hk12
          have hargeq : (sectorCoord T hlink v k₁ x₁.1).arg = (sectorCoord T hlink v k₁ x₂.1).arg := by
            have : (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg =
                (3 / Real.pi) * (sectorCoord T hlink v k₁ x₂.1).arg := by linarith
            exact mul_left_cancel₀ (by positivity) this
          have hzeq : sectorCoord T hlink v k₁ x₁.1 = sectorCoord T hlink v k₁ x₂.1 := by
            rw [← Complex.norm_mul_exp_arg_mul_I (sectorCoord T hlink v k₁ x₁.1),
              ← Complex.norm_mul_exp_arg_mul_I (sectorCoord T hlink v k₁ x₂.1), hn12, hargeq]
          exact Subtype.ext (hcoord_eq_of_same k₁ x₁.1 x₂.1 hk₁.1 hk₂.1 hzeq)
        · rcases lt_or_gt_of_ne (fun h => hk12 (Fin.ext h)) with hlt | hgt
          · have hkdiff : k₂.val = k₁.val + 1 := by
              have h1' : (k₂.val : ℝ) ≤ (k₁.val : ℝ) + 1 := by linarith
              have h2' : k₂.val ≤ k₁.val + 1 := by exact_mod_cast h1'
              omega
            have hf1 : (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg = 1 := by
              have : (k₂.val : ℝ) = (k₁.val : ℝ) + 1 := by exact_mod_cast hkdiff
              linarith
            have hf2 : (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg = 0 := by
              have : (k₂.val : ℝ) = (k₁.val : ℝ) + 1 := by exact_mod_cast hkdiff
              linarith
            have ha1 : (sectorCoord T hlink v k₁ x₁.1).arg = Real.pi / 3 := by
              have h1' := congrArg (fun r : ℝ => r * (Real.pi / 3)) hf1
              rw [show (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg * (Real.pi / 3) =
                (sectorCoord T hlink v k₁ x₁.1).arg by field_simp [Real.pi_ne_zero]] at h1'
              linarith
            have ha2 : (sectorCoord T hlink v k₂ x₂.1).arg = 0 :=
              (mul_eq_zero.mp hf2).resolve_left (by positivity)
            have hba : k₂ = cycNext hd0 k₁ := by
              apply Fin.ext; dsimp [cycNext]
              rw [← hkdiff, Nat.mod_eq_of_lt k₂.2]
            exact Subtype.ext (hray_eq k₁ k₂ x₁.1 x₂.1 hk₁.1 hk₂.1 hn12 ha1 ha2 hba)
          · have hkdiff : k₁.val = k₂.val + 1 := by
              have h1' : (k₁.val : ℝ) ≤ (k₂.val : ℝ) + 1 := by linarith
              have h2' : k₁.val ≤ k₂.val + 1 := by exact_mod_cast h1'
              omega
            have hf2 : (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg = 1 := by
              have : (k₁.val : ℝ) = (k₂.val : ℝ) + 1 := by exact_mod_cast hkdiff
              linarith
            have hf1 : (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg = 0 := by
              have : (k₁.val : ℝ) = (k₂.val : ℝ) + 1 := by exact_mod_cast hkdiff
              linarith
            have ha2 : (sectorCoord T hlink v k₂ x₂.1).arg = Real.pi / 3 := by
              have h1' := congrArg (fun r : ℝ => r * (Real.pi / 3)) hf2
              rw [show (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg * (Real.pi / 3) =
                (sectorCoord T hlink v k₂ x₂.1).arg by field_simp [Real.pi_ne_zero]] at h1'
              linarith
            have ha1 : (sectorCoord T hlink v k₁ x₁.1).arg = 0 :=
              (mul_eq_zero.mp hf1).resolve_left (by positivity)
            have hba : k₁ = cycNext hd0 k₂ := by
              apply Fin.ext; dsimp [cycNext]
              rw [← hkdiff, Nat.mod_eq_of_lt k₁.2]
            exact Subtype.ext (hray_eq k₂ k₁ x₂.1 x₁.1 hk₂.1 hk₁.1 hn12.symm ha2 ha1 hba).symm
      · -- n = 1: θ₁ = 2π and θ₂ = 0
        simp only [Int.cast_one, one_mul] at hdiff
        have hθ1_2pi : θ₁ = 2 * Real.pi := by linarith
        have hθ2_0 : θ₂ = 0 := by linarith
        have hk2_0 : k₂.val = 0 := by
          have hterm : 2 * Real.pi * (k₂.val : ℝ) / (linkDeg T hlink v : ℝ) = 0 := by
            have hnn1 : 0 ≤ 2 * Real.pi * (k₂.val : ℝ) / (linkDeg T hlink v : ℝ) := by positivity
            have hnn2 : 0 ≤ (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₂ x₂.1).arg :=
              mul_nonneg (le_of_lt hα) hbnd2.1
            dsimp [θ₂] at hθ2_0; linarith
          have hfac : (2 * Real.pi / (linkDeg T hlink v : ℝ)) * (k₂.val : ℝ) = 0 := by
            rw [div_mul_eq_mul_div]; exact hterm
          have h0 : (k₂.val : ℝ) = 0 := (mul_eq_zero.mp hfac).resolve_left (by positivity)
          exact_mod_cast h0
        have ha2 : (sectorCoord T hlink v k₂ x₂.1).arg = 0 := by
          dsimp [θ₂] at hθ2_0
          rw [hk2_0] at hθ2_0
          simp only [Nat.cast_zero, mul_zero, zero_div, zero_add] at hθ2_0
          exact (mul_eq_zero.mp hθ2_0).resolve_left hα.ne'
        have h1_scaled : (k₁.val : ℝ) + (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg =
            (linkDeg T hlink v : ℝ) := by
          have hmul := congrArg (fun r : ℝ => r * (linkDeg T hlink v : ℝ) / (2 * Real.pi)) hθ1_2pi
          dsimp [θ₁] at hmul
          have hl : (2 * Real.pi * (k₁.val : ℝ) / (linkDeg T hlink v : ℝ) +
              (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₁ x₁.1).arg) *
              (linkDeg T hlink v : ℝ) / (2 * Real.pi) =
              (k₁.val : ℝ) + (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg := by
            field_simp [hdR.ne', Real.pi_ne_zero]; ring
          have hr : 2 * Real.pi * (linkDeg T hlink v : ℝ) / (2 * Real.pi) = (linkDeg T hlink v : ℝ) := by
            field_simp [Real.pi_ne_zero]
          linarith
        have hk1_last : k₁.val + 1 = linkDeg T hlink v := by
          have hfrac : (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg ≤ 1 := by
            calc (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg
                ≤ (3 / Real.pi) * (Real.pi / 3) := mul_le_mul_of_nonneg_left hbnd1.2 (by positivity)
              _ = 1 := by field_simp [Real.pi_ne_zero]
          have hle : (linkDeg T hlink v : ℝ) ≤ (k₁.val : ℝ) + 1 := by linarith
          have hleN : linkDeg T hlink v ≤ k₁.val + 1 := by exact_mod_cast hle
          have := k₁.2; omega
        have ha1 : (sectorCoord T hlink v k₁ x₁.1).arg = Real.pi / 3 := by
          have hk1r : (k₁.val : ℝ) + 1 = (linkDeg T hlink v : ℝ) := by exact_mod_cast hk1_last
          have hf1 : (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg = 1 := by linarith
          have h1' := congrArg (fun r : ℝ => r * (Real.pi / 3)) hf1
          rw [show (3 / Real.pi) * (sectorCoord T hlink v k₁ x₁.1).arg * (Real.pi / 3) =
            (sectorCoord T hlink v k₁ x₁.1).arg by field_simp [Real.pi_ne_zero]] at h1'
          linarith
        have hba : k₂ = cycNext hd0 k₁ := by
          apply Fin.ext; dsimp [cycNext]
          rw [hk2_0, hk1_last, Nat.mod_self]
        exact Subtype.ext (hray_eq k₁ k₂ x₁.1 x₂.1 hk₁.1 hk₂.1 hn12 ha1 ha2 hba)
      · -- n = -1: θ₂ = 2π and θ₁ = 0
        simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hdiff
        have hθ2_2pi : θ₂ = 2 * Real.pi := by linarith
        have hθ1_0 : θ₁ = 0 := by linarith
        have hk1_0 : k₁.val = 0 := by
          have hterm : 2 * Real.pi * (k₁.val : ℝ) / (linkDeg T hlink v : ℝ) = 0 := by
            have hnn1 : 0 ≤ 2 * Real.pi * (k₁.val : ℝ) / (linkDeg T hlink v : ℝ) := by positivity
            have hnn2 : 0 ≤ (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₁ x₁.1).arg :=
              mul_nonneg (le_of_lt hα) hbnd1.1
            dsimp [θ₁] at hθ1_0; linarith
          have hfac : (2 * Real.pi / (linkDeg T hlink v : ℝ)) * (k₁.val : ℝ) = 0 := by
            rw [div_mul_eq_mul_div]; exact hterm
          have h0 : (k₁.val : ℝ) = 0 := (mul_eq_zero.mp hfac).resolve_left (by positivity)
          exact_mod_cast h0
        have ha1 : (sectorCoord T hlink v k₁ x₁.1).arg = 0 := by
          dsimp [θ₁] at hθ1_0
          rw [hk1_0] at hθ1_0
          simp only [Nat.cast_zero, mul_zero, zero_div, zero_add] at hθ1_0
          exact (mul_eq_zero.mp hθ1_0).resolve_left hα.ne'
        have h2_scaled : (k₂.val : ℝ) + (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg =
            (linkDeg T hlink v : ℝ) := by
          have hmul := congrArg (fun r : ℝ => r * (linkDeg T hlink v : ℝ) / (2 * Real.pi)) hθ2_2pi
          dsimp [θ₂] at hmul
          have hl : (2 * Real.pi * (k₂.val : ℝ) / (linkDeg T hlink v : ℝ) +
              (6 : ℝ) / (linkDeg T hlink v : ℝ) * (sectorCoord T hlink v k₂ x₂.1).arg) *
              (linkDeg T hlink v : ℝ) / (2 * Real.pi) =
              (k₂.val : ℝ) + (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg := by
            field_simp [hdR.ne', Real.pi_ne_zero]; ring
          have hr : 2 * Real.pi * (linkDeg T hlink v : ℝ) / (2 * Real.pi) = (linkDeg T hlink v : ℝ) := by
            field_simp [Real.pi_ne_zero]
          linarith
        have hk2_last : k₂.val + 1 = linkDeg T hlink v := by
          have hfrac : (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg ≤ 1 := by
            calc (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg
                ≤ (3 / Real.pi) * (Real.pi / 3) := mul_le_mul_of_nonneg_left hbnd2.2 (by positivity)
              _ = 1 := by field_simp [Real.pi_ne_zero]
          have hle : (linkDeg T hlink v : ℝ) ≤ (k₂.val : ℝ) + 1 := by linarith
          have hleN : linkDeg T hlink v ≤ k₂.val + 1 := by exact_mod_cast hle
          have := k₂.2; omega
        have ha2 : (sectorCoord T hlink v k₂ x₂.1).arg = Real.pi / 3 := by
          have hk2r : (k₂.val : ℝ) + 1 = (linkDeg T hlink v : ℝ) := by exact_mod_cast hk2_last
          have hf2 : (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg = 1 := by linarith
          have h1' := congrArg (fun r : ℝ => r * (Real.pi / 3)) hf2
          rw [show (3 / Real.pi) * (sectorCoord T hlink v k₂ x₂.1).arg * (Real.pi / 3) =
            (sectorCoord T hlink v k₂ x₂.1).arg by field_simp [Real.pi_ne_zero]] at h1'
          linarith
        have hba : k₁ = cycNext hd0 k₂ := by
          apply Fin.ext; dsimp [cycNext]
          rw [hk1_0, hk2_last, Nat.mod_self]
        exact Subtype.ext (hray_eq k₂ k₁ x₂.1 x₁.1 hk₂.1 hk₁.1 hn12.symm ha2 ha1 hba).symm
  · -- Surjectivity
    rintro ⟨w, hw⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · -- Vertex point x_v = 1
      let k0 : Fin (linkDeg T hlink v) := ⟨0, hd0⟩
      let x0 : Surf T := ⟨fun u => if u = v then 1 else 0, by
        refine ⟨fun u => by dsimp only; split_ifs <;> norm_num, by simp, ?_⟩
        exact ⟨linkTri T hlink v k0, linkTri_mem T hlink v k0, fun u hne => by
          by_cases huv : u = v
          · subst huv; simp [linkTri]
          · simp [huv] at hne⟩⟩
      have hx0_mem : x0 ∈ vertSectorClosed T hlink v k0 := by
        refine ⟨fun u hu => ?_, ?_⟩
        · have huv : u ≠ v := fun h => hu (by subst h; simp [linkTri])
          simp [x0, huv]
        · simp [x0, linkCyc_ne T hlink v]
      refine ⟨⟨x0, Set.mem_iUnion.mpr ⟨k0, hx0_mem⟩⟩, Subtype.ext ?_⟩
      dsimp only
      rw [vertToFun_eq_sectorMap T hlink hx0_mem.1, hw0]
      simp [sectorMap, sectorCoord, x0, linkCyc_ne T hlink v, powReal_zero]
    · -- Nonzero w: lift angle to [0, 2π), choose sector k
      set φ : ℝ := if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi
      have hφ_lo : 0 ≤ φ := by
        dsimp [φ]; split_ifs with h
        · exact h
        · linarith [Complex.neg_pi_lt_arg w]
      have hφ_hi : φ < 2 * Real.pi := by
        dsimp [φ]; split_ifs with h
        · linarith [Complex.arg_le_pi w, Real.pi_pos]
        · linarith
      have hexp_φ : Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((w.arg : ℂ) * Complex.I) := by
        dsimp [φ]; split_ifs
        · rfl
        · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      set tval : ℝ := (linkDeg T hlink v : ℝ) * φ / (2 * Real.pi)
      have ht_lo : 0 ≤ tval := by positivity
      have ht_lt : tval < (linkDeg T hlink v : ℝ) := by
        dsimp [tval]
        rw [div_lt_iff₀ (by linarith [Real.pi_pos])]
        nlinarith
      let kn : ℕ := Nat.floor tval
      have hkn_lt : kn < linkDeg T hlink v := (Nat.floor_lt ht_lo).mpr ht_lt
      let k : Fin (linkDeg T hlink v) := ⟨kn, hkn_lt⟩
      set ψ : ℝ := (tval - (kn : ℝ)) * (Real.pi / 3)
      have hψ_lo : 0 ≤ ψ := mul_nonneg (sub_nonneg.mpr (Nat.floor_le ht_lo)) (by positivity)
      have hψ_lt : ψ < Real.pi / 3 := by
        have hlt1 : tval - (kn : ℝ) < 1 := by linarith [Nat.lt_floor_add_one tval]
        calc ψ = (tval - (kn : ℝ)) * (Real.pi / 3) := rfl
          _ < 1 * (Real.pi / 3) := mul_lt_mul_of_pos_right hlt1 (by positivity)
          _ = Real.pi / 3 := one_mul _
      set r : ℝ := ‖w‖ ^ ((linkDeg T hlink v : ℝ) / 6)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hw0) _
      have hr_le : r ≤ 1 / 3 := by
        calc r = ‖w‖ ^ ((linkDeg T hlink v : ℝ) / 6) := rfl
          _ ≤ (vertRad T hlink v) ^ ((linkDeg T hlink v : ℝ) / 6) :=
              Real.rpow_le_rpow (norm_nonneg w) hw (le_of_lt hβ)
          _ = (1 / 3 : ℝ) ^ (((6 : ℝ) / (linkDeg T hlink v : ℝ)) * ((linkDeg T hlink v : ℝ) / 6)) := by
              rw [vertRad, ← Real.rpow_mul (by norm_num)]
          _ = 1 / 3 := by
              rw [show (6 : ℝ) / (linkDeg T hlink v : ℝ) * ((linkDeg T hlink v : ℝ) / 6) = 1 by field_simp [hdR.ne'],
                Real.rpow_one]
      set z : ℂ := (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)
      set b : ℝ := 2 * z.im / Real.sqrt 3
      set a : ℝ := z.re - z.im / Real.sqrt 3
      have hz_re : z.re = r * Real.cos ψ := by simp [z, Complex.exp_ofReal_mul_I_re]
      have hz_im : z.im = r * Real.sin ψ := by simp [z, Complex.exp_ofReal_mul_I_im]
      have hb_nn : 0 ≤ b := by
        dsimp [b]; rw [hz_im]
        exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hr_pos.le
          (Real.sin_nonneg_of_nonneg_of_le_pi hψ_lo (by linarith [Real.pi_pos])))) sqrt3_pos.le
      have ha_nn : 0 ≤ a := by
        dsimp [a]; rw [hz_re, hz_im]
        have hsin_eq : Real.cos ψ - Real.sin ψ / Real.sqrt 3 =
            (2 / Real.sqrt 3) * Real.sin (Real.pi / 3 - ψ) := by
          rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
          field_simp [sqrt3_pos.ne']
        have hfact : r * Real.cos ψ - r * Real.sin ψ / Real.sqrt 3 =
            r * (Real.cos ψ - Real.sin ψ / Real.sqrt 3) := by ring
        rw [hfact, hsin_eq]
        exact mul_nonneg hr_pos.le (mul_nonneg (by positivity)
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])))
      have hab_z : (a : ℂ) + (b : ℂ) * om = z := by
        apply Complex.ext
        · rw [bary_re]; dsimp [a, b]; field_simp [sqrt3_pos.ne']; ring
        · rw [bary_im]; dsimp [b]; field_simp [sqrt3_pos.ne']
      have hquad : a ^ 2 + a * b + b ^ 2 ≤ 1 / 9 := by
        rw [← sq_norm_bary, hab_z]
        have hnz : ‖z‖ = r := by
          simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr_pos]
        rw [hnz]
        nlinarith only [hr_pos, hr_le]
      have hsum_ab : a + b < 1 / 2 := by
        have hab_le : 3 * (a * b) ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith only [sq_nonneg (a - b)]
        have hsq : (a + b) ^ 2 < 1 / 4 := by nlinarith only [hquad, hab_le]
        nlinarith only [ha_nn, hb_nn, hsq]
      have hne1 : v ≠ linkCyc T hlink v k := (linkCyc_ne T hlink v k).symm
      have hne2 : v ≠ linkCyc T hlink v (cycNext hd0 k) := (linkCyc_ne T hlink v _).symm
      have hne3 : linkCyc T hlink v k ≠ linkCyc T hlink v (cycNext hd0 k) :=
        fun h => cycNext_ne_self hd k (linkCyc_inj T hlink v h).symm
      let x : Surf T := ⟨fun u =>
          if u = v then 1 - a - b
          else if u = linkCyc T hlink v k then a
          else if u = linkCyc T hlink v (cycNext hd0 k) then b
          else 0, by
        refine ⟨fun u => by dsimp only; split_ifs <;> linarith only [ha_nn, hb_nn, hsum_ab], ?_, ?_⟩
        · have hsub : ∑ u : Fin m, (if u = v then 1 - a - b
              else if u = linkCyc T hlink v k then a
              else if u = linkCyc T hlink v (cycNext hd0 k) then b else 0) =
            ∑ u ∈ linkTri T hlink v k, (if u = v then 1 - a - b
              else if u = linkCyc T hlink v k then a
              else if u = linkCyc T hlink v (cycNext hd0 k) then b else 0) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro u _ hu
            simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            simp [hu.1, hu.2.1, hu.2.2]
          rw [hsub, linkTri, Finset.sum_insert (by simp [hne1, hne2]),
            Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
          simp [hne1.symm, hne2.symm, hne3.symm]
        · exact ⟨linkTri T hlink v k, linkTri_mem T hlink v k, fun u hne => by
            by_contra hu
            simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            simp [hu.1, hu.2.1, hu.2.2] at hne⟩⟩
      have hx_sec : x ∈ vertSectorClosed T hlink v k := by
        refine ⟨fun u hu => ?_, ?_⟩
        · simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          simp [x, hu.1, hu.2.1, hu.2.2]
        · simpa [x, hne1.symm, hne2.symm, hne3.symm] using hquad
      refine ⟨⟨x, Set.mem_iUnion.mpr ⟨k, hx_sec⟩⟩, Subtype.ext ?_⟩
      dsimp only
      rw [vertToFun_eq_sectorMap T hlink hx_sec.1]
      have hsc : sectorCoord T hlink v k x = z := by
        simp [sectorCoord, x, hne1.symm, hne2.symm, hne3.symm, hab_z]
      unfold sectorMap
      rw [hsc, powReal_polar _ hr_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      have hpow_r : r ^ ((6 : ℝ) / (linkDeg T hlink v : ℝ)) = ‖w‖ := by
        dsimp [r]
        rw [← Real.rpow_mul (norm_nonneg w),
          show (linkDeg T hlink v : ℝ) / 6 * ((6 : ℝ) / (linkDeg T hlink v : ℝ)) = 1 by field_simp [hdR.ne'],
          Real.rpow_one]
      rw [hpow_r]
      unfold sectorRot
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      have hangle : (((2 * Real.pi * (k.val : ℝ) / (linkDeg T hlink v : ℝ) : ℝ) : ℂ) * Complex.I) +
          (((6 : ℝ) / (linkDeg T hlink v : ℝ) * ψ : ℝ) : ℂ) * Complex.I =
          (φ : ℂ) * Complex.I := by
        have hr_ang : 2 * Real.pi * (k.val : ℝ) / (linkDeg T hlink v : ℝ) +
            (6 : ℝ) / (linkDeg T hlink v : ℝ) * ψ = φ := by
          dsimp [ψ, tval, k]
          field_simp [hdR.ne', Real.pi_ne_zero]
          ring
        rw [← hr_ang]
        push_cast; ring
      rw [hangle, hexp_φ, Complex.norm_mul_exp_arg_mul_I]

noncomputable def vertHomeo (v : Fin m) :
    vertClosed T hlink v ≃ₜ Metric.closedBall (0 : ℂ) (vertRad T hlink v) := by
  haveI : CompactSpace (vertClosed T hlink v) := vertClosed_compact T hlink v
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (vertToFun_bijective T hlink v))
    (Continuous.subtype_mk ((continuousOn_vertToFun T hlink v).comp_continuous
      continuous_subtype_val (fun x => x.2)) _)

def vertOpen (v : Fin m) : Set (Surf T) :=
  { x : Surf T |
    1 / 2 < x.1 v ∧
    ∀ k : Fin (linkDeg T hlink v),
      (x.1 (linkCyc T hlink v k)) ^ 2 +
        x.1 (linkCyc T hlink v k) * x.1 (linkCyc T hlink v (cycNext (by have := linkDeg_ge T hlink v; omega) k)) +
        (x.1 (linkCyc T hlink v (cycNext (by have := linkDeg_ge T hlink v; omega) k))) ^ 2 < 1 / 9 }

lemma isOpen_vertOpen (v : Fin m) : IsOpen (vertOpen T hlink v) := by
  have hv : IsOpen { x : Surf T | 1 / 2 < x.1 v } :=
    isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
  have hall : IsOpen { x : Surf T | ∀ k : Fin (linkDeg T hlink v),
      (x.1 (linkCyc T hlink v k)) ^ 2 +
        x.1 (linkCyc T hlink v k) * x.1 (linkCyc T hlink v (cycNext (by have := linkDeg_ge T hlink v; omega) k)) +
        (x.1 (linkCyc T hlink v (cycNext (by have := linkDeg_ge T hlink v; omega) k))) ^ 2 < 1 / 9 } := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun k => ?_
    have ha : Continuous (fun x : Surf T => x.1 (linkCyc T hlink v k)) :=
      (continuous_apply _).comp continuous_subtype_val
    have hb : Continuous (fun x : Surf T => x.1 (linkCyc T hlink v (cycNext (by have := linkDeg_ge T hlink v; omega) k))) :=
      (continuous_apply _).comp continuous_subtype_val
    exact isOpen_lt (((ha.pow 2).add (ha.mul hb)).add (hb.pow 2)) continuous_const
  exact hv.inter hall

lemma vertOpen_subset_vertClosed (v : Fin m) : vertOpen T hlink v ⊆ vertClosed T hlink v := by
  intro x ⟨hv, hq⟩
  obtain ⟨t, htT, hsupp⟩ := x.2.2.2
  have hv_mem : v ∈ t := hsupp v (by linarith)
  obtain ⟨k, rfl⟩ := (mem_T_iff_linkTri T hlink v t).mp ⟨htT, hv_mem⟩
  exact Set.mem_iUnion.mpr ⟨k, fun u hu => by_contra fun hne => hu (hsupp u hne), le_of_lt (hq k)⟩

lemma mem_vertOpen_iff {v : Fin m} (x : vertClosed T hlink v) :
    x.1 ∈ vertOpen T hlink v ↔ ‖vertToFun T hlink v x.1‖ < vertRad T hlink v := by
  have hd := linkDeg_ge T hlink v
  have hd0 : 0 < linkDeg T hlink v := by omega
  have hα : 0 < (6 : ℝ) / (linkDeg T hlink v : ℝ) := by positivity
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp x.2
  have hnorm_eq : ‖vertToFun T hlink v x.1‖ = ‖sectorCoord T hlink v k₀ x.1‖ ^ ((6 : ℝ) / (linkDeg T hlink v : ℝ)) := by
    rw [vertToFun_eq_sectorMap T hlink hk₀.1, sectorMap, norm_mul, norm_sectorRot, one_mul, norm_powReal hα]
  have hlt_iff : ‖vertToFun T hlink v x.1‖ < vertRad T hlink v ↔ ‖sectorCoord T hlink v k₀ x.1‖ < 1 / 3 := by
    rw [hnorm_eq, vertRad]
    constructor
    · intro h
      by_contra hge; push Not at hge
      exact not_le_of_gt h (Real.rpow_le_rpow (by norm_num) hge (le_of_lt hα))
    · intro h
      exact Real.rpow_lt_rpow (norm_nonneg _) h hα
  have hsq_iff : ‖sectorCoord T hlink v k₀ x.1‖ < 1 / 3 ↔
      (x.1.1 (linkCyc T hlink v k₀)) ^ 2 +
        x.1.1 (linkCyc T hlink v k₀) * x.1.1 (linkCyc T hlink v (cycNext hd0 k₀)) +
        (x.1.1 (linkCyc T hlink v (cycNext hd0 k₀))) ^ 2 < 1 / 9 := by
    rw [← sq_norm_bary]
    change ‖sectorCoord T hlink v k₀ x.1‖ < 1 / 3 ↔ ‖sectorCoord T hlink v k₀ x.1‖ ^ 2 < 1 / 9
    constructor
    · intro h; nlinarith [norm_nonneg (sectorCoord T hlink v k₀ x.1)]
    · intro h; nlinarith [norm_nonneg (sectorCoord T hlink v k₀ x.1)]
  rw [hlt_iff, hsq_iff]
  constructor
  · intro hx; exact hx.2 k₀
  · intro hq0
    refine ⟨vertSectorClosed_val_gt_half T hlink hk₀, fun k => ?_⟩
    by_cases hk : k = k₀
    · subst hk; exact hq0
    have hnn1 := x.1.2.1 (linkCyc T hlink v k₀)
    have hnn2 := x.1.2.1 (linkCyc T hlink v (cycNext hd0 k₀))
    by_cases h1 : k = cycNext hd0 k₀
    · have h0 : x.1.1 (linkCyc T hlink v (cycNext hd0 k)) = 0 := by
        apply hk₀.1
        simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨linkCyc_ne T hlink v _, fun h => ?_, fun h => ?_⟩
        · have h2' : cycNext hd0 k = k₀ := linkCyc_inj T hlink v h
          rw [h1] at h2'
          exact cycNext_cycNext_ne hd k₀ h2'
        · exact cycNext_ne_self hd k ((linkCyc_inj T hlink v h).trans h1.symm)
      rw [h0, h1]; nlinarith only [hq0, hnn1, hnn2]
    by_cases h2 : k₀ = cycNext hd0 k
    · have h0 : x.1.1 (linkCyc T hlink v k) = 0 := by
        apply hk₀.1
        simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨linkCyc_ne T hlink v k, fun h => hk (linkCyc_inj T hlink v h), fun h => ?_⟩
        have h2' : k = cycNext hd0 k₀ := linkCyc_inj T hlink v h
        rw [h2] at h2'
        exact cycNext_cycNext_ne hd k h2'.symm
      rw [h0, ← h2]; nlinarith only [hq0, hnn1, hnn2]
    have ha0 : x.1.1 (linkCyc T hlink v k) = 0 := by
      apply hk₀.1
      simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨linkCyc_ne T hlink v k, fun h => hk (linkCyc_inj T hlink v h), fun h => h1 (linkCyc_inj T hlink v h)⟩
    have hb0 : x.1.1 (linkCyc T hlink v (cycNext hd0 k)) = 0 := by
      apply hk₀.1
      simp only [linkTri, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨linkCyc_ne T hlink v _, fun h => h2 (linkCyc_inj T hlink v h).symm, fun h => ?_⟩
      have heq := congrArg (cycPrev hd0) (linkCyc_inj T hlink v h)
      rw [cycPrev_next, cycPrev_next] at heq
      exact hk heq
    rw [ha0, hb0]; norm_num

noncomputable def vertInvFun (v : Fin m) (w : ℂ) : Surf T :=
  if hw : w ∈ Metric.closedBall (0 : ℂ) (vertRad T hlink v) then
    ((vertHomeo T hlink v).symm ⟨w, hw⟩).1
  else
    ((vertHomeo T hlink v).symm ⟨0, Metric.mem_closedBall_self (le_of_lt (vertRad_pos T hlink v))⟩).1

noncomputable def vertChart (v : Fin m) : OpenPartialHomeomorph (Surf T) ℂ where
  toFun := vertToFun T hlink v
  invFun := vertInvFun T hlink v
  source := vertOpen T hlink v
  target := Metric.ball (0 : ℂ) (vertRad T hlink v)
  map_source' := by
    intro x hx
    have hcl := vertOpen_subset_vertClosed T hlink v hx
    rw [Metric.mem_ball, dist_zero_right]
    exact (mem_vertOpen_iff T hlink ⟨x, hcl⟩).mp hx
  map_target' := by
    intro w hw
    have hcl : w ∈ Metric.closedBall (0 : ℂ) (vertRad T hlink v) := Metric.ball_subset_closedBall hw
    simp only [vertInvFun, dif_pos hcl]
    rw [mem_vertOpen_iff T hlink]
    have heq : vertToFun T hlink v ((vertHomeo T hlink v).symm ⟨w, hcl⟩).1 = w :=
      congrArg Subtype.val ((vertHomeo T hlink v).apply_symm_apply ⟨w, hcl⟩)
    rw [heq]
    rwa [Metric.mem_ball, dist_zero_right] at hw
  left_inv' := by
    intro x hx
    have hcl := vertOpen_subset_vertClosed T hlink v hx
    have hball : vertToFun T hlink v x ∈ Metric.closedBall (0 : ℂ) (vertRad T hlink v) :=
      vertToFun_mem_closedBall T hlink ⟨x, hcl⟩
    simp only [vertInvFun, dif_pos hball]
    exact congrArg Subtype.val ((vertHomeo T hlink v).symm_apply_apply ⟨x, hcl⟩)
  right_inv' := by
    intro w hw
    have hcl : w ∈ Metric.closedBall (0 : ℂ) (vertRad T hlink v) := Metric.ball_subset_closedBall hw
    simp only [vertInvFun, dif_pos hcl]
    exact congrArg Subtype.val ((vertHomeo T hlink v).apply_symm_apply ⟨w, hcl⟩)
  open_source := isOpen_vertOpen T hlink v
  open_target := Metric.isOpen_ball
  continuousOn_toFun := (continuousOn_vertToFun T hlink v).mono (vertOpen_subset_vertClosed T hlink v)
  continuousOn_invFun := by
    have hcont : ContinuousOn (fun w : ℂ => vertInvFun T hlink v w) (Metric.closedBall 0 (vertRad T hlink v)) := by
      have hf : Continuous (fun w : Metric.closedBall (0 : ℂ) (vertRad T hlink v) =>
          ((vertHomeo T hlink v).symm w).1) :=
        continuous_subtype_val.comp (vertHomeo T hlink v).symm.continuous
      rw [continuousOn_iff_continuous_domRestrict]
      refine hf.congr fun w => ?_
      change ((vertHomeo T hlink v).symm w).1 = vertInvFun T hlink v w.1
      rw [vertInvFun, dif_pos w.2]
    exact hcont.mono Metric.ball_subset_closedBall

/-! ### Part 5: Smooth compatibility of all chart pairs -/

lemma symm_trans_self_mem_contDiffGroupoid (e : OpenPartialHomeomorph (Surf T) ℂ) :
    e.symm.trans e ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  have heq_src : (e.symm.trans e).source = e.target := by
    ext z; simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage, and_iff_left_iff_imp]
    exact fun hz => e.map_target hz
  have heq_tgt : (e.symm.trans e).target = e.target := by
    ext z; simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      Set.mem_inter_iff, Set.mem_preimage, and_iff_left_iff_imp]
    exact fun hz => e.map_target hz
  have h1 : ContDiffOn ℝ ∞ (e.symm.trans e) (e.symm.trans e).source := by
    rw [heq_src]
    exact contDiffOn_id.congr fun z hz => e.right_inv hz
  have h2 : ContDiffOn ℝ ∞ (e.symm.trans e).symm (e.symm.trans e).target := by
    rw [heq_tgt]
    exact contDiffOn_id.congr fun z hz => e.right_inv hz
  exact ⟨by simpa using h1, by simpa using h2⟩

lemma mem_contDiffGroupoid_of_source_empty {e : OpenPartialHomeomorph ℂ ℂ}
    (h : e.source = ∅) : e ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  have ht : e.target = ∅ := by
    ext y; simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    have hs := e.map_target hy
    rw [h] at hs
    exact hs
  exact ⟨by simp [h], by simp [ht]⟩

lemma vert_vert_compatible (v₁ v₂ : Fin m) :
    (vertChart T hlink v₁).symm.trans (vertChart T hlink v₂) ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) := by
  by_cases hv : v₁ = v₂
  · subst hv
    exact symm_trans_self_mem_contDiffGroupoid T (vertChart T hlink v₁)
  · apply mem_contDiffGroupoid_of_source_empty
    ext w
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
    intro hw hx2
    have hx1 : (vertChart T hlink v₁).symm w ∈ (vertChart T hlink v₁).source :=
      (vertChart T hlink v₁).map_target hw
    set x : Surf T := (vertChart T hlink v₁).symm w
    have h1 : 1 / 2 < x.1 v₁ := hx1.1
    have h2 : 1 / 2 < x.1 v₂ := hx2.1
    have hsum : x.1 v₁ + x.1 v₂ ≤ 1 := by
      have hpair : ({v₁, v₂} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun u _ _ => x.2.1 u)
      rw [Finset.sum_pair hv, x.2.2.1] at hle
      exact hle
    linarith

lemma edge_edge_contDiffOn {u₁ v₁ u₂ v₂ : Fin m} (he₁ : IsEdge T u₁ v₁) (he₂ : IsEdge T u₂ v₂) :
    ContDiffOn ℝ ∞ ((edgeChart T hlink he₂) ∘ (edgeChart T hlink he₁).symm)
      ((edgeChart T hlink he₁).symm.trans (edgeChart T hlink he₂)).source := by
  rw [((edgeChart T hlink he₁).symm.trans (edgeChart T hlink he₂)).open_source.contDiffOn_iff]
  intro z₀ hz₀
  set x₀ : Surf T := (edgeChart T hlink he₁).symm z₀
  have hz₀_rh : z₀ ∈ rhombSet := hz₀.1
  have hx₀_e1 : x₀ ∈ (edgeChart T hlink he₁).source := (edgeChart T hlink he₁).map_target hz₀_rh
  have hx₀_e2 : x₀ ∈ (edgeChart T hlink he₂).source := hz₀.2
  have hs3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  -- Helper: on any fixed triangle {u₁, v₁, w} (either z.im > 0 or z.im < 0), edgeChart₂ ∘ edgeChart₁⁻¹ is real-affine
  by_cases hsame : ({u₁, v₁} : Finset (Fin m)) = {u₂, v₂}
  · -- Same unordered edge!
    have hcases : (u₂ = u₁ ∧ v₂ = v₁) ∨ (u₂ = v₁ ∧ v₂ = u₁) := by
      have hu2 : u₂ ∈ ({u₁, v₁} : Finset (Fin m)) := by rw [hsame]; simp
      have hv2 : v₂ ∈ ({u₁, v₁} : Finset (Fin m)) := by rw [hsame]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu2 hv2
      rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl
      · exact absurd rfl he₂.1
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl he₂.1
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hev : ((edgeChart T hlink he₂) ∘ (edgeChart T hlink he₁).symm) =ᶠ[𝓝 z₀] id := by
        filter_upwards [isOpen_rhombSet.mem_nhds hz₀_rh] with z hz
        exact (edgeChart T hlink he₁).right_inv hz
      exact contDiffAt_id.congr_of_eventuallyEq hev
    · rcases edge_opp_symm T hlink he₁ with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
      · -- z ↦ 1 - z
        have hev : ((edgeChart T hlink he₂) ∘ (edgeChart T hlink he₁).symm) =ᶠ[𝓝 z₀]
            fun z : ℂ => (1 : ℂ) - z := by
          filter_upwards [isOpen_rhombSet.mem_nhds hz₀_rh] with z hz
          have hx := (edgeChart T hlink he₁).map_target hz
          have hzr := (edgeChart T hlink he₁).right_inv hz
          have hsum := (surf_edge_sum_and_zero T hlink he₁ hx.1 hx.2).2
          change edgeToFun T hlink he₂ ((edgeChart T hlink he₁).symm z) = 1 - z
          conv_rhs => rw [← hzr]
          rw [edgeToFun, hw1, hw2]
          change _ = 1 - edgeToFun T hlink he₁ ((edgeChart T hlink he₁).symm z)
          unfold edgeToFun
          have hsumC : (((edgeChart T hlink he₁).symm z).1 v₂ : ℂ) +
              (((edgeChart T hlink he₁).symm z).1 u₂ : ℂ) +
              (((edgeChart T hlink he₁).symm z).1 (edgeW1 T hlink he₁) : ℂ) +
              (((edgeChart T hlink he₁).symm z).1 (edgeW2 T hlink he₁) : ℂ) = 1 := by
            exact_mod_cast hsum
          have hom := om_add_conj
          linear_combination hsumC +
            (((edgeChart T hlink he₁).symm z).1 (edgeW2 T hlink he₁) : ℂ) * hom +
            (((edgeChart T hlink he₁).symm z).1 (edgeW1 T hlink he₁) : ℂ) * hom
        exact (contDiffAt_const.sub contDiffAt_id).congr_of_eventuallyEq hev
      · -- z ↦ 1 - conj z
        have hev : ((edgeChart T hlink he₂) ∘ (edgeChart T hlink he₁).symm) =ᶠ[𝓝 z₀]
            fun z : ℂ => (1 : ℂ) + (z.re : ℂ) * (-1) + (z.im : ℂ) * Complex.I := by
          filter_upwards [isOpen_rhombSet.mem_nhds hz₀_rh] with z hz
          have hx := (edgeChart T hlink he₁).map_target hz
          have hzr := (edgeChart T hlink he₁).right_inv hz
          have hsum := (surf_edge_sum_and_zero T hlink he₁ hx.1 hx.2).2
          change edgeToFun T hlink he₂ ((edgeChart T hlink he₁).symm z) = _
          have h1conj : (1 : ℂ) + (z.re : ℂ) * (-1) + (z.im : ℂ) * Complex.I = 1 - (starRingEnd ℂ) z := by
            apply Complex.ext
            · simp; ring
            · simp
          rw [h1conj]
          conv_rhs => rw [← hzr]
          rw [edgeToFun, hw1, hw2]
          change _ = 1 - (starRingEnd ℂ) (edgeToFun T hlink he₁ ((edgeChart T hlink he₁).symm z))
          unfold edgeToFun
          simp only [map_add, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
          have hsumC : (((edgeChart T hlink he₁).symm z).1 v₂ : ℂ) +
              (((edgeChart T hlink he₁).symm z).1 u₂ : ℂ) +
              (((edgeChart T hlink he₁).symm z).1 (edgeW1 T hlink he₁) : ℂ) +
              (((edgeChart T hlink he₁).symm z).1 (edgeW2 T hlink he₁) : ℂ) = 1 := by
            exact_mod_cast hsum
          have hom := om_add_conj
          linear_combination hsumC +
            (((edgeChart T hlink he₁).symm z).1 (edgeW1 T hlink he₁) : ℂ) * hom +
            (((edgeChart T hlink he₁).symm z).1 (edgeW2 T hlink he₁) : ℂ) * hom
        exact (contDiff_realAffine 1 (-1) Complex.I).contDiffAt.congr_of_eventuallyEq hev
  · -- Different unordered edges: x₀ lies in the interior of ONE triangle (so z₀.im ≠ 0)!
    have him_ne : z₀.im ≠ 0 := by
      intro him0
      have hd1 := edge_distinct T hlink he₁
      have hw1_0 : x₀.1 (edgeW1 T hlink he₁) = 0 := by
        rw [edgeChart_symm_val T hlink he₁ hz₀_rh]
        simp [edgeInvCoords, hd1.2.1.symm, hd1.2.2.2.1.symm, him0]
      have hw2_0 : x₀.1 (edgeW2 T hlink he₁) = 0 := by
        rw [edgeChart_symm_val T hlink he₁ hz₀_rh]
        simp [edgeInvCoords, hd1.2.2.1.symm, hd1.2.2.2.2.1.symm, hd1.2.2.2.2.2.symm, him0]
      have hsupp : ∀ w, x₀.1 w ≠ 0 → w ∈ ({u₁, v₁} : Finset (Fin m)) := by
        intro w hne
        rcases surf_edge_dichotomy T hlink he₁ hx₀_e1.1 hx₀_e1.2 with h1 | h2
        · have hm : w ∈ ({u₁, v₁, edgeW1 T hlink he₁} : Finset (Fin m)) :=
            by_contra fun hn => hne (h1 w hn)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hw1_0 hne
        · have hm : w ∈ ({u₁, v₁, edgeW2 T hlink he₁} : Finset (Fin m)) :=
            by_contra fun hn => hne (h2 w hn)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hw2_0 hne
      have hu2_in : u₂ ∈ ({u₁, v₁} : Finset (Fin m)) := hsupp u₂ (ne_of_gt hx₀_e2.1)
      have hv2_in : v₂ ∈ ({u₁, v₁} : Finset (Fin m)) := hsupp v₂ (ne_of_gt hx₀_e2.2)
      have hsub : ({u₂, v₂} : Finset (Fin m)) ⊆ {u₁, v₁} := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hcard_eq : ({u₂, v₂} : Finset (Fin m)).card = ({u₁, v₁} : Finset (Fin m)).card := by
        rw [Finset.card_pair he₂.1, Finset.card_pair he₁.1]
      exact hsame (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)).symm
    -- For each w ∈ Fin m, z ↦ ((edgeChart he₁).symm z).1 w is locally real-affine near z₀!
    have hcoord_aff : ∀ w : Fin m, ∃ a b c : ℝ,
        (fun z : ℂ => ((edgeChart T hlink he₁).symm z).1 w) =ᶠ[𝓝 z₀]
          fun z : ℂ => a + b * z.re + c * z.im := by
      intro w
      rcases lt_or_gt_of_ne him_ne with hneg | hpos
      · have hnhd : { z : ℂ | z ∈ rhombSet ∧ z.im < 0 } ∈ 𝓝 z₀ :=
          (isOpen_rhombSet.inter (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ⟨hz₀_rh, hneg⟩
        by_cases hwu : w = u₁
        · refine ⟨1, -1, 1 / Real.sqrt 3, ?_⟩
          filter_upwards [hnhd] with z ⟨hz, hzim⟩
          rw [edgeChart_symm_val T hlink he₁ hz, edgeInvCoords, if_pos hwu, abs_of_neg hzim]
          ring
        by_cases hwv : w = v₁
        · refine ⟨0, 1, 1 / Real.sqrt 3, ?_⟩
          filter_upwards [hnhd] with z ⟨hz, hzim⟩
          rw [edgeChart_symm_val T hlink he₁ hz, edgeInvCoords, if_neg hwu, if_pos hwv, abs_of_neg hzim]
          ring
        by_cases hww1 : w = edgeW1 T hlink he₁
        · refine ⟨0, 0, 0, ?_⟩
          filter_upwards [hnhd] with z ⟨hz, hzim⟩
          have hn : 2 * z.im / Real.sqrt 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) sqrt3_pos.le
          rw [edgeChart_symm_val T hlink he₁ hz, edgeInvCoords, if_neg hwu, if_neg hwv, if_pos hww1, max_eq_left hn]
          ring
        by_cases hww2 : w = edgeW2 T hlink he₁
        · refine ⟨0, 0, -(2 / Real.sqrt 3), ?_⟩
          filter_upwards [hnhd] with z ⟨hz, hzim⟩
          have hp : 0 ≤ -(2 * z.im / Real.sqrt 3) := by
            have : 2 * z.im / Real.sqrt 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) sqrt3_pos.le
            linarith
          rw [edgeChart_symm_val T hlink he₁ hz, edgeInvCoords, if_neg hwu, if_neg hwv, if_neg hww1, if_pos hww2, max_eq_right hp]
          ring
        · refine ⟨0, 0, 0, ?_⟩
          filter_upwards [hnhd] with z ⟨hz, _⟩
          rw [edgeChart_symm_val T hlink he₁ hz, edgeInvCoords, if_neg hwu, if_neg hwv, if_neg hww1, if_neg hww2]
          ring
      · have hnhd : { z : ℂ | z ∈ rhombSet ∧ 0 < z.im } ∈ 𝓝 z₀ :=
          (isOpen_rhombSet.inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds ⟨hz₀_rh, hpos⟩
        by_cases hwu : w = u₁
        · refine ⟨1, -1, -(1 / Real.sqrt 3), ?_⟩
          filter_upwards [hnhd] with z ⟨hz, hzim⟩
          rw [edgeChart_symm_val T hlink he₁ hz, edgeInvCoords, if_pos hwu, abs_of_pos hzim]
          ring
        by_cases hwv : w = v₁
        · refine ⟨0, 1, -(1 / Real.sqrt 3), ?_⟩
          filter_upwards [hnhd] with z ⟨hz, hzim⟩
          rw [edgeChart_symm_val T hlink he₁ hz, edgeInvCoords, if_neg hwu, if_pos hwv, abs_of_pos hzim]
          ring
        by_cases hww1 : w = edgeW1 T hlink he₁
        · refine ⟨0, 0, 2 / Real.sqrt 3, ?_⟩
          filter_upwards [hnhd] with z ⟨hz, hzim⟩
          have hp : 0 ≤ 2 * z.im / Real.sqrt 3 := div_nonneg (by linarith) sqrt3_pos.le
          rw [edgeChart_symm_val T hlink he₁ hz, edgeInvCoords, if_neg hwu, if_neg hwv, if_pos hww1, max_eq_right hp]
          ring
        by_cases hww2 : w = edgeW2 T hlink he₁
        · refine ⟨0, 0, 0, ?_⟩
          filter_upwards [hnhd] with z ⟨hz, hzim⟩
          have hn : -(2 * z.im / Real.sqrt 3) ≤ 0 := by
            have : 0 ≤ 2 * z.im / Real.sqrt 3 := div_nonneg (by linarith) sqrt3_pos.le
            linarith
          rw [edgeChart_symm_val T hlink he₁ hz, edgeInvCoords, if_neg hwu, if_neg hwv, if_neg hww1, if_pos hww2, max_eq_left hn]
          ring
        · refine ⟨0, 0, 0, ?_⟩
          filter_upwards [hnhd] with z ⟨hz, _⟩
          rw [edgeChart_symm_val T hlink he₁ hz, edgeInvCoords, if_neg hwu, if_neg hwv, if_neg hww1, if_neg hww2]
          ring
    have hcont_coord : ∀ w : Fin m, ContDiffAt ℝ ∞ (fun z : ℂ => (((edgeChart T hlink he₁).symm z).1 w : ℂ)) z₀ := by
      intro w
      obtain ⟨a, b, c, hev⟩ := hcoord_aff w
      have hevC : (fun z : ℂ => (((edgeChart T hlink he₁).symm z).1 w : ℂ)) =ᶠ[𝓝 z₀]
          fun z : ℂ => (a : ℂ) + (z.re : ℂ) * (b : ℂ) + (z.im : ℂ) * (c : ℂ) := by
        filter_upwards [hev] with z hz
        rw [hz]; push_cast; ring
      exact (contDiff_realAffine a b c).contDiffAt.congr_of_eventuallyEq hevC
    exact ((hcont_coord v₂).add ((hcont_coord (edgeW1 T hlink he₂)).mul contDiffAt_const)).add
      ((hcont_coord (edgeW2 T hlink he₂)).mul contDiffAt_const)

lemma edge_edge_compatible {u₁ v₁ u₂ v₂ : Fin m} (he₁ : IsEdge T u₁ v₁) (he₂ : IsEdge T u₂ v₂) :
    (edgeChart T hlink he₁).symm.trans (edgeChart T hlink he₂) ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  refine ⟨?_, ?_⟩
  · simpa using edge_edge_contDiffOn T hlink he₁ he₂
  · simpa using edge_edge_contDiffOn T hlink he₂ he₁

lemma powReal_mul_om {d : ℕ} (_hd : 3 ≤ d) {z : ℂ} (hz : z ∈ rhombSet) (hzim : z.im ≤ 0) :
    powReal ((6 : ℝ) / (d : ℝ)) (om * z) =
      Complex.exp ((((2 * Real.pi / (d : ℝ)) : ℝ) : ℂ) * Complex.I) *
        powReal ((6 : ℝ) / (d : ℝ)) z := by
  have hzre := rhombSet_re_pos hz
  have hz0 : z ≠ 0 := fun h => by rw [h] at hzre; simp at hzre
  have harg := rhombSet_arg_lt hz
  have harg_le0 : z.arg ≤ 0 := by
    by_contra hgt; push Not at hgt
    have him_eq : z.im = ‖z‖ * Real.sin z.arg := by
      have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im] at h
      exact h.symm
    have hsin : 0 < Real.sin z.arg :=
      Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [harg.2, Real.pi_pos])
    have hpos : 0 < ‖z‖ * Real.sin z.arg := mul_pos (norm_pos_iff.mpr hz0) hsin
    linarith
  have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have homz : om * z = (‖z‖ : ℂ) * Complex.exp (((z.arg + Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hpolar, om]
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [homz, powReal_polar _ (norm_pos_iff.mpr hz0) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  conv_rhs => rw [hpolar, powReal_polar _ (norm_pos_iff.mpr hz0) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma sectorRot_prev_mul {d : ℕ} (hd : 3 ≤ d) (j : Fin d) :
    sectorRot d (cycPrev (by omega) j) *
      Complex.exp ((((2 * Real.pi / (d : ℝ)) : ℝ) : ℂ) * Complex.I) =
    sectorRot d j := by
  unfold sectorRot
  rw [← Complex.exp_add]
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  by_cases hj0 : j.val = 0
  · have hp : (cycPrev (by omega) j).val = d - 1 := by
      dsimp [cycPrev]; simp [hj0, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
    rw [hp, hj0]
    have h1 : (((2 * Real.pi * ((d - 1 : ℕ) : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I +
        (((2 * Real.pi / (d : ℝ)) : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      have hd1 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
      have hr : 2 * Real.pi * ((d - 1 : ℕ) : ℝ) / (d : ℝ) + 2 * Real.pi / (d : ℝ) = 2 * Real.pi := by
        rw [← add_div,
          show 2 * Real.pi * ((d - 1 : ℕ) : ℝ) + 2 * Real.pi = 2 * Real.pi * (d : ℝ) by
            linear_combination 2 * Real.pi * hd1,
          mul_div_cancel_right₀ _ hdpos.ne']
      rw [← add_mul, ← Complex.ofReal_add, hr]
      push_cast; ring
    rw [h1, Complex.exp_two_pi_mul_I]
    simp
  · have hp : (cycPrev (by omega) j).val = j.val - 1 := by
      dsimp [cycPrev]
      rw [show j.val + d - 1 = (j.val - 1) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hp]
    congr 1
    have hj1 : ((j.val - 1 : ℕ) : ℝ) + 1 = (j.val : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j.val)]; simp
    have hr : 2 * Real.pi * ((j.val - 1 : ℕ) : ℝ) / (d : ℝ) + 2 * Real.pi / (d : ℝ) =
        2 * Real.pi * (j.val : ℝ) / (d : ℝ) := by
      rw [← add_div,
        show 2 * Real.pi * ((j.val - 1 : ℕ) : ℝ) + 2 * Real.pi = 2 * Real.pi * (j.val : ℝ) by
          linear_combination 2 * Real.pi * hj1]
    rw [← add_mul, ← Complex.ofReal_add, hr]

lemma vert_edge_head_compatible {p v : Fin m} (he : IsEdge T p v) :
    (edgeChart T hlink he).symm.trans (vertChart T hlink p) ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  have hd := linkDeg_ge T hlink p
  have hd0 : 0 < linkDeg T hlink p := by omega
  have hdR : (0 : ℝ) < (linkDeg T hlink p : ℝ) := by positivity
  have hinv_pow : ∀ (c : ℂ) (z : ℂ),
      c ≠ 0 → z ∈ rhombSet →
      let w := c * powReal ((6 : ℝ) / (linkDeg T hlink p : ℝ)) z
      c⁻¹ * w ∈ Complex.slitPlane ∧
      powReal ((linkDeg T hlink p : ℝ) / 6) (c⁻¹ * w) = z := by
    intro c z hc hzr
    have hzre := rhombSet_re_pos hzr
    have hz0 : z ≠ 0 := fun h => by rw [h] at hzre; simp at hzre
    have harg := rhombSet_arg_lt hzr
    have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    have hcw : c⁻¹ * (c * powReal ((6 : ℝ) / (linkDeg T hlink p : ℝ)) z) =
        powReal ((6 : ℝ) / (linkDeg T hlink p : ℝ)) z := by
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    dsimp only
    rw [hcw]
    have hpw : powReal ((6 : ℝ) / (linkDeg T hlink p : ℝ)) z =
        ((‖z‖ ^ ((6 : ℝ) / (linkDeg T hlink p : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((((6 : ℝ) / (linkDeg T hlink p : ℝ) * z.arg : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hpolar]
      exact powReal_polar _ (norm_pos_iff.mpr hz0) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hα_pos : 0 < (6 : ℝ) / (linkDeg T hlink p : ℝ) := by positivity
    have hα_le : (6 : ℝ) / (linkDeg T hlink p : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hdR]
      have hd3 : (3 : ℝ) ≤ (linkDeg T hlink p : ℝ) := by exact_mod_cast hd
      linarith
    have hang_lo : -Real.pi < (6 : ℝ) / (linkDeg T hlink p : ℝ) * z.arg := by
      rcases le_total 0 z.arg with hnn | hnp
      · nlinarith only [hα_pos, hnn, Real.pi_pos]
      · nlinarith only [hα_le, hnp, harg.1, Real.pi_pos]
    have hang_hi : (6 : ℝ) / (linkDeg T hlink p : ℝ) * z.arg < Real.pi := by
      rcases le_total 0 z.arg with hnn | hnp
      · nlinarith only [hα_le, hnn, harg.2, Real.pi_pos]
      · nlinarith only [hα_pos, hnp, Real.pi_pos]
    have hrp : 0 < ‖z‖ ^ ((6 : ℝ) / (linkDeg T hlink p : ℝ)) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _
    refine ⟨?_, ?_⟩
    · rw [hpw]
      rw [Complex.mem_slitPlane_iff]
      by_cases h0 : (6 : ℝ) / (linkDeg T hlink p : ℝ) * z.arg = 0
      · left; rw [h0]; simpa using hrp
      · right
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
        refine mul_ne_zero hrp.ne' ?_
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt hang_lo).ne
        · exact (Real.sin_pos_of_pos_of_lt_pi hgt hang_hi).ne'
    · rw [hpw, powReal_polar _ hrp hang_lo (le_of_lt hang_hi)]
      rw [← Real.rpow_mul (norm_nonneg z),
        show (6 : ℝ) / (linkDeg T hlink p : ℝ) * ((linkDeg T hlink p : ℝ) / 6) = 1 by field_simp [hdR.ne'],
        Real.rpow_one]
      have hmul : (linkDeg T hlink p : ℝ) / 6 * ((6 : ℝ) / (linkDeg T hlink p : ℝ) * z.arg) = z.arg := by
        field_simp [hdR.ne']
      rw [hmul, ← hpolar]
  let j : Fin (linkDeg T hlink p) := edgeIdx T hlink he
  let c : ℂ := sectorRot (linkDeg T hlink p) j
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  have hfwd_eq : ∀ z ∈ rhombSet,
      vertToFun T hlink p ((edgeChart T hlink he).symm z) =
        c * powReal ((6 : ℝ) / (linkDeg T hlink p : ℝ)) z := by
    intro z hz
    have hzr := (edgeChart T hlink he).right_inv hz
    by_cases him : 0 ≤ z.im
    · have htri : linkTri T hlink p j = {p, v, edgeW1 T hlink he} := by
        simp [linkTri, j, edgeIdx_spec, edgeW1]
      have hsupp : ∀ w, w ∉ linkTri T hlink p j → ((edgeChart T hlink he).symm z).1 w = 0 := by
        intro w hw
        rw [htri] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [edgeChart_symm_val T hlink he hz]
        simp only [edgeInvCoords, hw.1, hw.2.1, hw.2.2, ite_false]
        split_ifs
        · exact max_eq_left (by
            have : 0 ≤ 2 * z.im / Real.sqrt 3 := div_nonneg (by linarith) sqrt3_pos.le
            linarith)
        · rfl
      rw [vertToFun_eq_sectorMap T hlink hsupp, sectorMap]
      have hsc : sectorCoord T hlink p j ((edgeChart T hlink he).symm z) = z := by
        have hw2_0 : ((edgeChart T hlink he).symm z).1 (edgeW2 T hlink he) = 0 := by
          apply hsupp
          rw [htri]
          have hd1 := edge_distinct T hlink he
          simp [hd1.2.2.1.symm, hd1.2.2.2.2.1.symm, hd1.2.2.2.2.2.symm]
        conv_rhs => rw [← hzr]
        change (((edgeChart T hlink he).symm z).1 (linkCyc T hlink p j) : ℂ) +
            (((edgeChart T hlink he).symm z).1 (linkCyc T hlink p (cycNext hd0 j)) : ℂ) * om =
          (((edgeChart T hlink he).symm z).1 v : ℂ) +
            (((edgeChart T hlink he).symm z).1 (edgeW1 T hlink he) : ℂ) * om +
            (((edgeChart T hlink he).symm z).1 (edgeW2 T hlink he) : ℂ) * (starRingEnd ℂ) om
        have hjv : linkCyc T hlink p j = v := edgeIdx_spec T hlink he
        have hjw1 : linkCyc T hlink p (cycNext hd0 j) = edgeW1 T hlink he := rfl
        rw [hjv, hjw1, hw2_0]
        simp
      rw [hsc]
    · push Not at him
      have htri : linkTri T hlink p (cycPrev hd0 j) = {p, edgeW2 T hlink he, v} := by
        simp [linkTri, j, cycNext_prev, edgeIdx_spec, edgeW2]
      have hsupp : ∀ w, w ∉ linkTri T hlink p (cycPrev hd0 j) → ((edgeChart T hlink he).symm z).1 w = 0 := by
        intro w hw
        rw [htri] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [edgeChart_symm_val T hlink he hz]
        simp only [edgeInvCoords, hw.1, hw.2.2, ite_false]
        split_ifs
        · exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) sqrt3_pos.le)
        · exact absurd ‹w = edgeW2 T hlink he› hw.2.1
        · rfl
      rw [vertToFun_eq_sectorMap T hlink hsupp, sectorMap]
      have hsc : sectorCoord T hlink p (cycPrev hd0 j) ((edgeChart T hlink he).symm z) = om * z := by
        have hw1_0 : ((edgeChart T hlink he).symm z).1 (edgeW1 T hlink he) = 0 := by
          apply hsupp
          rw [htri]
          have hd1 := edge_distinct T hlink he
          simp [hd1.2.1.symm, hd1.2.2.2.1.symm, hd1.2.2.2.2.2]
        conv_rhs => rw [← hzr]
        change (((edgeChart T hlink he).symm z).1 (linkCyc T hlink p (cycPrev hd0 j)) : ℂ) +
            (((edgeChart T hlink he).symm z).1 (linkCyc T hlink p (cycNext hd0 (cycPrev hd0 j))) : ℂ) * om =
          om * ((((edgeChart T hlink he).symm z).1 v : ℂ) +
            (((edgeChart T hlink he).symm z).1 (edgeW1 T hlink he) : ℂ) * om +
            (((edgeChart T hlink he).symm z).1 (edgeW2 T hlink he) : ℂ) * (starRingEnd ℂ) om)
        have hjv : linkCyc T hlink p (cycNext hd0 (cycPrev hd0 j)) = v := by
          rw [cycNext_prev]; exact edgeIdx_spec T hlink he
        have hjw2 : linkCyc T hlink p (cycPrev hd0 j) = edgeW2 T hlink he := rfl
        rw [hjv, hjw2, hw1_0]
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        have h1 := om_conj_mul
        linear_combination -(((edgeChart T hlink he).symm z).1 (edgeW2 T hlink he) : ℂ) * h1
      rw [hsc, powReal_mul_om hd hz (le_of_lt him), ← mul_assoc, sectorRot_prev_mul hd j]
  refine ⟨?_, ?_⟩
  · have hfwd : ContDiffOn ℝ ∞ ((edgeChart T hlink he).symm.trans (vertChart T hlink p))
        ((edgeChart T hlink he).symm.trans (vertChart T hlink p)).source := by
      rw [((edgeChart T hlink he).symm.trans (vertChart T hlink p)).open_source.contDiffOn_iff]
      intro z₀ hz₀
      have hz₀_rh : z₀ ∈ rhombSet := hz₀.1
      have hev : (fun z => ((edgeChart T hlink he).symm.trans (vertChart T hlink p)) z) =ᶠ[𝓝 z₀]
          fun z => c * powReal ((6 : ℝ) / (linkDeg T hlink p : ℝ)) z := by
        filter_upwards [isOpen_rhombSet.mem_nhds hz₀_rh] with z hz
        exact hfwd_eq z hz
      exact (contDiffAt_const.mul (contDiffAt_powReal _ (Or.inl (rhombSet_re_pos hz₀_rh)))).congr_of_eventuallyEq hev
    simpa using hfwd
  · have hbwd : ContDiffOn ℝ ∞ ((edgeChart T hlink he).symm.trans (vertChart T hlink p)).symm
        ((edgeChart T hlink he).symm.trans (vertChart T hlink p)).target := by
      rw [((edgeChart T hlink he).symm.trans (vertChart T hlink p)).open_target.contDiffOn_iff]
      intro w₀ hw₀
      have hw₀_src : w₀ ∈ ((vertChart T hlink p).symm.trans (edgeChart T hlink he)).source := by
        simpa [OpenPartialHomeomorph.trans_target] using hw₀
      set z₀ := (edgeChart T hlink he) ((vertChart T hlink p).symm w₀)
      have hz₀_rh : z₀ ∈ rhombSet := (edgeChart T hlink he).map_source hw₀_src.2
      have hw₀_eq : w₀ = c * powReal ((6 : ℝ) / (linkDeg T hlink p : ℝ)) z₀ := by
        have h1 := hfwd_eq z₀ hz₀_rh
        have h2 : (edgeChart T hlink he).symm z₀ = (vertChart T hlink p).symm w₀ :=
          (edgeChart T hlink he).left_inv hw₀_src.2
        rw [h2] at h1
        change (vertChart T hlink p) ((vertChart T hlink p).symm w₀) = _ at h1
        rw [(vertChart T hlink p).right_inv hw₀_src.1] at h1
        exact h1
      have hcw_slit : c⁻¹ * w₀ ∈ Complex.slitPlane := by
        rw [hw₀_eq]; exact (hinv_pow c z₀ hc_ne hz₀_rh).1
      have hev : (fun w => ((edgeChart T hlink he).symm.trans (vertChart T hlink p)).symm w) =ᶠ[𝓝 w₀]
          fun w => powReal ((linkDeg T hlink p : ℝ) / 6) (c⁻¹ * w) := by
        filter_upwards [((vertChart T hlink p).symm.trans (edgeChart T hlink he)).open_source.mem_nhds hw₀_src] with w hw
        set z := (edgeChart T hlink he) ((vertChart T hlink p).symm w)
        have hz_rh : z ∈ rhombSet := (edgeChart T hlink he).map_source hw.2
        have hw_eq : w = c * powReal ((6 : ℝ) / (linkDeg T hlink p : ℝ)) z := by
          have h1 := hfwd_eq z hz_rh
          have h2 : (edgeChart T hlink he).symm z = (vertChart T hlink p).symm w :=
            (edgeChart T hlink he).left_inv hw.2
          rw [h2] at h1
          change (vertChart T hlink p) ((vertChart T hlink p).symm w) = _ at h1
          rw [(vertChart T hlink p).right_inv hw.1] at h1
          exact h1
        change z = _
        rw [hw_eq]
        exact (hinv_pow c z hc_ne hz_rh).2.symm
      have hsm : ContDiffAt ℝ ∞ (fun w : ℂ => powReal ((linkDeg T hlink p : ℝ) / 6) (c⁻¹ * w)) w₀ :=
        (contDiffAt_powReal _ hcw_slit).comp w₀ (contDiffAt_const.mul contDiffAt_id)
      exact hsm.congr_of_eventuallyEq hev
    simpa using hbwd

lemma vert_edge_compatible (p : Fin m) {u v : Fin m} (he : IsEdge T u v) :
    (edgeChart T hlink he).symm.trans (vertChart T hlink p) ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) := by
  by_cases hpu : p = u
  · subst hpu
    exact vert_edge_head_compatible T hlink he
  by_cases hpv : p = v
  · subst hpv
    have he' := edge_symm T he
    have hcomp_ee := edge_edge_compatible T hlink he he'
    have hsrc_eq : (edgeChart T hlink he).source = (edgeChart T hlink he').source := by
      ext x; simp [edgeChart]; exact and_comm
    have heq_src : ((edgeChart T hlink he).symm.trans (vertChart T hlink p)).EqOnSource
        (((edgeChart T hlink he).symm.trans (edgeChart T hlink he')).trans
          ((edgeChart T hlink he').symm.trans (vertChart T hlink p))) := by
      refine ⟨?_, ?_⟩
      · ext z
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨hz, hv⟩
          have hx1 : (edgeChart T hlink he).symm z ∈ (edgeChart T hlink he').source := by
            rw [← hsrc_eq]; exact (edgeChart T hlink he).map_target hz
          refine ⟨⟨hz, hx1⟩, (edgeChart T hlink he').map_source hx1, ?_⟩
          simpa [(edgeChart T hlink he').left_inv hx1] using hv
        · rintro ⟨⟨hz, hx1⟩, _, hv⟩
          exact ⟨hz, by simpa [(edgeChart T hlink he').left_inv hx1] using hv⟩
      · intro z ⟨hz, _⟩
        have hx1 : (edgeChart T hlink he).symm z ∈ (edgeChart T hlink he').source := by
          rw [← hsrc_eq]; exact (edgeChart T hlink he).map_target hz
        simp only [OpenPartialHomeomorph.trans_apply]
        rw [(edgeChart T hlink he').left_inv hx1]
    exact StructureGroupoid.mem_of_eqOnSource (contDiffGroupoid ∞ 𝓘(ℝ, ℂ))
      (StructureGroupoid.trans (contDiffGroupoid ∞ 𝓘(ℝ, ℂ)) hcomp_ee
        (vert_edge_head_compatible T hlink he')) heq_src
  · by_cases hpw : p = edgeW1 T hlink he ∨ p = edgeW2 T hlink he
    · have hepu : IsEdge T p u := by
        refine ⟨hpu, ?_⟩
        rcases hpw with rfl | rfl
        · exact ⟨{u, v, edgeW1 T hlink he}, edge_tri1_mem T hlink he, by simp, by simp⟩
        · exact ⟨{u, v, edgeW2 T hlink he}, edge_tri2_mem T hlink he, by simp, by simp⟩
      have hsub : ((edgeChart T hlink he).symm.trans (vertChart T hlink p)).EqOnSource
          (((edgeChart T hlink he).symm.trans (edgeChart T hlink hepu)).trans
            ((edgeChart T hlink hepu).symm.trans (vertChart T hlink p))) := by
        refine ⟨?_, ?_⟩
        · ext z
          simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
            Set.mem_inter_iff, Set.mem_preimage]
          constructor
          · rintro ⟨hz, hvp⟩
            have hxu : 0 < ((edgeChart T hlink he).symm z).1 u :=
              ((edgeChart T hlink he).map_target hz).1
            have hxp : 0 < ((edgeChart T hlink he).symm z).1 p := by linarith [hvp.1]
            have hxpu : (edgeChart T hlink he).symm z ∈ (edgeChart T hlink hepu).source := ⟨hxp, hxu⟩
            refine ⟨⟨hz, hxpu⟩, (edgeChart T hlink hepu).map_source hxpu, ?_⟩
            simpa [(edgeChart T hlink hepu).left_inv hxpu] using hvp
          · rintro ⟨⟨hz, hxpu⟩, _, hvp⟩
            exact ⟨hz, by simpa [(edgeChart T hlink hepu).left_inv hxpu] using hvp⟩
        · intro z ⟨hz, hvp⟩
          have hxu : 0 < ((edgeChart T hlink he).symm z).1 u :=
            ((edgeChart T hlink he).map_target hz).1
          have hvp1 : 1 / 2 < ((edgeChart T hlink he).symm z).1 p := hvp.1
          have hxp : 0 < ((edgeChart T hlink he).symm z).1 p := by linarith
          have hxpu : (edgeChart T hlink he).symm z ∈ (edgeChart T hlink hepu).source := ⟨hxp, hxu⟩
          simp only [OpenPartialHomeomorph.trans_apply]
          rw [(edgeChart T hlink hepu).left_inv hxpu]
      exact StructureGroupoid.mem_of_eqOnSource (contDiffGroupoid ∞ 𝓘(ℝ, ℂ))
        (StructureGroupoid.trans (contDiffGroupoid ∞ 𝓘(ℝ, ℂ))
          (edge_edge_compatible T hlink he hepu)
          (vert_edge_head_compatible T hlink hepu)) hsub
    · push Not at hpw
      apply mem_contDiffGroupoid_of_source_empty
      ext z
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hvp
      have hx_p : ((edgeChart T hlink he).symm z).1 p = 0 := by
        rw [edgeChart_symm_val T hlink he hz]
        simp [edgeInvCoords, hpu, hpv, hpw.1, hpw.2]
      linarith [hvp.1]

/-! ### Part 6: Assemble the `ChartedSpace ℂ` and transport to `EuclideanSpace ℝ (Fin 2)` -/

lemma surf_covered (x : Surf T) :
    (∃ v : Fin m, x ∈ (vertChart T hlink v).source) ∨
    (∃ (u v : Fin m) (he : IsEdge T u v), x ∈ (edgeChart T hlink he).source) := by
  by_cases hbig : ∃ v : Fin m, 2 / 3 < x.1 v
  · obtain ⟨v, hv⟩ := hbig
    left
    refine ⟨v, by linarith, fun k => ?_⟩
    have hd0 : 0 < linkDeg T hlink v := by have := linkDeg_ge T hlink v; omega
    have hne1 : v ≠ linkCyc T hlink v k := (linkCyc_ne T hlink v k).symm
    have hne2 : v ≠ linkCyc T hlink v (cycNext hd0 k) := (linkCyc_ne T hlink v _).symm
    have hne3 : linkCyc T hlink v k ≠ linkCyc T hlink v (cycNext hd0 k) :=
      fun h => cycNext_ne_self (linkDeg_ge T hlink v) k (linkCyc_inj T hlink v h).symm
    have hsum_le : x.1 v + x.1 (linkCyc T hlink v k) + x.1 (linkCyc T hlink v (cycNext hd0 k)) ≤ 1 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (linkTri T hlink v k))
        (fun u _ _ => x.2.1 u)
      rw [linkTri, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
        Finset.sum_singleton, x.2.2.1] at hle
      linarith
    have ha := x.2.1 (linkCyc T hlink v k)
    have hb := x.2.1 (linkCyc T hlink v (cycNext hd0 k))
    have hab : x.1 (linkCyc T hlink v k) + x.1 (linkCyc T hlink v (cycNext hd0 k)) < 1 / 3 := by linarith
    nlinarith
  · push Not at hbig
    right
    obtain ⟨t, htT, hsupp⟩ := x.2.2.2
    -- At least two distinct vertices have x > 0 (since sum = 1 and every coord ≤ 2/3)
    have hex1 : ∃ u : Fin m, 0 < x.1 u := by
      by_contra h0; push Not at h0
      have hs0 : ∑ u : Fin m, x.1 u = 0 :=
        Finset.sum_eq_zero fun u _ => le_antisymm (h0 u) (x.2.1 u)
      linarith [x.2.2.1]
    obtain ⟨u, hu⟩ := hex1
    have hex2 : ∃ v : Fin m, v ≠ u ∧ 0 < x.1 v := by
      by_contra h0; push Not at h0
      have hs : ∑ w : Fin m, x.1 w = x.1 u := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hz : ∑ w ∈ Finset.univ.erase u, x.1 w = 0 :=
          Finset.sum_eq_zero fun w hw => le_antisymm (h0 w (Finset.ne_of_mem_erase hw)) (x.2.1 w)
        linarith
      linarith [x.2.2.1, hbig u]
    obtain ⟨v, hvu, hv⟩ := hex2
    have he : IsEdge T u v := ⟨hvu.symm, t, htT, hsupp u hu.ne', hsupp v hv.ne'⟩
    exact ⟨u, v, he, hu, hv⟩

noncomputable def cToE2 : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.equivRealProdCLM.trans
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm)

noncomputable def cAtlas : Set (OpenPartialHomeomorph (Surf T) ℂ) :=
  (Set.range (vertChart T hlink)) ∪
    { φ | ∃ (u v : Fin m) (he : IsEdge T u v), φ = edgeChart T hlink he }

lemma cAtlas_compatible :
    ∀ φ₁ ∈ cAtlas T hlink, ∀ φ₂ ∈ cAtlas T hlink,
      φ₁.symm.trans φ₂ ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) := by
  intro φ₁ h₁ φ₂ h₂
  rcases h₁ with ⟨v₁, rfl⟩ | ⟨u₁, v₁, he₁, rfl⟩ <;>
    rcases h₂ with ⟨v₂, rfl⟩ | ⟨u₂, v₂, he₂, rfl⟩
  · exact vert_vert_compatible T hlink v₁ v₂
  · have h := vert_edge_compatible T hlink v₁ he₂
    have hsym := StructureGroupoid.symm (contDiffGroupoid ∞ 𝓘(ℝ, ℂ)) h
    have heq : ((vertChart T hlink v₁).symm.trans (edgeChart T hlink he₂)).EqOnSource
        ((edgeChart T hlink he₂).symm.trans (vertChart T hlink v₁)).symm := by
      refine ⟨?_, fun _ _ => rfl⟩
      ext w
      simp
    exact StructureGroupoid.mem_of_eqOnSource (contDiffGroupoid ∞ 𝓘(ℝ, ℂ)) hsym heq
  · exact vert_edge_compatible T hlink v₂ he₁
  · exact edge_edge_compatible T hlink he₁ he₂

noncomputable abbrev buildSmoothCharts : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Surf T) where
  atlas := (fun φ : OpenPartialHomeomorph (Surf T) ℂ =>
    φ.trans (cToE2.toHomeomorph.toOpenPartialHomeomorph)) '' cAtlas T hlink
  chartAt x :=
    let φ : OpenPartialHomeomorph (Surf T) ℂ :=
      if hv : ∃ v : Fin m, x ∈ (vertChart T hlink v).source then
        vertChart T hlink hv.choose
      else
        let he_ex : ∃ (u v : Fin m) (he : IsEdge T u v), x ∈ (edgeChart T hlink he).source :=
          (surf_covered T hlink x).resolve_left hv
        edgeChart T hlink he_ex.choose_spec.choose_spec.choose
    φ.trans (cToE2.toHomeomorph.toOpenPartialHomeomorph)
  mem_chart_source x := by
    dsimp only
    split_ifs with hv
    · exact ⟨hv.choose_spec, trivial⟩
    · exact ⟨((surf_covered T hlink x).resolve_left hv).choose_spec.choose_spec.choose_spec, trivial⟩
  chart_mem_atlas x := by
    refine ⟨_, ?_, rfl⟩
    dsimp only
    split_ifs with hv
    · exact Or.inl ⟨hv.choose, rfl⟩
    · let he_ex := (surf_covered T hlink x).resolve_left hv
      exact Or.inr ⟨he_ex.choose, he_ex.choose_spec.choose,
        he_ex.choose_spec.choose_spec.choose, rfl⟩

lemma buildIsManifold :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Surf T) := buildSmoothCharts T hlink
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (Surf T) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Surf T) := buildSmoothCharts T hlink
  refine { compatible := ?_ }
  rintro _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
  have hcompat := cAtlas_compatible T hlink φ₁ hφ₁ φ₂ hφ₂
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hcompat ⊢
  have hc1 : ContDiffOn ℝ ∞ (φ₁.symm.trans φ₂) (φ₁.symm.trans φ₂).source := by
    simpa using hcompat.1
  have hc2 : ContDiffOn ℝ ∞ (φ₁.symm.trans φ₂).symm (φ₁.symm.trans φ₂).target := by
    simpa using hcompat.2
  have hfwd : ContDiffOn ℝ ∞
      ((φ₁.trans cToE2.toHomeomorph.toOpenPartialHomeomorph).symm.trans
        (φ₂.trans cToE2.toHomeomorph.toOpenPartialHomeomorph))
      ((φ₁.trans cToE2.toHomeomorph.toOpenPartialHomeomorph).symm.trans
        (φ₂.trans cToE2.toHomeomorph.toOpenPartialHomeomorph)).source := by
    have hsrc : ((φ₁.trans cToE2.toHomeomorph.toOpenPartialHomeomorph).symm.trans
        (φ₂.trans cToE2.toHomeomorph.toOpenPartialHomeomorph)).source =
        cToE2.symm ⁻¹' (φ₁.symm.trans φ₂).source := by
      ext y; simp
    rw [hsrc]
    have hcomp : ContDiffOn ℝ ∞ (fun y => cToE2 ((φ₁.symm.trans φ₂) (cToE2.symm y)))
        (cToE2.symm ⁻¹' (φ₁.symm.trans φ₂).source) :=
      cToE2.contDiff.comp_contDiffOn
        (hc1.comp cToE2.symm.contDiff.contDiffOn (Set.mapsTo_preimage _ _))
    exact hcomp.congr fun y _ => by simp
  have hbwd : ContDiffOn ℝ ∞
      ((φ₁.trans cToE2.toHomeomorph.toOpenPartialHomeomorph).symm.trans
        (φ₂.trans cToE2.toHomeomorph.toOpenPartialHomeomorph)).symm
      ((φ₁.trans cToE2.toHomeomorph.toOpenPartialHomeomorph).symm.trans
        (φ₂.trans cToE2.toHomeomorph.toOpenPartialHomeomorph)).target := by
    have htgt : ((φ₁.trans cToE2.toHomeomorph.toOpenPartialHomeomorph).symm.trans
        (φ₂.trans cToE2.toHomeomorph.toOpenPartialHomeomorph)).target =
        cToE2.symm ⁻¹' (φ₁.symm.trans φ₂).target := by
      ext y; simp
    rw [htgt]
    have hcomp : ContDiffOn ℝ ∞ (fun y => cToE2 ((φ₁.symm.trans φ₂).symm (cToE2.symm y)))
        (cToE2.symm ⁻¹' (φ₁.symm.trans φ₂).target) :=
      cToE2.contDiff.comp_contDiffOn
        (hc2.comp cToE2.symm.contDiff.contDiffOn (Set.mapsTo_preimage _ _))
    exact hcomp.congr fun y _ => by simp
  exact ⟨by simpa using hfwd, by simpa using hbwd⟩

end Surface

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1.H2 := by
  intro m T _ hlink
  exact ⟨OMA.P_mo_424953_R1_H3_R1_H2_R1_H2.buildSmoothCharts T hlink,
    OMA.P_mo_424953_R1_H3_R1_H2_R1_H2.buildIsManifold T hlink⟩
