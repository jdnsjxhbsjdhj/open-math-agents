import OMAStatements.S_mo_61795
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

-- Credit: @pankajarm

open OMA.S_mo_61795
open Polynomial Filter Set
open scoped Topology

namespace OMA.P_mo_61795

lemma root_degree {n : ℕ} (x : Fin n → ℝ) : (rootPoly x).natDegree = n := by
  simp [rootPoly]

lemma root_monic {n : ℕ} (x : Fin n → ℝ) : (rootPoly x).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)

lemma root_scale {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    rootPoly (t • x) = (rootPoly x).scaleRoots t := by
  unfold rootPoly
  change (∏ i ∈ Finset.univ, (X - C (t * x i))) = _
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_scaleRoots_of_noZeroDivisors, ih]
    simp [mul_comm]

lemma root_family {n : ℕ} (hn : 0 < n) :
    ∃ p : ℝ[X], ∃ q : ℝ → Fin n → ℝ,
      p.natDegree = n ∧ ContinuousAt q 0 ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), rootPoly (q u) = p + C (-u)) ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), u < 0 → ∀ i, q u i < 0) ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), 0 < u → ∃ i, 0 < q u i) := by
  classical
  let z : Fin n := ⟨0, hn⟩
  let b : Fin n → ℝ := fun i => -(i.val : ℝ)
  have hb : Function.Injective b := by
    intro i j h
    apply Fin.ext
    exact_mod_cast neg_injective h
  let p := rootPoly b
  have hp (i) : p.eval (b i) = 0 := by simp [p, rootPoly, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
  let d i := p.derivative.eval (b i)
  have hd (i) : d i = ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
    have hfac : p = (X - C (b i)) * ∏ j ∈ Finset.univ.erase i, (X - C (b j)) := by
      rw [mul_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      rfl
    unfold d
    rw [hfac, derivative_mul]
    simp [eval_prod]
  have hdne (i) : d i ≠ 0 := by
    rw [hd]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
      (fun h => (Finset.mem_erase.mp hj).1 (hb h).symm)
  have hdz : 0 < d z := by
    rw [hd]
    refine Finset.prod_pos fun j hj => sub_pos.mpr ?_
    have hjz := (Finset.mem_erase.mp hj).1
    have : 0 < j.val := Nat.pos_of_ne_zero fun h => hjz (Fin.ext h)
    simpa [b, z] using (show (0 : ℝ) < j.val by exact_mod_cast this)
  let q (u : ℝ) (i : Fin n) :=
    (p.hasStrictDerivAt (b i)).localInverse (fun x => p.eval x) (d i) (b i) (hdne i) u
  have hq0 (i) : q 0 i = b i := by
    simpa only [q, hp] using ((p.hasStrictDerivAt (b i)).eventually_left_inverse (hdne i)).self_of_nhds
  have hqd (i) : HasDerivAt (fun u => q u i) (d i)⁻¹ 0 := by
    simpa only [q, hp] using ((p.hasStrictDerivAt (b i)).to_localInverse (hdne i)).hasDerivAt
  have hqc : ContinuousAt q 0 := continuousAt_pi.mpr fun i => (hqd i).continuousAt
  have hqe : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i, p.eval (q u i) = u := eventually_all.mpr fun i => by
    simpa only [q, hp] using (p.hasStrictDerivAt (b i)).eventually_right_inverse (hdne i)
  have hqi : ∀ᶠ u in 𝓝 (0 : ℝ), Function.Injective (q u) := by
    suffices h : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i j, q u i = q u j → i = j by
      exact h.mono fun _ hu i j => hu i j
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hc := (hqd i).continuousAt.sub (hqd j).continuousAt
      have hne : q 0 i - q 0 j ≠ 0 := by simpa [hq0] using sub_ne_zero.mpr (hb.ne hij)
      filter_upwards [hc.eventually (isOpen_ne.mem_nhds hne)] with u hu he
      exact False.elim (hu (sub_eq_zero.mpr he))
  have hpd : p.natDegree = n := root_degree b
  have hroot : ∀ᶠ u in 𝓝 (0 : ℝ), rootPoly (q u) = p + C (-u) := by
    filter_upwards [hqe, hqi] with u hu hi
    have hdeg : (C (-u) : ℝ[X]).natDegree < p.natDegree := by simpa [hpd] using hn
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (root_monic (q u))
      ((root_monic b).add_of_left (degree_lt_degree hdeg))
    · exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi)
        fun i => dvd_iff_isRoot.mpr (by
          change (p + C (-u)).eval (q u i) = 0
          rw [eval_add, eval_C, hu i, add_neg_cancel])
    · rw [root_degree, natDegree_add_eq_left_of_natDegree_lt hdeg, hpd]
  have hsgn : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < dslope (fun v => q v z) 0 u := by
    apply (continuousAt_dslope_same.mpr (hqd z).differentiableAt).eventually
    exact Ioi_mem_nhds (by simpa [(hqd z).deriv] using inv_pos.mpr hdz)
  have hother : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i ≠ z, q u i < 0 :=
    eventually_all.mpr fun i => by
      by_cases hi : i = z
      · exact Eventually.of_forall fun _ h => (h hi).elim
      · have : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
        have hneg : q 0 i < 0 := by
          rw [hq0]
          exact neg_lt_zero.mpr (by exact_mod_cast this)
        exact ((hqd i).continuousAt.eventually (Iio_mem_nhds hneg)).mono fun _ hu _ => hu
  have hz (u : ℝ) : u * dslope (fun v => q v z) 0 u = q u z := by
    simpa [hq0, b, z, smul_eq_mul] using sub_smul_dslope (fun v => q v z) 0 u
  refine ⟨p, q, hpd, hqc, hroot, ?_, ?_⟩
  · filter_upwards [hsgn, hother] with u hu ho hlu i
    by_cases hi : i = z
    · rw [hi, ← hz]
      exact mul_neg_of_neg_of_pos hlu hu
    · exact ho i hi
  · filter_upwards [hsgn] with u hu hlu
    exact ⟨z, hz u ▸ mul_pos hlu hu⟩

lemma line_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {b e : E} {c u : ℝ} {s : ℕ}
    (hf : ContDiffAt ℝ s F (b + (c * u) • e)) :
    iteratedDeriv s (fun v => F (b + (c * v) • e)) u =
      c ^ s * iteratedFDeriv ℝ s F (b + (c * u) • e) (fun _ => e) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (c • e)
  let G : E → ℝ := fun y => F (b + y)
  have he (v : ℝ) : L v = (c * v) • e := by simp [L, smul_smul, mul_comm]
  have hG : ContDiffAt ℝ s G (L u) := by
    rw [he]
    exact hf.comp _ (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U, hUg, hUo, hU⟩ := mem_nhds_iff.mp (hG.eventually (by simp))
  have hGU : ContDiffOn ℝ s G U := fun y hy => (show ContDiffAt ℝ s G y from hUg hy).contDiffWithinAt
  have hV := hUo.preimage L.continuous
  have hh := L.iteratedFDerivWithin_comp_right hGU hUo.uniqueDiffOn hV.uniqueDiffOn hU (i := s) le_rfl
  rw [iteratedFDerivWithin_of_isOpen s hV hU, iteratedFDerivWithin_of_isOpen s hUo hU] at hh
  have hcomp : (fun v => F (b + (c * v) • e)) = G ∘ L := by
    funext v
    simp [G, Function.comp_def, he]
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv, hh,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [show (fun _ : Fin s => L 1) = fun _ => c • e by funext i; simp [he]]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [iteratedFDeriv_comp_add_left, G, he, smul_eq_mul]

lemma zero_of_flat {H : ℝ → ℝ} {s : ℕ} {δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hH : ∀ u ∈ Ioo (-δ) δ, ContDiffAt ℝ s H u)
    (hd : ∀ u ∈ Ioo (-δ) δ, iteratedDeriv s H u = 0)
    (hz : ∀ u ∈ Ioo (-δ) 0, H u = 0) : H (δ / 2) = 0 := by
  let a : ℝ := -δ / 2
  let b : ℝ := δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hi : Icc a b ⊆ Ioo (-δ) δ := fun x hx => by
    obtain ⟨hl, hr⟩ := hx
    dsimp [a, b] at hl hr
    exact ⟨by linarith, by linarith⟩
  have hcont : ContDiffOn ℝ s H (Icc a b) := fun x hx => (hH x (hi hx)).contDiffWithinAt
  have hloc : H =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds (show -δ < a by dsimp [a]; linarith)
      (show a < 0 by dsimp [a]; linarith)] with x hx
    exact hz x hx
  have hda (k : ℕ) (hk : k ≤ s) : iteratedDerivWithin k H (Icc a b) a = 0 := by
    have ha := left_mem_Icc.mpr hab.le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) ((hH a (hi ha)).of_le (by exact_mod_cast hk)) ha,
      hloc.iteratedDeriv_eq]
    simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hTaylor : taylorWithinEval H k (Icc a b) a b = 0 := by
    rw [taylor_within_apply]
    exact Finset.sum_eq_zero fun j hj => by rw [hda j (Finset.mem_range.mp hj).le, smul_zero]
  have h := taylor_mean_remainder_bound (C := 0) hab.le hcont (right_mem_Icc.mpr hab.le)
    (fun x hx => by rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hH x (hi hx)) hx, hd x (hi hx), norm_zero])
  simpa [hTaylor] using h

end OMA.P_mo_61795

open OMA.P_mo_61795

theorem OMA.solution : type_of% @OMA.S_mo_61795.main := by
  classical
  intro n r s hn hrs
  have hn' : 0 < n := by omega
  have hs : 0 < s := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hrs
  let a : ℝ := (r : ℝ) + 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hag : 0 < (↑(n * s) : ℝ) - a := by
    have hh : (↑(r + 1) : ℝ) ≤ ↑(n * s) := by exact_mod_cast hrs
    rw [Nat.cast_add, Nat.cast_one] at hh
    dsimp [a]
    linarith
  let f (x : Fin n → ℝ) := ∑ i, x i ^ a
  have hcos : Real.cos (a * Real.pi) = 0 := by
    rw [show a * Real.pi = ↑r * Real.pi + Real.pi / 2 by dsimp [a]; ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]
    ring
  have hneg (x : ℝ) (hx : x < 0) : x ^ a = 0 := by rw [Real.rpow_def_of_neg hx, hcos, mul_zero]
  have hfscale (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) : f (t • x) = t ^ a * f x := by
    unfold f
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (t * x i) ^ a = _
    by_cases hx : 0 ≤ x i
    · exact Real.mul_rpow ht.le hx
    · rw [hneg _ (mul_neg_of_pos_of_neg ht (lt_of_not_ge hx)), hneg _ (lt_of_not_ge hx), mul_zero]
  refine ⟨f, ?_, ?_, ?_⟩
  · apply ContDiff.sum
    intro i _
    exact (contDiff_apply ℝ ℝ i).rpow_const_of_le (by dsimp [a]; linarith)
  · intro σ x
    exact Equiv.sum_comp σ (fun i => x i ^ a)
  rintro ⟨F, hF, hEq⟩
  obtain ⟨p, q, hp, hq, hroot, hqn, hqp⟩ := root_family hn'
  let H (u : ℝ) := f (q u)
  let b (t : ℝ) (i : Fin n) := (-1 : ℝ) ^ (n - i.val) * p.coeff i.val * t ^ (n - i.val)
  let e (i : Fin n) : ℝ := if i.val = 0 then -((-1 : ℝ) ^ n) else 0
  let B (t u : ℝ) := b t + (t ^ n * u) • e
  have hb : Continuous b := continuous_pi fun i => continuous_const.mul (continuous_id.pow _)
  have hb0 : b 0 = 0 := by
    ext i
    simp [b, zero_pow (Nat.sub_ne_zero_of_lt i.isLt)]
  have hB : Continuous (fun v : ℝ × ℝ => B v.1 v.2) :=
    (hb.comp continuous_fst).add (((continuous_fst.pow n).mul continuous_snd).smul continuous_const)
  have hB0 (u : ℝ) : B 0 u = 0 := by simp [B, hb0, zero_pow hn'.ne']
  have hEl (t u : ℝ) (hu : rootPoly (q u) = p + C (-u)) :
      elementary (t • q u) = B t u := by
    ext i
    rw [elementary, root_scale, hu, coeff_scaleRoots, natDegree_add_eq_left_of_natDegree_lt
      (by simpa [hp] using hn'), hp, coeff_add, coeff_C]
    by_cases h : i.val = 0 <;> simp [B, b, e, h] <;> ring
  have htq : ContinuousAt (fun v : ℝ × ℝ => v.1 • q v.2) (0, 0) :=
    continuous_fst.continuousAt.smul
      (show ContinuousAt (fun v : ℝ × ℝ => q v.2) (0, 0) from
        hq.comp (f := Prod.snd) continuous_snd.continuousAt)
  have hpair : ∀ᶠ v : ℝ × ℝ in 𝓝 (0, 0),
      (∀ ht : 0 < v.1, F (B v.1 v.2) = v.1 ^ a * H v.2) ∧
      ContDiffAt ℝ s F (B v.1 v.2) ∧
      (v.2 < 0 → ∀ i, q v.2 i < 0) ∧ (0 < v.2 → ∃ i, 0 < q v.2 i) := by
    filter_upwards [htq.eventually (by simpa using hEq),
      continuous_snd.continuousAt.eventually hroot,
      hB.continuousAt.eventually (by simpa [hB0] using hF.eventually (by simp)),
      continuous_snd.continuousAt.eventually hqn, continuous_snd.continuousAt.eventually hqp]
      with v he hr hc hneg hpos
    exact ⟨fun ht => (hEl _ _ hr ▸ he.symm).trans (hfscale _ ht _), hc, hneg, hpos⟩
  obtain ⟨T, hT, U, hU, hTU⟩ := mem_nhds_prod_iff.mp hpair
  have hbox (t u : ℝ) (ht : t ∈ T) (hu : u ∈ U) :
      (0 < t → F (B t u) = t ^ a * H u) ∧ ContDiffAt ℝ s F (B t u) ∧
        (u < 0 → ∀ i, q u i < 0) ∧ (0 < u → ∃ i, 0 < q u i) :=
    @hTU (t, u) ⟨ht, hu⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  have hδI : Ioo (-δ) δ ⊆ U := by
    intro u hu
    apply hδU
    simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hu
  let D := iteratedFDeriv ℝ s F
  have hDc : ContinuousAt D 0 := hF.continuousAt_iteratedFDeriv le_rfl
  have hlocal (t u : ℝ) (ht : t ∈ T) (htp : 0 < t) (hu : u ∈ Ioo (-δ) δ) :
      (fun v => F (B t v)) =ᶠ[𝓝 u] fun v => t ^ a * H v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (hbox t v ht (hδI hv)).1 htp
  have hHd (u : ℝ) (hu : u ∈ Ioo (-δ) δ) : iteratedDeriv s H u = 0 := by
    have hlim : Tendsto (fun t : ℝ => t ^ (↑(n * s) - a) *
          D (B t u) (fun _ => e)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      have hBu : ContinuousAt (fun t : ℝ => B t u) 0 :=
        (hB.comp (continuous_id.prodMk continuous_const)).continuousAt
      have hD' : ContinuousAt (fun t : ℝ => D (B t u)) 0 :=
        (show ContinuousAt D (B 0 u) by rwa [hB0]).comp (f := fun t : ℝ => B t u) hBu
      have hDe : ContinuousAt (fun t : ℝ => D (B t u) (fun _ => e)) 0 :=
        (ContinuousMultilinearMap.apply ℝ _ ℝ (fun _ : Fin s => e)).continuous.continuousAt.comp hD'
      have hc := (Real.continuousAt_rpow_const 0 _ (Or.inr hag.le)).mul hDe
      have h := hc.continuousWithinAt (s := Ioi 0)
      change Tendsto (fun t : ℝ => t ^ (↑(n * s) - a) * D (B t u) (fun _ => e))
        (𝓝[>] 0) (𝓝 (0 ^ (↑(n * s) - a) * D (B 0 u) (fun _ => e))) at h
      simpa only [Real.zero_rpow hag.ne', zero_mul] using h
    apply tendsto_nhds_unique ?_ hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds hT, self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
      with t ht htp
    change 0 < t at htp
    have hd := (hlocal t u ht htp hu).iteratedDeriv_eq s
    have hline := line_derivative (b := b t) (e := e) (c := t ^ n) (u := u)
      (hbox t u ht (hδI hu)).2.1
    change iteratedDeriv s (fun v => F (B t v)) u =
      (t ^ n) ^ s * D (B t u) (fun _ => e) at hline
    rw [iteratedDeriv_const_mul_field, hline] at hd
    rw [Real.rpow_sub htp, Real.rpow_natCast, pow_mul, div_mul_eq_mul_div]
    apply (eq_div_iff (Real.rpow_pos_of_pos htp a).ne').2
    simpa [mul_comm] using hd.symm
  have hHc (u : ℝ) (hu : u ∈ Ioo (-δ) δ) : ContDiffAt ℝ s H u := by
    obtain ⟨t, ht, htp⟩ : ∃ t ∈ T, 0 < t := by
      have hT' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ T := mem_nhdsWithin_of_mem_nhds hT
      have hP : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
      obtain ⟨t, ht⟩ := (hT'.and hP).exists
      exact ⟨t, ht.1, ht.2⟩
    have hc : ContDiffAt ℝ s (fun v => F (B t v)) u :=
      ((hbox t u ht (hδI hu)).2.1).comp u
        (contDiffAt_const.add ((contDiffAt_const.mul contDiffAt_id).smul contDiffAt_const))
    have hh := (contDiffAt_const (c := (t ^ a)⁻¹)).mul (hc.congr_of_eventuallyEq (hlocal t u ht htp hu).symm)
    simpa [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos htp a).ne'] using hh
  have hHz (u : ℝ) (hu : u ∈ Ioo (-δ) 0) : H u = 0 := by
    have h := (hbox 0 u (mem_of_mem_nhds hT) (hδI ⟨hu.1, hu.2.trans hδ⟩)).2.2.1 hu.2
    exact Finset.sum_eq_zero fun i _ => hneg _ (h i)
  have huu : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  obtain ⟨i, hi⟩ := (hbox 0 (δ / 2) (mem_of_mem_nhds hT) (hδI huu)).2.2.2 (by positivity)
  have hpos : 0 < H (δ / 2) := by
    apply Finset.sum_pos'
    · intro j _
      by_cases hj : q (δ / 2) j < 0
      · rw [hneg _ hj]
      · exact Real.rpow_nonneg (le_of_not_gt hj) _
    · exact ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos hi _⟩
  exact hpos.ne' (zero_of_flat hs hδ hHc hHd hHz)
