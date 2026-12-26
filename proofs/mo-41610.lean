import OMAStatements.S_mo_41610

/-!
# A continuous transverse velocity for arbitrary surface monodromy
Source: https://mathoverflow.net/questions/41610/flows-inducing-merely-continuous-monodromy-on-a-fibration
Credit: @Cameron-Lyons

Topological reduction. In the smooth return coordinates use a strip
from the identity to f⁻¹ h. The given isotopy allows a locally finite
(in space) sequence of disk changes. Indeed, on a compact exhaustion,
use isotopy extension to copy the residual isotopy on a neighborhood
of the next compact set, retaining the already fixed smaller compact
set. Divide time into finitely many pieces and fragment this compactly
supported ambient isotopy into chart disks off that smaller set. After
factoring out the resulting path on the right, the new residual is
stationary on the next compact set. At time one these factorizations
concatenate in order. Both endpoints and inverses stabilize locally.
Here one uses Edwards–Kirby, Deformations of spaces of imbeddings,
the relative deformation theorem and isotopy extension.

For one compactly supported homeomorphism of a coordinate disk,
work in the plane with a margin around the support. Choose nested
compact disks exhausting a slightly larger disk. At stage j cover
the current compact disk by small grid disks of radius Rj whose
doubles lie inside the next one. A fixed number m of colors suffices
to make the doubles disjoint within each color. Use Rj ≤ 4^(-mj)
starting at j = 1. Local fragmentation of a sufficiently small
homeomorphism supported in the current disk gives m factors, one
in each color union. This follows by the relative Edwards–Kirby
deformation applied successively to compact cores of the color
unions covering a slightly enlarged support, preserving the cores
already treated and the exterior. The factors are taken compactly
supported in those unions. No uniform fragmentation threshold is
required.

Start with one smooth approximation on a larger chart disk. Choose
it so close that the residual is small enough for stage one. At
each stage approximate all the disk factors by smooth changes,
arbitrarily accurately, so the next residual has displacement < 2^(-j)
and satisfies the next fragmentation threshold. This is the usual
relative surface smoothing (use a sufficiently fine triangulation in
Hatcher's The Kirby Torus Trick for Surfaces, proof of Theorem B).
Smooth disk changes are smoothly isotopic to the identity with support
inside the disk by Smale's disk theorem. Reparametrize each isotopy
to run over [-1,1], stationary at both ends. The intermediate products
still converge, since each of the m layers moves points by at most
2 Rj. The single initial stage costs only one extra time interval.

On each disk take b radial with magnitude r for r ≤ Rj, 2 Rj - r
in the outer annulus, zero beyond. This is 1-Lipschitz, by the radial
and tangential slope bounds on segments. On each inner disk
b(x) = x - center. This gives
exactly layer, with no uniform control whatsoever on the speeds.
Half-disks can be treated by reflection of boundary-preserving
isotopies. The radial changes there preserve the boundary line.

Analytic construction below. Compress during each motion, using
a smooth pulse. The speed becomes bounded by a universal multiple
of the radius. The differentiated series then converges uniformly
even with dyadic time compression. Its time derivative, composed with
the inverse strip homeomorphism, gives the continuous velocity.
The field (1,V) agrees with the vertical direction at both seams.
Thus consecutive strips glue, and on a noncompact surface they
stabilize locally towards the last seam. The smooth identification
by f gives the required return h.
-/

noncomputable section

open OMA.S_mo_41610 Filter Function Set Metric
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Invertible compressions by the contraction principle -/

def mo_c (b : E → E) (u : ℝ) (x : E) := x - u • b x

lemma mo_cb [CompleteSpace E] {b : E → E} (hb : LipschitzWith 1 b)
    {u : ℝ} (hu : 0 ≤ u) (hus : u < 1) : Bijective (mo_c b u) := by
  have hc (y : E) : ContractingWith ⟨u,hu⟩ fun x => y + u • b x :=
    ⟨NNReal.coe_lt_one.mp hus, LipschitzWith.of_dist_le_mul fun x z => by
      simp only [dist_add_left, dist_smul₀, Real.norm_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left (by simpa using hb.dist_le_mul x z) hu⟩
  exact ⟨fun x z e => (hc (mo_c b u z)).fixedPoint_unique' (e ▸ sub_add_cancel x _)
    (sub_add_cancel z _), fun y => ⟨_, sub_eq_of_eq_add (hc y).fixedPoint_isFixedPt.symm⟩⟩

/-! ## One fixed smooth cutoff, and stationary motions -/

def mo_p : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩

lemma mo_pc : Continuous (deriv mo_p) := mo_p.contDiff.continuous_deriv le_rfl

lemma mo_st {A : ℝ → E} {v : E} {t : ℝ} (hd : HasDerivAt A v t)
    {D : Set ℝ} (hu : UniqueDiffWithinAt ℝ D t) (ht : t ∈ D)
    {x : E} (he : ∀ s ∈ D, A s = x) : v = 0 :=
  hu.eq_deriv D hd.hasDerivWithinAt
    ((hasDerivAt_const t x).hasDerivWithinAt.congr_of_mem he ht)

/-! ## A speed estimate independent of the original motion -/

lemma mo_sl [CompleteSpace E] {R K : ℝ} {p q : E ≃ₜ E} {U : Set E}
    (hr : 0 < R) (hk : ∀ t, ‖deriv mo_p t‖ ≤ K) (h : layer U R p q) :
    ∃ f v : ℝ × E → E, Continuous f ∧ Continuous v ∧ (∀ t, Bijective fun x => f (t,x)) ∧
      (∀ t x, HasDerivAt (fun s => f (s,x)) (v (t,x)) t) ∧
      (∀ t x, ‖f (t,x) - x‖ ≤ 2 * R) ∧ (∀ t x, ‖v (t,x)‖ ≤ (1+K)*R) ∧
      (∀ t ≤ -2, ∀ x, f (t,x) = x) ∧ (∀ t ≥ 2, ∀ x, f (t,p x) = q x) ∧
      ∀ x ∉ U, ∀ t, f (t,x) = x := by
  obtain ⟨b,f,v,M,hb,hR,away,hf,hv,hj,hd,hM,he,hx,hy⟩ := h
  obtain ⟨a,ha,hl,hs⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ (1-a)*M ≤ R := by
    have hm := (norm_nonneg _).trans (hM 0 0)
    have h : 0 < M+R := by linarith
    refine ⟨M/(M+R), div_nonneg hm h.le, (div_lt_iff₀ h).mpr (by linarith), ?_⟩
    field_simp
    nlinarith [sq_nonneg R]
  have hu (t) : 0 ≤ a * mo_p t ∧ a * mo_p t < 1 :=
    ⟨mul_nonneg ha mo_p.nonneg, (mul_le_of_le_one_right ha mo_p.le_one).trans_lt hl⟩
  have p0 {t : ℝ} (h : t ≤ -2 ∨ 2 ≤ t) : mo_p t = 0 :=
    mo_p.zero_of_le_dist (by rw [dist_zero_right]; exact le_abs'.2 h)
  have ca : Continuous fun z : ℝ × E => a * mo_p z.1 :=
    continuous_const.mul (mo_p.continuous.comp continuous_fst)
  have cb := hb.continuous.comp hf
  refine ⟨fun z => mo_c b (a * mo_p z.1) (f z),
    fun z => (1 - a * mo_p z.1) • v z - (a * deriv mo_p z.1) • b (f z),
    hf.sub (ca.smul cb), ((continuous_const.sub ca).smul hv).sub
      ((continuous_const.mul (mo_pc.comp continuous_fst)).smul cb),
    fun t => (mo_cb hb (hu t).1 (hu t).2).comp (hj t), fun t x => ?_, fun t x => ?_,
    fun t x => ?_, fun t ht x => ?_, fun t ht x => ?_, fun x hx t => ?_⟩
  · have db : HasDerivAt (fun s => b (f (s,x))) (v (t,x)) t := by
      simp only [he]
      exact ((hd t x).sub_const x).const_add (b x)
    have hz := (hd t x).sub
      (((mo_p.contDiff.differentiable one_ne_zero t).hasDerivAt.const_mul a).smul db)
    simp only [sub_smul, one_smul, sub_sub]
    exact hz
  · have hz : mo_c b (a * mo_p t) (f (t,x)) - x = (1 - a * mo_p t) • b (f (t,x)) - b x := by
      simp only [mo_c, sub_smul, one_smul, he]
      abel
    refine (congrArg norm hz).trans_le ((norm_sub_le _ _).trans ?_)
    rw [two_mul, norm_smul_of_nonneg (sub_nonneg.2 (hu t).2.le)]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hu t).1)).trans
      (hR _)) (hR x)
  · dsimp only
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg ha, add_mul, one_mul]
    refine add_le_add ?_ (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hl.le).trans (hk t))
      (hR _) (norm_nonneg _) ((norm_nonneg _).trans (hk t)))
    rcases le_total |t| 1 with h | h
    · rw [mo_p.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h), mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 hl.le)]
      exact (mul_le_mul_of_nonneg_left (hM t x) (sub_nonneg.2 hl.le)).trans hs
    rcases le_abs'.1 h with h | h
    · rw [mo_st (hd t x) (uniqueDiffWithinAt_Iic t) self_mem_Iic fun s m => hx s (le_trans m h) x]
      simp [hr.le]
    obtain ⟨y,rfl⟩ := p.surjective x
    rw [mo_st (hd t _) (uniqueDiffWithinAt_Ici t) self_mem_Ici fun s m => hy s (h.trans m) y]
    simp [hr.le]
  · simp [mo_c, p0 (.inl ht), hx t (by linarith)]
  · simp [mo_c, p0 (.inr ht), hy t (by linarith)]
  · simp [mo_c, (away x hx).2, (away x hx).1]

/-! ## Dyadic time intervals accumulating at one -/

def mo_tk (n : ℕ) : ℝ := 1 - ((2 : ℝ)^n)⁻¹

def mo_ck (n : ℕ) (t : ℝ) : ℝ := (8 * 2^n) * (t - mo_tk n) - 2

lemma mo_tm : Monotone mo_tk := fun _ _ h =>
  sub_le_sub_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)) 1

lemma mo_at {t : ℝ} (lo : 0 ≤ t) (hi : t < 1) : ∃ n, mo_tk n ≤ t ∧ t ≤ mo_tk (n+1) := by
  have h : 0 < 1 - t := by linarith
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near ((one_le_inv₀ h).2 (by linarith)) one_lt_two
  refine ⟨n, ?_, ?_⟩ <;> unfold mo_tk
  · linarith [(le_inv_comm₀ (by positivity) h).1 h1]
  · linarith [(inv_lt_comm₀ h (by positivity)).1 h2]

lemma mo_cd (n : ℕ) (t : ℝ) : HasDerivAt (mo_ck n) (8 * (2 : ℝ)^n) t := by
  simpa only [mul_one] using!
    ((((hasDerivAt_id' t).sub_const (mo_tk n)).const_mul (8*2^n)).sub_const 2)

lemma mo_ce {n : ℕ} {t : ℝ} (h : t ≤ mo_tk n) : mo_ck n t ≤ -2 := by
  unfold mo_ck
  have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 8*(2:ℝ)^n) (sub_nonpos.mpr h)
  linarith

lemma mo_cl {n : ℕ} {t : ℝ} (h : mo_tk (n+1) ≤ t) : 2 ≤ mo_ck n t := by
  have he : mo_ck n (mo_tk (n+1)) = 2 := by
    simp only [mo_ck,mo_tk,pow_succ]
    field_simp
    ring
  rw [← he]
  unfold mo_ck
  gcongr

/-! ## The series of successive displacements and velocities -/

variable (P : ℕ → E ≃ₜ E) (f v : ℕ → ℝ × E → E)

def mo_I (n : ℕ) (z : ℝ × E) := f n (mo_ck n z.1, P n z.2) - P n z.2

def mo_V (n : ℕ) (z : ℝ × E) := (8 * (2:ℝ)^n) • v n (mo_ck n z.1, P n z.2)

def mo_A (z : ℝ × E) := z.2 + ∑' n, mo_I P f n z

theorem OMA.solution : type_of% @OMA.S_mo_41610.main := by
  rintro E _ _ _ U h ⟨P,r,hr,hs,hi,ht,hc⟩
  obtain ⟨K,hk⟩ := mo_p.hasCompactSupport.deriv.exists_bound_of_continuous mo_pc
  choose f v cf cv hj hd hF hV hl hR hU using fun n => mo_sl (hr n) hk (hc n)
  have h1 : Summable fun n => 2 * r n := (hs.of_nonneg_of_le (fun n => (hr n).le)
    fun n => le_mul_of_one_le_left (hr n).le (one_le_pow₀ one_le_two)).mul_left 2
  have h2 := hs.mul_left (8*(1+K))
  have ci (n) : Continuous fun z : ℝ × E => (mo_ck n z.1, P n z.2) :=
    ((continuous_iff_continuousAt.2 fun t => (mo_cd n t).continuousAt).comp
      continuous_fst).prodMk ((P n).continuous.comp continuous_snd)
  have bV (n) (z : ℝ × E) : ‖mo_V P v n z‖ ≤ 8 * (1+K) * (2^n * r n) := by
    rw [mo_V, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hV n _ _) (by positivity)).trans (le_of_eq (by ring))
  have sI (z : ℝ × E) : Summable fun n => mo_I P f n z := h1.of_norm_bounded fun n => hF n _ _
  have dA (t x) : HasDerivAt (fun s => mo_A P f (s,x)) (∑' n, mo_V P v n (t,x)) t :=
    (hasDerivAt_tsum (g := fun n s => mo_I P f n (s,x)) (g' := fun n s => mo_V P v n (s,x))
      (y₀ := 0) h2 (fun n t => ((hd n _ (P n x)).scomp t (mo_cd n t)).sub_const (P n x))
      (fun n s => bV n (s,x)) (sI (0,x)) t).const_add x
  have dm (n) {t} (h : t ≤ mo_tk n) (x) : mo_I P f n (t,x) = 0 :=
    sub_eq_zero.2 (hl n _ (mo_ce h) _)
  have ps (n) {t} (h : mo_tk n ≤ t) (x) :
      ∑ i ∈ Finset.range n, mo_I P f i (t,x) = P n x - x := by
    have fi (i) (m : i ∈ Finset.range n) : mo_I P f i (t,x) = P (i+1) x - P i x :=
      congrArg (· - P i x) (hR i _ (mo_cl ((mo_tm (Finset.mem_range.1 m)).trans h)) x)
    rw [Finset.sum_congr rfl fi]
    simpa only [hi] using Finset.sum_range_sub (P · x) n
  have A0 (t) (h0 : t ≤ 0) (x) : mo_A P f (t,x) = x := by
    simp only [mo_A, fun n => dm n (h0.trans ((by simp [mo_tk] : mo_tk 0 = 0) ▸ mo_tm n.zero_le)) x,
      tsum_zero, add_zero]
  have A1 (t) (h0 : 1 ≤ t) (x) : mo_A P f (t,x) = h x := by
    have hh : Tendsto (fun n => ∑ i ∈ Finset.range n, mo_I P f i (t,x)) atTop (𝓝 (h x - x)) :=
      ((ht x).sub tendsto_const_nhds).congr' (Eventually.of_forall fun n =>
        (ps n ((sub_lt_self 1 (by positivity)).le.trans h0) x).symm)
    rw [mo_A, tendsto_nhds_unique (sI (t,x)).hasSum.tendsto_sum_nat hh]
    exact add_sub_cancel _ _
  have AU (x) (hx : x ∉ U) (t) : mo_A P f (t,x) = x := by
    have e (n) : P n x = x := by
      induction n with
      | zero => exact hi x
      | succ n ih => exact (hR n 2 le_rfl x).symm.trans (ih.symm ▸ hU n x hx 2)
    simp only [mo_A, mo_I, e, fun n => hU n x hx, sub_self, tsum_zero, add_zero]
  have Ab (t) : Bijective fun x => mo_A P f (t,x) := by
    rcases le_or_gt t 0 with t0 | t0
    · simp only [A0 t t0]
      exact bijective_id
    rcases le_or_gt 1 t with t1 | t1
    · simp only [A1 t t1]
      exact h.bijective
    obtain ⟨n,ha,hb⟩ := mo_at t0.le t1
    have : ∀ x, mo_A P f (t,x) = f n (mo_ck n t, P n x) := fun x => by
      rw [mo_A, tsum_eq_sum fun i m => dm i (hb.trans (mo_tm (not_lt.1 (mt Finset.mem_range.2 m)))) x,
        Finset.sum_range_succ, ps n ha]
      simp only [mo_I]
      abel
    simp only [this]
    exact (hj n _).comp (P n).bijective
  obtain ⟨C,bA⟩ : ∃ C, ∀ z : ℝ × E, ‖mo_A P f z - z.2‖ ≤ C :=
    ⟨_, fun z => (congrArg norm (add_sub_cancel_left _ _)).trans_le
      (tsum_of_norm_bounded h1.hasSum fun n => hF n _ _)⟩
  obtain ⟨R,he⟩ : ∃ R : (ℝ × E) ≃ₜ (ℝ × E), ∀ t x, R (t,x) = (t, mo_A P f (t,x)) := by
    let G : ℝ × E → ℝ × E := fun z => (z.1, mo_A P f z)
    have cg : Continuous G := continuous_fst.prodMk (continuous_snd.add (continuous_tsum
      (f := mo_I P f) (fun n => ((cf n).comp (ci n)).sub ((P n).continuous.comp continuous_snd))
      h1 fun n z => hF n _ _))
    have bg : Bijective G := by
      constructor
      · rintro ⟨t,x⟩ ⟨s,y⟩ e
        obtain rfl : t = s := congrArg Prod.fst e
        exact Prod.ext rfl ((Ab t).1 (congrArg Prod.snd e))
      · rintro ⟨t,x⟩
        obtain ⟨y,hy⟩ := (Ab t).2 x
        exact ⟨(t,y),Prod.ext rfl hy⟩
    have dd (z) : dist z (G z) ≤ C := by
      rw [dist_comm, Prod.dist_eq]
      change max (dist z.1 z.1) (dist (mo_A P f z) z.2) ≤ C
      rw [dist_self, dist_eq_norm]
      exact max_le ((norm_nonneg _).trans (bA z)) (bA z)
    exact ⟨(Equiv.ofBijective G bg).toHomeomorphOfContinuousClosed cg
      (isProperMap_iff_isCompact_preimage.2 ⟨cg, fun s hs => isCompact_of_isClosed_isBounded
        (hs.isClosed.preimage cg) (hs.isBounded.cthickening.subset fun z hz =>
          mem_cthickening_of_dist_le z _ C s hz (dd z))⟩).isClosedMap, fun _ _ => rfl⟩
  refine ⟨R, (fun z => ∑' n, mo_V P v n z) ∘ R.symm,
    (continuous_tsum (f := mo_V P v) (fun n => continuous_const.smul ((cv n).comp (ci n))) h2
      bV).comp R.symm.continuous, fun t x => by rw [he], fun t h0 x => ?_, fun t h0 x => ?_,
    fun x hx t => ?_, fun t x => ?_⟩
  · have e : R (t,x) = (t,x) := by rw [he, A0 t h0]
    refine ⟨e, ?_⟩
    rw [← e, comp_apply, R.symm_apply_apply]
    exact mo_st (dA t x) (uniqueDiffWithinAt_Iic t) self_mem_Iic fun s m => A0 s (le_trans m h0) x
  · refine ⟨by rw [he, A1 t h0], ?_⟩
    obtain ⟨y,rfl⟩ := h.surjective x
    rw [← show R (t,y) = (t, h y) by rw [he, A1 t h0], comp_apply, R.symm_apply_apply]
    exact mo_st (dA t y) (uniqueDiffWithinAt_Ici t) self_mem_Ici fun s m => A1 s (h0.trans m) y
  · have e : R (t,x) = (t,x) := by rw [he, AU x hx]
    refine ⟨e, ?_⟩
    rw [← e, comp_apply, R.symm_apply_apply]
    exact mo_st (dA t x) (uniqueDiffWithinAt_Ici t) self_mem_Ici fun s _ => AU x hx s
  · rw [comp_apply, R.symm_apply_apply]
    simp only [he]
    exact (hasDerivAt_id' t).prodMk (dA t x)

end
