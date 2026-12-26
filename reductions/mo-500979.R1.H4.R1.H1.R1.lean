import OMAReductions.R_mo_500979_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

namespace OMA.R_mo_500979_R1_H4_R1_H1_R1

noncomputable section

private abbrev Paths := Fin 3 → NNReal → ℝ
private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Ambient := Space × ℝ
private abbrev Candidate := C(Ambient, Ambient) × C(Ambient, Ambient)

private def sample (f : Paths) (q : ℚ) : Space :=
  WithLp.toLp 2 (fun i ↦ f i (Real.toNNReal (q : ℝ)))

private def trace (f : Paths) : Set Space := closure (range (sample f))

private def domain (f : Paths) : Set Space := (trace f)ᶜ

private def gap (f : Paths) (x : Space) : ℝ := Metric.infDist x (trace f)

private def liftPoint (f : Paths) (x : Space) : Ambient := (x, (gap f x)⁻¹)

private def lifted (f : Paths) : Set Ambient := {z | gap f z.1 * z.2 = 1}

private def loss (f g : Paths) (u v : C(Ambient, Ambient)) (x : Space) : ℝ :=
  if 0 < gap f x then
    let y := u (liftPoint f x)
    |gap g y.1 * y.2 - 1| + dist (v y) (liftPoint f x)
  else 0

private def error (p : Paths × Paths) (w : Candidate) (i : ℕ) : ℝ :=
  loss p.1 p.2 w.1 w.2 (denseSeq Space i) +
    loss p.2 p.1 w.2 w.1 (denseSeq Space i)

private def trials (a : ℕ → Candidate) (n : ℕ) : Set (Paths × Paths) :=
  {p | ∃ k : ℕ, ∀ i ≤ n, error p (a k) i ≤ 1 / ((n : ℝ) + 1)}

-- A common compact family must pass every finite test with a uniform positive mass.
def H1 : Prop :=
  ∀ ν : Measure (NNReal → ℝ), IsProjectiveLimit ν BrownianReal.projectiveFamily →
    let μ := Measure.pi (fun _ : Fin 3 ↦ ν)
    ∃ (a : ℕ → Candidate) (δ : ℝ≥0∞),
      IsCompact (closure (range a)) ∧ δ ≠ 0 ∧ ∀ n, δ ≤ (μ.prod μ) (trials a n)

-- The finite tests define measurable events in the two path coordinates.
def H2 : Prop :=
  ∀ (a : ℕ → Candidate) (n : ℕ), MeasurableSet (trials a n)

section


private theorem gapPos (f : Paths) (x : Space) : x ∈ domain f ↔ 0 < gap f x :=
  isClosed_closure.notMem_iff_infDist_pos (range_nonempty (sample f)).closure

private theorem continuousGap (f : Paths) : Continuous (gap f) :=
  Metric.continuous_infDist_pt _

private theorem liftMaps (f : Paths) : MapsTo (liftPoint f) (domain f) (lifted f) := by
  intro x hx
  exact mul_inv_cancel₀ ((gapPos f x).mp hx).ne'

private theorem projMaps (f : Paths) : MapsTo Prod.fst (lifted f) (domain f) := by
  intro z hz
  apply (gapPos f z.1).mpr
  have h : gap f z.1 * z.2 = 1 := hz
  have hn : gap f z.1 ≠ 0 := by
    intro he
    simp [he] at h
  exact lt_of_le_of_ne Metric.infDist_nonneg hn.symm

private theorem continuousLift (f : Paths) : ContinuousOn (liftPoint f) (domain f) :=
  continuous_id.continuousOn.prodMk
    ((continuousGap f).continuousOn.inv₀ fun x hx ↦ ((gapPos f x).mp hx).ne')

private def liftedHomeo (f : Paths) : domain f ≃ₜ lifted f where
  toFun := (liftMaps f).restrict _ _ _
  invFun := (projMaps f).restrict _ _ _
  left_inv := fun x ↦ Subtype.ext rfl
  right_inv := by
    intro ⟨z, hz⟩
    apply Subtype.ext
    change (z.1, (gap f z.1)⁻¹) = z
    refine Prod.ext rfl ?_
    have he : gap f z.1 * z.2 = 1 := hz
    exact inv_eq_of_mul_eq_one_right he
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp (continuousLift f)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

private theorem lossNonneg (f g : Paths) (u v : C(Ambient, Ambient)) (x : Space) :
    0 ≤ loss f g u v x := by
  unfold loss
  split
  · exact add_nonneg (abs_nonneg _) dist_nonneg
  · exact le_rfl

private theorem mapsAndInverse {f g : Paths} {u v : C(Ambient, Ambient)}
    (h : ∀ i, loss f g u v (denseSeq Space i) = 0) :
    MapsTo u (lifted f) (lifted g) ∧ LeftInvOn v u (lifted f) := by
  let residual (x : Space) : ℝ :=
    |gap g (u (liftPoint f x)).1 * (u (liftPoint f x)).2 - 1| +
      dist (v (u (liftPoint f x))) (liftPoint f x)
  have hu : ContinuousOn (fun x ↦ u (liftPoint f x)) (domain f) :=
    u.continuous.comp_continuousOn (continuousLift f)
  have hdist : ContinuousOn (fun x ↦ dist (v (u (liftPoint f x))) (liftPoint f x)) (domain f) :=
    continuous_dist.comp_continuousOn
      ((v.continuous.comp_continuousOn hu).prodMk (continuousLift f))
  have hc : ContinuousOn residual (domain f) :=
    ((((continuousGap g).comp_continuousOn hu.fst).mul hu.snd).sub
      continuousOn_const).abs.add hdist
  have hz (x : Space) (hx : x ∈ domain f) : residual x = 0 := by
    let D := domain f ∩ range (denseSeq Space)
    have hD : x ∈ closure D :=
      isClosed_closure.isOpen_compl.inter_closure ⟨hx, denseRange_denseSeq Space x⟩
    obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp hD
    have ht' : Tendsto s atTop (𝓝[domain f] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n ↦ (hs n).1⟩
    have hlim : Tendsto (fun n ↦ residual (s n)) atTop (𝓝 (residual x)) :=
      (hc x hx).tendsto.comp ht'
    have hzero : (fun n ↦ residual (s n)) = fun _ ↦ 0 := by
      funext n
      obtain ⟨i, hi⟩ := (hs n).2
      rw [← hi]
      have hp : 0 < gap f (denseSeq Space i) := by
        rw [hi]
        exact (gapPos f (s n)).mp (hs n).1
      simpa [loss, hp, residual] using h i
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hpoint (z : Ambient) (hz' : z ∈ lifted f) :
      u z ∈ lifted g ∧ v (u z) = z := by
    have he : liftPoint f z.1 = z :=
      congrArg Subtype.val ((liftedHomeo f).apply_symm_apply ⟨z, hz'⟩)
    have hh := hz z.1 (projMaps f hz')
    dsimp [residual] at hh
    rw [he] at hh
    have ha := abs_nonneg (gap g (u z).1 * (u z).2 - 1)
    have hd : 0 ≤ dist (v (u z)) z := dist_nonneg
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (by linarith)),
      dist_eq_zero.mp (by linarith)⟩
  exact ⟨fun _ hz' ↦ (hpoint _ hz').1, fun _ hz' ↦ (hpoint _ hz').2⟩

private theorem homeomorphic {p : Paths × Paths} {w : Candidate}
    (h : ∀ i, error p w i = 0) : Nonempty (domain p.1 ≃ₜ domain p.2) := by
  have hf i := lossNonneg p.1 p.2 w.1 w.2 (denseSeq Space i)
  have hg i := lossNonneg p.2 p.1 w.2 w.1 (denseSeq Space i)
  have hsum i := h i
  simp only [error] at hsum
  obtain ⟨hU, hVU⟩ := mapsAndInverse (f := p.1) (g := p.2) (u := w.1) (v := w.2)
    (fun i ↦ by linarith [hf i, hg i, hsum i])
  obtain ⟨hV, hUV⟩ := mapsAndInverse (f := p.2) (g := p.1) (u := w.2) (v := w.1)
    (fun i ↦ by linarith [hf i, hg i, hsum i])
  let e : lifted p.1 ≃ₜ lifted p.2 :=
    { toFun := hU.restrict _ _ _
      invFun := hV.restrict _ _ _
      left_inv := fun z ↦ Subtype.ext (hVU z.2)
      right_inv := fun z ↦ Subtype.ext (hUV z.2)
      continuous_toFun := (w.1.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (w.2.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨(liftedHomeo p.1).trans (e.trans (liftedHomeo p.2).symm)⟩

private theorem continuousLoss {W : Type*} [TopologicalSpace W] (f g : Paths) (x : Space)
    {u v : W → C(Ambient, Ambient)} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun w ↦ loss f g (u w) (v w) x) := by
  by_cases hx : 0 < gap f x
  · let y (w : W) := u w (liftPoint f x)
    have hy : Continuous y := (continuous_eval_const _).comp hu
    have hval : Continuous (fun w ↦ v w (y w)) := hv.eval hy
    simp only [loss, if_pos hx]
    change Continuous (fun w ↦ |gap g (y w).1 * (y w).2 - 1| +
      dist (v w (y w)) (liftPoint f x))
    have hb : Continuous (fun w ↦ gap g (y w).1) := (continuousGap g).comp hy.fst
    exact ((hb.fun_mul hy.snd).fun_sub continuous_const).abs.fun_add
      (hval.dist continuous_const)
  · simp only [loss, if_neg hx]
    exact continuous_const

private theorem continuousError (p : Paths × Paths) (i : ℕ) :
    Continuous (fun w : Candidate ↦ error p w i) := by
  unfold error
  exact (continuousLoss p.1 p.2 _ continuous_fst continuous_snd).fun_add
    (continuousLoss p.2 p.1 _ continuous_snd continuous_fst)

private theorem toleranceAnti : Antitone (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
  intro n m hnm
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)

private theorem hasLimitCandidate {a : ℕ → Candidate} (ha : IsCompact (closure (range a)))
    {p : Paths × Paths} (hp : ∀ n, p ∈ trials a n) :
    ∃ w : Candidate, ∀ i, error p w i = 0 := by
  let T (n : ℕ) : Set Candidate :=
    closure (range a) ∩ ⋂ i : Fin (n + 1), {w | error p w i ≤ 1 / ((n : ℝ) + 1)}
  have hT n : IsClosed (T n) :=
    isClosed_closure.inter (isClosed_iInter fun i ↦
      isClosed_le (continuousError p i) continuous_const)
  have hn n : (T n).Nonempty := by
    obtain ⟨k, hk⟩ := hp n
    exact ⟨a k, subset_closure (mem_range_self k), mem_iInter.mpr fun i ↦
      hk i (Nat.le_of_lt_succ i.isLt)⟩
  have hAnti : Antitone T := by
    intro n m hnm w hw
    refine ⟨hw.1, mem_iInter.mpr fun i ↦ ?_⟩
    let j : Fin (m + 1) := ⟨i, i.isLt.trans_le (Nat.succ_le_succ hnm)⟩
    exact (mem_iInter.mp hw.2 j).trans (toleranceAnti hnm)
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n ↦ hAnti (Nat.le_succ n)) hn (ha.of_isClosed_subset (hT 0) inter_subset_left) hT
  refine ⟨w, fun i ↦ le_antisymm ?_ (add_nonneg (lossNonneg ..) (lossNonneg ..))⟩
  apply ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop i] with n hn'
  exact mem_iInter.mp (mem_iInter.mp hw n).2 ⟨i, Nat.lt_succ_of_le hn'⟩

theorem main : H1 → H2 → OMA.R_mo_500979_R1_H4_R1.H1 := by
  intro h₁ h₂ ν hν
  let μ := Measure.pi (fun _ : Fin 3 ↦ ν)
  let : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  obtain ⟨a, δ, ha, hδ, hm⟩ := h₁ ν hν
  unfold H2 at h₂
  have hAnti : Antitone (trials a) := by
    intro n m hnm p hp
    obtain ⟨k, hk⟩ := hp
    exact ⟨k, fun i hi ↦ (hk i (hi.trans hnm)).trans (toleranceAnti hnm)⟩
  refine ⟨⋂ n, trials a n, MeasurableSet.iInter (h₂ a), ?_, ?_⟩
  · change (μ.prod μ) (⋂ n, trials a n) ≠ 0
    rw [hAnti.measure_iInter (fun n ↦ (h₂ a n).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hδ) (le_iInf hm))
  · intro p hp
    obtain ⟨w, hw⟩ := hasLimitCandidate ha (mem_iInter.mp hp)
    exact homeomorphic hw

end

end

end OMA.R_mo_500979_R1_H4_R1_H1_R1
