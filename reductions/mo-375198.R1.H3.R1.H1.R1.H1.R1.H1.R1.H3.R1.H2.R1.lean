import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A vertex cycle lists the polygon corners above a quotient vertex. The cycle
gives a local planar chart there. Between vertices, the two paired sides give
a local chart. The last step straightens the whole embedded arc in one chart.
A change of coordinates then enlarges the chart target around the fixed segment.
-/

open Set Topology

namespace OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

noncomputable section

private abbrev Disk := Metric.closedBall (0 : ℂ) 1

private def point (t : ℝ) : Disk := ⟨t.fourierChar, t.fourierChar.2.le⟩

private def PairRel {n : ℕ} (p : Fin n → Fin n) (u v : Disk) : Prop :=
  ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
    u = point ((i.val + t.val) / n) ∧
    v = point (((p i).val + 1 - t.val) / n)

private abbrev Polygon {n : ℕ} (p : Fin n → Fin n) := Quot (PairRel p)

private def next {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

private def vertex {n : ℕ} (p : Fin n → Fin n) (i : Fin n) : Polygon p :=
  Quot.mk _ (point ((i.val : ℝ) / n))

private def edge {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (t : Icc (0 : ℝ) 1) :
    Polygon p :=
  Quot.mk _ (point ((i.val + t.val) / n))

private def HasPlanarNeighborhood {X : Type} [TopologicalSpace X] (x : X) : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧
    ∃ f : U → X, IsOpenEmbedding f ∧ x ∈ range f

private def VertexCycle {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n) (i : Fin n)
    {k : ℕ} (hk : 0 < k) (v : Fin k → Fin n) : Prop :=
  Function.Injective v ∧
    (∀ j, v (next hk j) = next hn (p (v j))) ∧
    (∀ j, vertex p j = vertex p i ↔ j ∈ range v)

private def core : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ ({0} : Set ℝ)

private def rectangle : Set (ℝ × ℝ) := Icc (-2) 2 ×ˢ Icc (-1) 1

private def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

private theorem clip_mono : Monotone clip :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

private theorem clip_mem (x : ℝ) : clip x ∈ Icc (-1) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clip_eq (x : ℝ) (hx : x ∈ Icc (-1) 1) : clip x = x := by
  unfold clip
  rw [min_eq_right hx.2, max_eq_right hx.1]

private theorem clip_left {x : ℝ} (hx : x ≤ -1) : clip x = -1 := by
  unfold clip
  rw [min_eq_right (hx.trans (by norm_num)), max_eq_left hx]

private theorem clip_right {x : ℝ} (hx : 1 ≤ x) : clip x = 1 := by
  unfold clip
  rw [min_eq_left hx, max_eq_right (by norm_num)]

private def shrink (d x : ℝ) : ℝ := d * x + (1 - d) * clip x

private theorem shrink_strictMono {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    StrictMono (shrink d) := by
  intro x y h
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hd)
    (mul_le_mul_of_nonneg_left (clip_mono h.le) (sub_nonneg.mpr hd'))

private theorem shrink_surjective {d : ℝ} (hd : 0 < d) : Function.Surjective (shrink d) := by
  intro y
  rcases lt_or_ge y (-1) with h | h
  · let x := (y + 1) / d - 1
    have hx : x ≤ -1 := by
      have hq : (y + 1) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
      dsimp [x]
      linarith
    refine ⟨x, ?_⟩
    rw [shrink, clip_left hx]
    dsimp [x]
    rw [mul_sub, mul_div_cancel₀ _ hd.ne']
    ring
  · rcases le_or_gt y 1 with hy | hy
    · refine ⟨y, ?_⟩
      rw [shrink, clip_eq _ ⟨h, hy⟩]
      ring
    · let x := (y - 1) / d + 1
      have hx : 1 ≤ x := by
        have hq : 0 ≤ (y - 1) / d := div_nonneg (by linarith) hd.le
        dsimp [x]
        linarith
      refine ⟨x, ?_⟩
      rw [shrink, clip_right hx]
      dsimp [x]
      rw [mul_add, mul_div_cancel₀ _ hd.ne']
      ring

private theorem widen_chart {X : Type} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (ℝ × ℝ)) (he : core ⊆ e.target) :
    ∃ e' : OpenPartialHomeomorph X (ℝ × ℝ),
      rectangle ⊆ e'.target ∧ e'.symm '' core = e.symm '' core := by
  have hc : IsCompact core := isCompact_Icc.prod isCompact_singleton
  obtain ⟨δ, hδ, hδe⟩ := hc.exists_cthickening_subset_open e.open_target he
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  have hd' : d ≤ 1 := min_le_right _ _
  let s : ℝ ≃ₜ ℝ :=
    (StrictMono.orderIsoOfSurjective (shrink d) (shrink_strictMono hd hd') (shrink_surjective hd)).toHomeomorph
  let P := s.prodCongr (Homeomorph.mulLeft₀ d hd.ne')
  let e' := e.trans P.symm.toOpenPartialHomeomorph
  refine ⟨e', ?_, ?_⟩
  · intro z hz
    have hx : z.1 ∈ Icc (-2 : ℝ) 2 := hz.1
    have hy : |z.2| ≤ 1 := abs_le.mpr hz.2
    have hclip : |z.1 - clip z.1| ≤ 1 := by
      rcases le_or_gt z.1 (-1) with h | h
      · rw [clip_left h, abs_le]
        constructor <;> linarith [hx.1]
      · rcases le_or_gt z.1 1 with h' | h'
        · rw [clip_eq _ ⟨h.le, h'⟩, sub_self, abs_zero]; norm_num
        · rw [clip_right h'.le, abs_le]
          constructor <;> linarith [hx.2]
    have hdist : dist (P z) (clip z.1, 0) ≤ d := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      change |shrink d z.1 - clip z.1| ≤ d ∧ |d * z.2 - 0| ≤ d
      rw [show shrink d z.1 - clip z.1 = d * (z.1 - clip z.1) by unfold shrink; ring,
        sub_zero, abs_mul, abs_mul, abs_of_pos hd]
      exact ⟨by simpa using mul_le_mul_of_nonneg_left hclip hd.le,
        by simpa using mul_le_mul_of_nonneg_left hy hd.le⟩
    have hp := hδe (Metric.mem_cthickening_of_dist_le (P z) (clip z.1, 0) δ core
      ⟨clip_mem _, rfl⟩ (hdist.trans (min_le_left _ _)))
    rw [OpenPartialHomeomorph.trans_target]
    exact ⟨trivial, hp⟩
  · have hfix (z : ℝ × ℝ) (hz : z ∈ core) : P z = z := by
      have hx : z.1 ∈ Icc (-1 : ℝ) 1 := hz.1
      have hy : z.2 = 0 := hz.2
      change (shrink d z.1, d * z.2) = z
      apply Prod.ext
      · change shrink d z.1 = z.1
        rw [shrink, clip_eq _ hx]
        ring
      · change d * z.2 = z.2
        rw [hy, mul_zero]
    apply image_congr
    intro z hz
    change e.symm (P z) = e.symm z
    rw [hfix z hz]

/-- The corners above a quotient vertex occur in one cyclic list. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (p : Fin n → Fin n), Function.Involutive p →
    ∀ i, ∃ (k : ℕ) (hk : 0 < k) (v : Fin k → Fin n), VertexCycle hn p i hk v

/-- At a quotient vertex, assemble the half disk at each corner in cyclic order. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (p : Fin n → Fin n),
    Function.Involutive p → (∀ i, p i ≠ i) →
    ∀ (i : Fin n) (k : ℕ) (hk : 0 < k) (v : Fin k → Fin n),
      VertexCycle hn p i hk v → HasPlanarNeighborhood (vertex p i)

/-- At a point strictly inside an edge, glue the two incident half strips. -/
def H3 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (p : Fin n → Fin n),
    Function.Involutive p → (∀ i, p i ≠ i) →
    ∀ (i : Fin n) (t : Icc (0 : ℝ) 1),
      t.val ∈ Ioo 0 1 → HasPlanarNeighborhood (edge p i t)

/-- An embedded arc with a planar neighborhood at each of its points
has a single straight chart containing it. -/
def H4 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (f : Icc (0 : ℝ) 1 → X), IsEmbedding f →
    (∀ t, HasPlanarNeighborhood (f t)) →
    ∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
      core ⊆ e.target ∧ range f = e.symm '' core

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro hcycle hvertex hedge harc n hn p hp hf i hi
  have hpos : 0 < n := by omega
  have hT2 : T2Space (Polygon p) :=
    OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.polygon_t2 hpos p hp
  have localVertex (j : Fin n) :
      HasPlanarNeighborhood (vertex p j) := by
    obtain ⟨k, hk, v, hv⟩ := hcycle n hpos p hp j
    exact hvertex n hpos p hp hf j k hk v hv
  have hlocal (t : Icc (0 : ℝ) 1) : HasPlanarNeighborhood (edge p i t) := by
    by_cases h0 : t.val = 0
    · have he : edge p i t = vertex p i := by simp [edge, vertex, h0]
      exact he ▸ localVertex i
    by_cases h1 : t.val = 1
    · have hs := OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.side_one hpos i
      have he : edge p i t = vertex p (next hpos i) := by
        rw [edge, h1]
        exact congrArg (Quot.mk (PairRel p)) hs
      exact he ▸ localVertex (next hpos i)
    exact hedge n hpos p hp hf i t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩
  obtain ⟨e, he, hArc⟩ := @harc (Polygon p) inferInstance hT2 inferInstance (edge p i) hi hlocal
  obtain ⟨e', hrect, hcore⟩ := widen_chart e he
  exact ⟨e', hrect, hArc.trans hcore.symm⟩

end

end OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
