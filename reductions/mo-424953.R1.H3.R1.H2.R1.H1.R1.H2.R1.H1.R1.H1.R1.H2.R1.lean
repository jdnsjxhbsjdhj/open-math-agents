import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators Classical

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Geometric realization of a finite simple graph. -/
private abbrev GraphReal (m : ℕ) (G : SimpleGraph (Fin m)) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ u v : Fin m, (u = v ∨ G.Adj u v) ∧ ∀ w, x w ≠ 0 → w = u ∨ w = v}

/-- Affine realization of a finite simple graph determined by vertex positions. -/
private noncomputable abbrev affineGraphMap {m : ℕ} {G : SimpleGraph (Fin m)}
    (p : Fin m → E2) (x : GraphReal m G) : E2 :=
  ∑ v : Fin m, x.1 v • p v

/-- Piecewise-linear curve on `[0, 1]` through `k + 2` waypoints with uniform breakpoints. -/
private noncomputable def polyline {k : ℕ} (q : Fin (k + 2) → E2)
    (t : Set.Icc (0 : ℝ) 1) : E2 :=
  let s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  let j : ℕ := min k ⌊s⌋₊
  let r : ℝ := s - (j : ℝ)
  (1 - r) • q ⟨j, by omega⟩ + r • q ⟨j + 1, by omega⟩

/-- Geometric realization of a finite 2-dimensional simplicial complex. -/
private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

/-- Affine map determined by vertex positions `p : Fin m → E2`. -/
private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (x : GeomReal m T) : E2 :=
  ∑ v : Fin m, x.1 v • p v

/-- A vertex whose link in `S` is a simple cycle of length at least 3. -/
private abbrev IsInteriorVertex {m : ℕ} (S : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ S ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

/-- The 1-skeleton simple graph of a finite 2-dimensional simplicial complex. -/
private abbrev oneSkeleton {m : ℕ} (S : Finset (Finset (Fin m))) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ t ∈ S, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hu, hv⟩ => ⟨hne.symm, t, ht, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- A combinatorial triangulation of the 2-sphere: every face is a triangle, every vertex
link is a simple cycle of length at least 3, the 1-skeleton is connected, and Euler
characteristic equals 2 (`F + 4 = 2 * V` since `3 * F = 2 * E`). -/
private abbrev IsSphereTriangulation (m : ℕ) (S : Finset (Finset (Fin m))) : Prop :=
  (∀ t ∈ S, t.card = 3) ∧
  (∀ v : Fin m, IsInteriorVertex S v) ∧
  (oneSkeleton S).Connected ∧
  S.card + 4 = 2 * m

/-- The standard closed right triangle in `ℝ²` with vertices `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
private abbrev stdTriangle : Set E2 :=
  {q : E2 | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}

private noncomputable def corner (i : Fin 3) : E2 :=
  WithLp.toLp 2 ![if i = 0 then 1 else 0, if i = 1 then 1 else 0]

private theorem continuous_extend {D : Set E2} (hD : IsClosed D) (f : D ≃ₜ D)
    (hf : ∀ z : D, z.val ∈ frontier D → f z = z) :
    Continuous (fun x : E2 => if hx : x ∈ D then (f ⟨x, hx⟩).val else x) := by
  classical
  let g : E2 → E2 := fun x => if hx : x ∈ D then (f ⟨x, hx⟩).val else x
  have hDf : ∀ x ∈ frontier D, g x = id x := by
    intro x hx
    have hxD := hD.frontier_subset hx
    simpa [g, hxD] using congrArg Subtype.val (hf ⟨x, hxD⟩ hx)
  have hcont : ContinuousOn g (closure D) := by
    rw [hD.closure_eq, continuousOn_iff_continuous_domRestrict]
    have hcomp : Continuous (fun z : D => (f z).val) :=
      continuous_subtype_val.comp f.continuous
    convert hcomp using 1
    funext z
    exact dif_pos z.property
  have hc := continuous_if (p := fun x => x ∈ D) hDf hcont continuous_id.continuousOn
  convert hc using 1
  funext x
  by_cases hx : x ∈ D <;> simp [g, hx]

private noncomputable def extend {D : Set E2} (hD : IsClosed D) (f : D ≃ₜ D)
    (hf : ∀ z : D, z.val ∈ frontier D → f z = z) : E2 ≃ₜ E2 := by
  classical
  refine
    { toFun := fun x => if hx : x ∈ D then (f ⟨x, hx⟩).val else x
      invFun := fun x => if hx : x ∈ D then (f.symm ⟨x, hx⟩).val else x
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := continuous_extend hD f hf
      continuous_invFun := continuous_extend hD f.symm (fun z hz => by
        apply f.injective
        rw [f.apply_symm_apply, hf z hz]) }
  · intro x
    by_cases hx : x ∈ D
    · simp only [dif_pos hx, dif_pos (f ⟨x, hx⟩).property]
      exact congrArg Subtype.val (f.symm_apply_apply ⟨x, hx⟩)
    · simp [hx]
  · intro x
    by_cases hx : x ∈ D
    · simp only [dif_pos hx, dif_pos (f.symm ⟨x, hx⟩).property]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩)
    · simp [hx]

private lemma extend_apply {D : Set E2} (hD : IsClosed D) (f : D ≃ₜ D)
    (hf : ∀ z : D, z.val ∈ frontier D → f z = z) (x : D) :
    extend hD f hf x.val = (f x).val := by
  classical
  change (if hx : x.val ∈ D then (f ⟨x.val, hx⟩).val else x.val) = _
  rw [dif_pos x.property]

private theorem isCompact_geomReal (m : ℕ) (T : Finset (Finset (Fin m))) :
    CompactSpace (GeomReal m T) := by
  let S : Set (Fin m → ℝ) :=
    {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}
  have hS_sub : S ⊆ stdSimplex ℝ (Fin m) := fun x hx => ⟨hx.1, hx.2.1⟩
  have hS_closed : IsClosed S := by
    have h1 : S = stdSimplex ℝ (Fin m) ∩
        ⋃ t ∈ (T : Set (Finset (Fin m))), ⋂ (v : Fin m) (_ : v ∉ t), {x : Fin m → ℝ | x v = 0} := by
      ext x
      simp only [S, stdSimplex, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Finset.mem_coe]
      constructor
      · rintro ⟨h0, h1, t, ht, hsupp⟩
        refine ⟨⟨h0, h1⟩, t, ht, fun v hv => ?_⟩
        by_contra hne
        exact hv (hsupp v hne)
      · rintro ⟨⟨h0, h1⟩, t, ht, hzero⟩
        refine ⟨h0, h1, t, ht, fun v hne => ?_⟩
        by_contra hv
        exact hne (hzero v hv)
    rw [h1]
    refine (isClosed_stdSimplex (𝕜 := ℝ) (ι := Fin m)).inter ?_
    exact T.finite_toSet.isClosed_biUnion fun t _ =>
      isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
  exact isCompact_iff_compactSpace.mp
    ((isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin m)).of_isClosed_subset hS_closed hS_sub)

private lemma continuous_affineMap {N : ℕ} {T : Finset (Finset (Fin N))} (w : Fin N → E2) :
    Continuous (affineMap (T := T) w) :=
  continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const

private lemma isClosed_triangle : IsClosed stdTriangle := by
  have h (i : Fin 2) : Continuous (fun z : E2 => z i) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i
  exact (isClosed_le continuous_const (h 0)).inter
    ((isClosed_le continuous_const (h 1)).inter (isClosed_le ((h 0).add (h 1)) continuous_const))

private lemma affine_on_outer {N : ℕ} {T : Finset (Finset (Fin N))}
    {outer : Finset (Fin N)} {b : Fin 3 ↪ Fin N} (hb : Finset.univ.image b = outer)
    {w : Fin N → E2} (hw : ∀ i, w (b i) = corner i)
    {x : GeomReal N T} (hx : ∀ z ∉ outer, x.1 z = 0) :
    affineMap w x = ∑ i : Fin 3, x.1 (b i) • corner i := by
  classical
  calc
    affineMap w x = ∑ z ∈ Finset.univ.image b, x.1 z • w z := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz
      rw [hb] at hz
      rw [hx z hz, zero_smul]
    _ = ∑ i : Fin 3, x.1 (b i) • corner i := by
      rw [Finset.sum_image (fun i _ j _ hij => b.injective hij)]
      exact Finset.sum_congr rfl fun i _ => by rw [hw]


/-- Straightening a single simple polygonal arc in the complement of a
straight-line simple graph in the plane by a global plane homeomorphism. -/
private abbrev ArcStraightening : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (p : Fin m → E2) (u v : Fin m)
    (k : ℕ) (q : Fin (k + 2) → E2),
    Function.Injective (affineGraphMap (G := G) p) →
    u ≠ v →
    ¬ G.Adj u v →
    q 0 = p u →
    q (Fin.last (k + 1)) = p v →
    Function.Injective (polyline q) →
    (∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 < 1 →
      polyline q t ∉ Set.range (affineGraphMap (G := G) p)) →
    ∃ (H : E2 ≃ₜ E2) (p' : Fin m → E2),
      (∀ x : GraphReal m G, H (affineGraphMap p x) = affineGraphMap p' x) ∧
      H '' Set.range (polyline q) = segment ℝ (p' u) (p' v)

/-- Complete the polygonal drawing to a disk triangulation. The arc is one abstract
edge, and the three outer edges have their affine parameters. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (p : Fin m → E2) (u v : Fin m)
    (k : ℕ) (q : Fin (k + 2) → E2),
    Function.Injective (affineGraphMap (G := G) p) →
    u ≠ v →
    ¬ G.Adj u v →
    q 0 = p u →
    q (Fin.last (k + 1)) = p v →
    Function.Injective (polyline q) →
    (∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 < 1 →
      polyline q t ∉ Set.range (affineGraphMap (G := G) p)) →
    ∃ (N : ℕ) (T : Finset (Finset (Fin N))) (outer : Finset (Fin N))
      (j : Fin m ↪ Fin N),
      outer.card = 3 ∧ outer ∉ T ∧ IsSphereTriangulation N (insert outer T) ∧
      ∀ b : Fin 3 ↪ Fin N, Finset.univ.image b = outer →
        ∃ (F : E2 ≃ₜ E2) (old : GeomReal N T ≃ₜ stdTriangle)
          (g : GraphReal m G → GeomReal N T) (a : Set.Icc (0 : ℝ) 1 → GeomReal N T),
          (∀ x, (old (g x)).val = F (affineGraphMap p x)) ∧
          (∀ t, (old (a t)).val = F (polyline q t)) ∧
          (∀ (w : Fin N → E2) x, affineMap w (g x) = affineGraphMap (w ∘ j) x) ∧
          (∀ (w : Fin N → E2) t,
            affineMap w (a t) = (1 - t.1) • w (j u) + t.1 • w (j v)) ∧
          ∀ x, (old x).val ∈ frontier stdTriangle →
            (∀ z ∉ outer, x.1 z = 0) ∧
            (old x).val = ∑ i : Fin 3, x.1 (b i) • corner i

/-- Straight-line realization of a sphere triangulation with its outer face removed. -/
def H2 : Prop :=
  ∀ (N : ℕ) (T : Finset (Finset (Fin N))) (outer : Finset (Fin N)),
    outer.card = 3 → outer ∉ T → IsSphereTriangulation N (insert outer T) →
      ∃ (w : Fin N → E2) (b : Fin 3 ↪ Fin N),
        Finset.univ.image b = outer ∧ (∀ i, w (b i) = corner i) ∧
        Function.Injective (affineMap (T := T) w) ∧
        Set.range (affineMap (T := T) w) = stdTriangle

theorem main : H1 → H2 → OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  change H1 → H2 → ArcStraightening
  intro complete draw
  classical
  intro m G p u v k q hp huv hn hq0 hq1 hq hclear
  obtain ⟨N, T, outer, j, hcard, hnot, hsphere, hcomplete⟩ :=
    complete m G p u v k q hp huv hn hq0 hq1 hq hclear
  obtain ⟨w, b, hb, hcorners, hw, hwr⟩ := draw N T outer hcard hnot hsphere
  obtain ⟨F, old, g, a, hg, ha, hg_aff, ha_aff, hfrontier⟩ := hcomplete b hb
  let newMap : GeomReal N T → stdTriangle := fun x =>
    ⟨affineMap w x, hwr ▸ mem_range_self x⟩
  have hnew : Function.Bijective newMap := by
    refine ⟨fun x y h => hw (congrArg Subtype.val h), fun z => ?_⟩
    have hz := (Set.ext_iff.mp hwr z.val).mpr z.property
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩
  let : CompactSpace (GeomReal N T) := isCompact_geomReal N T
  let new : GeomReal N T ≃ₜ stdTriangle :=
    ((continuous_affineMap w).subtype_mk _).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective newMap hnew)
  let f := old.symm.trans new
  have hf : ∀ z : stdTriangle, z.val ∈ frontier stdTriangle → f z = z := by
    intro z hz
    let x := old.symm z
    have hx : old x = z := old.apply_symm_apply z
    have ⟨hsupp, hval⟩ := hfrontier x (hx.symm ▸ hz)
    apply Subtype.ext
    change affineMap w x = z.val
    rw [affine_on_outer hb hcorners hsupp, ← hval, hx]
  let H := F.trans (extend isClosed_triangle f hf)
  have hinner (x : GeomReal N T) : extend isClosed_triangle f hf (old x).val = affineMap w x := by
    rw [extend_apply]
    change (new (old.symm (old x))).val = _
    rw [old.symm_apply_apply]
    rfl
  refine ⟨H, w ∘ j, fun x => ?_, ?_⟩
  · change extend isClosed_triangle f hf (F (affineGraphMap p x)) = _
    rw [← hg, hinner, hg_aff]
  · have hline (t : Set.Icc (0 : ℝ) 1) :
        H (polyline q t) = (1 - t.1) • w (j u) + t.1 • w (j v) := by
      change extend isClosed_triangle f hf (F (polyline q t)) = _
      rw [← ha, hinner, ha_aff]
    ext z
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      rw [hline]
      exact ⟨1 - t.val, t.val, sub_nonneg.mpr t.property.2, t.property.1, by ring, rfl⟩
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      have ht1 : t ≤ 1 := by linarith
      have heq : 1 - t = s := by linarith
      let r : Set.Icc (0 : ℝ) 1 := ⟨t, ht, ht1⟩
      refine ⟨polyline q r, mem_range_self r, ?_⟩
      rw [hline]
      change (1 - t) • w (j u) + t • w (j v) = s • w (j u) + t • w (j v)
      rw [heq]

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
