import OMAReductions.R_Erdos213_erdos_213_R1_H2_R1_H2_R1

open EuclideanGeometry AffineSubspace


private theorem strictTriple (x y z : (EuclideanSpace ℝ (Fin 2)))
    (a : dist x z < dist x y + dist y z)
    (b : dist y x < dist y z + dist z x)
    (c : dist z y < dist z x + dist x y) :
    ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact a.ne h.dist_add_dist.symm
  · exact b.ne h.dist_add_dist.symm
  · exact c.ne h.dist_add_dist.symm

theorem OMA.solution : OMA.R_Erdos213_erdos_213_R1_H2_R1_H2_R1.H1 := by
  rintro n p d _ hd ⟨ht, hp⟩
  have tri (x y z : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ Set.range p) (hy : y ∈ Set.range p)
      (hz : z ∈ Set.range p) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      dist x z < dist x y + dist y z := by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := hz
    simp only [hd]
    exact_mod_cast ht i j k (mt (congrArg p) hxy) (mt (congrArg p) hxz) (mt (congrArg p) hyz)
  constructor
  · intro x hx y hy z hz a b c
    exact strictTriple x y z (tri x y z hx hy hz a c b)
      (tri y z x hy hz hx b a.symm c.symm) (tri z x y hz hx hy c.symm b.symm a)
  rintro Q ⟨hs, hn⟩ ⟨o, r, ho⟩
  obtain ⟨x, y, z, w, a, b, c, e, f, g, rfl⟩ := Set.ncard_eq_four.mp hn
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at hs
  obtain ⟨hx, hy, hz, hw⟩ := hs
  let I := inversion w (1 : ℝ)
  have inv (u v t : (EuclideanSpace ℝ (Fin 2))) (hu : u ∈ Set.range p) (hv : v ∈ Set.range p)
      (ht' : t ∈ Set.range p) (uv : u ≠ v) (ut : u ≠ t) (vt : v ≠ t)
      (uw : u ≠ w) (vw : v ≠ w) (tw : t ≠ w) :
      dist (I u) (I t) < dist (I u) (I v) + dist (I v) (I t) := by
    have h : dist u t * dist v w < dist u v * dist t w + dist u w * dist v t := by
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      obtain ⟨k, rfl⟩ := ht'
      obtain ⟨l, rfl⟩ := hw
      simp only [hd]
      exact_mod_cast hp i j k l (mt (congrArg p) uv) (mt (congrArg p) ut)
        (mt (congrArg p) uw) (mt (congrArg p) vt) (mt (congrArg p) vw) (mt (congrArg p) tw)
    dsimp only [I]
    rw [dist_inversion_inversion uw tw, dist_inversion_inversion uw vw,
      dist_inversion_inversion vw tw]
    have hu' := dist_pos.mpr uw
    have hv' := dist_pos.mpr vw
    have ht'' := dist_pos.mpr tw
    field_simp
    linarith
  apply strictTriple (I x) (I y) (I z) (inv x y z hx hy hz a b e c f g)
    (inv y z x hy hz hx e a.symm b.symm f g c) (inv z x y hz hx hy b.symm e.symm a g c f)
  have hw' := ho w (by simp)
  have ow : o ≠ w := by
    rintro rfl
    exact c (dist_eq_zero.mp ((ho x (by simp)).trans (hw'.symm.trans (dist_self _))))
  have mem (u : (EuclideanSpace ℝ (Fin 2))) (hu : u ∈ ({x,y,z,w} : Set (EuclideanSpace ℝ (Fin 2)))) (ne : u ≠ w) :
      I u ∈ perpBisector w (I o) := by
    apply (inversion_mem_perpBisector_inversion_iff one_ne_zero ne ow).mpr
    rw [ho u hu, dist_comm o w, hw']
  have line : Collinear ℝ (perpBisector w (I o) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [collinear_iff_finrank_le_one, ← direction_eq_vectorSpan, direction_perpBisector]
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
    have ne : I o ≠ w := mt (inversion_eq_center one_ne_zero).mp ow
    exact (Submodule.finrank_orthogonal_span_singleton (n := 1) (vsub_ne_zero.mpr ne)).le
  apply line.subset
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨mem x (by simp) c, mem y (by simp) f, mem z (by simp) g⟩
