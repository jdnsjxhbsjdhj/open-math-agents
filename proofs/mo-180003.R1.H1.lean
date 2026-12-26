import OMAReductions.R_mo_180003_R1

-- Credit: @bigdegenenergy.

noncomputable section

open OMA.S_mo_180003

-- The barycentric coordinates `x`, `y`, `1 - (x + y)` of the model triangle.
open AffineMap in
private def capB (i : Fin 3) : ℝ × ℝ →ᵃ[ℝ] ℝ :=
  ![fst, snd, const ℝ _ 1 - (fst + snd)] i

/-- The height of the cap: the smallest barycentric coordinate. -/
private def capH (x) :=
  min (capB 0 x) (min (capB 1 x) (capB 2 x))

/-- The vertices of piece `i`: the barycenter replaces corner `i`. -/
private def capT (i j : Fin 3) : ℝ × ℝ :=
  if j = i then (1 / 3, 1 / 3) else ![(1, 0), (0, 1), (0, 0)] j

private def capP (i) :=
  Finset.univ.image (capT i)

/-- The part of the triangle where coordinate `i` is the smallest. -/
private def capR (i) :=
  {x | (∀ j, 0 ≤ capB j x) ∧ ∀ j, capB i x ≤ capB j x}

private theorem capD (x) : x ∈ disk ↔ ∀ i, 0 ≤ capB i x := by
  simp [disk, capB, Fin.forall_fin_succ]

private theorem capE {i x} (h : ∀ j, capB i x ≤ capB j x) :
    capH x = capB i x :=
  le_antisymm (by fin_cases i <;> simp [capH]) (le_min (h 0) (le_min (h 1) (h 2)))

-- On the triangle the height vanishes exactly on the boundary.
private theorem capZ {x} (h : x ∈ disk) : capH x = 0 ↔ x ∈ diskBoundary := by
  simp [capH, capB, diskBoundary, disk] at *
  grind

private theorem capHR (i) : convexHull ℝ ↑(capP i) ⊆ capR i :=
  convexHull_min (by
    simp [capP]
    rintro _ ⟨k, rfl⟩
    fin_cases i <;> fin_cases k <;> norm_num [capT, capR, capB, Fin.forall_fin_succ])
    fun x hx y hy a b ha hb hab => by
    simp [capR, Convex.combo_affine_apply hab] at *
    constructor <;> intro j <;> nlinarith [hx.1 j, hy.1 j, hx.2 j, hy.2 j]

-- Weight `3 * m` on the barycenter and `b j - m` on the other corners, `m` the smallest coordinate.
private theorem capRH (i) : capR i ⊆ convexHull ℝ ↑(capP i) := fun x h => by
  refine mem_convexHull_of_exists_fintype (fun j => if j = i then 3 * capB i x else capB j x - capB i x)
    (capT i) (fun j => by split_ifs <;> linarith [h.1 i, h.2 j]) ?_ (by simp [capP]) ?_ <;>
    fin_cases i <;> (try ext) <;> simp [Fin.sum_univ_three, capB, capT] <;> ring

theorem OMA.solution : OMA.R_mo_180003_R1.H1 :=
  fun _ a hg => by
  refine ⟨fun x => a (x, capH x), ⟨by have := a.continuous_of_finiteDimensional; simp [capH, capB]; fun_prop,
    fun x _ y _ h => congrArg Prod.fst (a.injective h),
    Set.image_congr fun x hx => congrArg (a ⟨x, ·⟩) ((capZ hx.1).2 hx), Set.disjoint_left.2 ?_⟩,
    Finset.univ.image capP, Set.ext fun x => ⟨fun hx => let ⟨i, hi⟩ := Finite.exists_min (capB · x);
      Finset.exists_mem_image.2 ⟨i, Finset.mem_univ _, capRH i ⟨(capD x).1 hx, hi⟩⟩,
      fun h => let ⟨i, _, hx⟩ := Finset.exists_mem_image.1 h; (capD x).2 (capHR i hx).1⟩,
    Finset.forall_mem_image.2 fun i _ => ⟨a.toAffineMap.comp ((AffineMap.id ℝ _).prod (capB i)),
      fun x hx => congrArg (a ⟨x, ·⟩) (capE (capHR i hx).2)⟩⟩
  rintro _ ⟨x, hx, rfl⟩ h
  obtain ⟨q, hq, e⟩ := hg h
  cases a.injective e
  exact hx.2 ((capZ hx.1).1 hq)

end
