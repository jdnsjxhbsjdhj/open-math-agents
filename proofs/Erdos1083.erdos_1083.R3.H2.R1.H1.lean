import OMAReductions.R_Erdos1083_erdos_1083_R3_H2_R1

/-! Bound the distances on a subset of the integer grid. -/

open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R3_H2_R1.H1 := by
  classical
  intro d m n _hd hm hn
  let f : (Fin d → Fin m) → ℝ^d := fun x => WithLp.toLp 2 (fun i => ((x i).val : ℝ))
  have hf : Function.Injective f := by
    intro x y h
    funext i
    apply Fin.ext
    have e : ((x i).val : ℝ) = (y i).val := congrArg (fun z : ℝ^d => z i) h
    exact_mod_cast e
  have hc : n ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf]
    simpa [Fintype.card_fun] using hn
  obtain ⟨S, hS, hs⟩ := Finset.exists_subset_card_eq hc
  refine ⟨S, hs, ?_⟩
  let B := (d + 1) * m ^ 2
  let g : ℕ → ℝ := fun k => Real.sqrt k
  suffices distanceSet S ⊆ (Finset.range B).image g from
    (Finset.card_le_card this).trans (Finset.card_image_le.trans (Finset.card_range B).le)
  intro r hr
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp hab
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (hS ha)
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp (hS hb)
  change f x = a at hx
  change f y = b at hy
  subst a b
  let u := fun i => Nat.dist (x i).val (y i).val
  refine Finset.mem_image.mpr ⟨∑ i, u i ^ 2, Finset.mem_range.mpr ?_, ?_⟩
  · calc
      _ ≤ ∑ _i : Fin d, m ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Nat.pow_le_pow_left
        unfold u Nat.dist
        omega
      _ = d * m ^ 2 := by simp
      _ < B := by unfold B; rw [add_mul, one_mul]; exact Nat.lt_add_of_pos_right (by positivity)
  · change Real.sqrt ↑(∑ i, u i ^ 2) = dist (f x) (f y)
    rw [EuclideanSpace.dist_eq, Nat.cast_sum]
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_pow]
    apply congrArg (fun t : ℝ => t ^ 2)
    change (Nat.dist (x i).val (y i).val : ℝ) = dist ((x i).val : ℝ) ((y i).val : ℝ)
    rcases le_total (x i).val (y i).val with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, dist_comm, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
