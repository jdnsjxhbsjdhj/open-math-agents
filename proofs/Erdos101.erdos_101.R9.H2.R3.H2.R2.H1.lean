import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2.H1 := by
  classical
  intro δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (12 / δ)
  have hKδ := (div_lt_iff₀ hδ).mp hK
  have hk : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hkN : 0 < K := by exact_mod_cast hk
  refine ⟨δ / K, div_pos hδ hk, K, ?_⟩
  intro S C hN hC cap rich
  let X := S.image Prod.fst
  let e := (X.orderIsoOfFin rfl).symm
  let r (x : ℝ) := if h : x ∈ X then (e ⟨x,h⟩).val else 0
  have m {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X) (h : x ≤ y) : r x ≤ r y := by
    simp only [r, dif_pos hx, dif_pos hy]
    exact e.monotone (show (⟨x,hx⟩ : X) ≤ ⟨y,hy⟩ from h)
  have inj {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X) (h : r x = r y) : x = y := by
    simp only [r, dif_pos hx, dif_pos hy] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  let d := S.card / K + 1
  have hd : 0 < d := Nat.succ_pos _
  let f (x : ℝ) := r x / d
  have maps (x) (hx : x ∈ C) : f x ∈ Finset.range K := by
    have hx' : x ∈ X := hC hx
    have hl : r x < X.card := by simpa [r, hx'] using (e ⟨x,hx'⟩).isLt
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    exact (hl.trans_le Finset.card_image_le).trans (by
      simpa [d, Nat.mul_comm] using Nat.lt_mul_div_succ S.card hkN)
  obtain ⟨j, _, hj⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    (b := δ / K * S.card) maps (by
      rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hk.ne']
      exact rich)
  let D := C.filter (fun x => f x = j)
  change δ / K * S.card < (D.card : ℝ) at hj
  have hD : D.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (lt_of_le_of_lt (by positivity) hj : (0 : ℝ) < D.card))
  let a := D.min' hD
  let b := D.max' hD
  have ha := Finset.mem_filter.mp (D.min'_mem hD)
  have hb := Finset.mem_filter.mp (D.max'_mem hD)
  refine ⟨a, b, D.min'_le _ (D.max'_mem hD), ?_, ?_⟩
  · let T := S.filter (fun p => p.1 ∈ Set.Icc a b)
    let Y := T.image Prod.fst
    have i {x} (hx : x ∈ Y) : x ∈ X ∧ f x = j := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hp
      have h : p.1 ∈ X := Finset.mem_image_of_mem _ hs
      exact ⟨h, le_antisymm ((Nat.div_le_div_right (m h (hC hb.1) hi.2)).trans_eq hb.2)
        (ha.2 ▸ Nat.div_le_div_right (m (hC ha.1) h hi.1))⟩
    have hy : Y.card ≤ d := by
      rw [← Finset.card_range d]
      apply Finset.card_le_card_of_injOn (fun x => r x % d)
      · exact fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hd)
      · intro x hx y hy he
        apply inj (i hx).1 (i hy).1
        have eq : r x / d = r y / d := (i hx).2.trans (i hy).2.symm
        change r x % d = r y % d at he
        grind [Nat.mod_add_div]
    have ht : T.card ≤ 3 * Y.card := Finset.card_le_mul_card_image T 3 (fun x _ =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (cap x))
    have hdK : d * K ≤ 2 * S.card := by
      dsimp [d]
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self S.card K
      omega
    have hp : T.card * K ≤ 6 * S.card := by
      nlinarith [Nat.mul_le_mul_right K (ht.trans (Nat.mul_le_mul_left 3 hy))]
    have hr : (T.card : ℝ) * K ≤ 6 * S.card := by exact_mod_cast hp
    change (T.card : ℝ) ≤ _
    apply le_of_mul_le_mul_right (a := (K : ℝ)) _ hk
    nlinarith [mul_le_mul_of_nonneg_right hKδ.le (Nat.cast_nonneg (α := ℝ) S.card)]
  · apply hj.trans_le
    exact Nat.cast_le.mpr (Finset.card_le_card (fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, D.min'_le x hx, D.le_max' x hx⟩))
