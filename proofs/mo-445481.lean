import OMAStatements.S_mo_445481

open OMA.S_mo_445481

theorem OMA.solution : type_of% @OMA.S_mo_445481.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n Z _ _
    classical
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨fun i a => if a = x i then 1 else 0, fun i a => by dsimp only; split <;> norm_num,
        ⟨0, x 0, by simp⟩, fun i e => ?_⟩
      simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, hx i]
    · rintro ⟨w, hw, ⟨i0, a0, h0⟩, hs⟩
      have mass : ∀ i : Fin n, ∑ a, w i.castSucc a = ∑ b, w i.succ b := by
        intro i
        set T : Finset (Z.E i) := Finset.univ.image (Z.f i) ∪ Finset.univ.image (Z.g i)
        rw [← Finset.sum_fiberwise_of_maps_to (g := Z.f i) (t := T)
            (fun a _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))),
          ← Finset.sum_fiberwise_of_maps_to (g := Z.g i) (t := T)
            (fun a _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))]
        exact Finset.sum_congr rfl fun e _ => hs i e
      have const : ∀ i, ∑ a, w i a = ∑ a, w 0 a := by
        intro i
        induction i using Fin.induction with
        | zero => rfl
        | succ i ih => rw [← mass i, ih]
      have pos : 0 < ∑ a, w 0 a := by
        rw [← const i0]
        exact lt_of_lt_of_le (lt_of_le_of_ne (hw i0 a0) (Ne.symm h0))
          (Finset.single_le_sum (fun a _ => hw i0 a) (Finset.mem_univ a0))
      have step : ∀ (i : Fin n) (a : Z.V i.castSucc), 0 < w i.castSucc a →
          ∃ b : Z.V i.succ, 0 < w i.succ b ∧ Z.f i a = Z.g i b := by
        intro i a ha
        have h1 : 0 < ∑ a' ∈ Finset.univ.filter (fun a' => Z.f i a' = Z.f i a), w i.castSucc a' :=
          lt_of_lt_of_le ha (Finset.single_le_sum (f := fun a' => w i.castSucc a')
            (fun a' _ => hw _ a') (by simp))
        rw [hs] at h1
        obtain ⟨b, hb, hpos⟩ := Finset.exists_lt_of_sum_lt
          (f := fun _ => (0 : ℚ)) (by simpa only [Finset.sum_const_zero] using h1)
        exact ⟨b, hpos, ((Finset.mem_filter.1 hb).2).symm⟩
      have start : ∃ a, 0 < w 0 a := by
        obtain ⟨a, _, h⟩ := Finset.exists_lt_of_sum_lt
          (f := fun _ => (0 : ℚ)) (s := Finset.univ) (g := w 0)
          (by simpa only [Finset.sum_const_zero] using pos)
        exact ⟨a, h⟩
      choose next hnext using step
      choose a1 ha1 using start
      let x : ∀ i : Fin (n + 1), {a : Z.V i // 0 < w i a} :=
        fun i => Fin.induction (motive := fun i => {a : Z.V i // 0 < w i a}) ⟨a1, ha1⟩
          (fun j p => ⟨next j p.1 p.2, (hnext j p.1 p.2).1⟩) i
      refine ⟨fun i => (x i).1, fun i => ?_⟩
      have : x i.succ = ⟨next i (x i.castSucc).1 (x i.castSucc).2,
          (hnext i (x i.castSucc).1 (x i.castSucc).2).1⟩ := by
        simp only [x, Fin.induction_succ]
      show Z.f i (x i.castSucc).1 = Z.g i (x i.succ).1
      rw [this]
      exact (hnext i (x i.castSucc).1 (x i.castSucc).2).2
  · rintro ⟨x, hx⟩
    exact Bool.noConfusion (show false = true from hx 0)
  · intro R _ _
    refine ⟨fun i a => if i = 0 then (if a then 1 else -1) else 0, ⟨0, true, by simp⟩, fun e => ?_⟩
    cases e <;> simp
