import OMAStatements.S_mo_263675

open OMA.S_mo_263675
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_263675.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h11 m
    omega
  · intro K _ n A htwo hskew hdet
    classical
    by_contra hn
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hn
    have he : A.det = (-1 : K) ^ n * A.det := by
      calc
        A.det = A.transpose.det := (Matrix.det_transpose A).symm
        _ = (-A).det := congrArg Matrix.det hskew
        _ = _ := by rw [Matrix.det_neg, Fintype.card_fin]
    have hp : (-1 : K) ^ n = -1 := by
      rw [hj, pow_add, pow_mul]
      norm_num
    rw [hp, neg_one_mul] at he
    exact (mul_ne_zero htwo hdet) (by linear_combination he)
  · intro m
    classical
    let L : Fin (m + 1) → Fin (2 * (m + 1)) := fun i => ⟨i.val, by omega⟩
    let R : Fin (m + 1) → Fin (2 * (m + 1)) := fun i => ⟨m + 1 + i.val, by omega⟩
    have hL : Function.Injective L := by
      intro i j h
      apply Fin.ext
      exact congrArg (fun a : Fin (2 * (m + 1)) => a.val) h
    have hR : Function.Injective R := by
      intro i j h
      apply Fin.ext
      have hv := congrArg Fin.val h
      change m + 1 + i.val = m + 1 + j.val at hv
      omega
    have hd (i j : Fin (m + 1)) : L i ≠ R j := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = m + 1 + j.val at hv
      omega
    have split (a : Fin (2 * (m + 1))) : (∃ i, a = L i) ∨ (∃ i, a = R i) := by
      by_cases h : a.val < m + 1
      · exact Or.inl ⟨⟨a.val, h⟩, rfl⟩
      · refine Or.inr ⟨⟨a.val - (m + 1), by omega⟩, Fin.ext ?_⟩
        change a.val = m + 1 + (a.val - (m + 1))
        omega
    let e (a : Fin (2 * (m + 1))) (b : Fin (2 * (m + 1))) : ℚ :=
      if b = a then 1 else 0
    have left_test (u : Fin (2 * (m + 1)) → ℚ) (j : Fin (m + 1)) :
        sympForm m u (e (L j)) = -u (R j) := by
      change (∑ i, (u (L i) * e (L j) (R i) - u (R i) * e (L j) (L i))) = _
      rw [Finset.sum_sub_distrib]
      simp [e, fun i => (hd j i).symm, hL.eq_iff, mul_ite]
    have right_test (u : Fin (2 * (m + 1)) → ℚ) (j : Fin (m + 1)) :
        sympForm m u (e (R j)) = u (L j) := by
      change (∑ i, (u (L i) * e (R j) (R i) - u (R i) * e (R j) (L i))) = _
      simp [e, hd, hR.eq_iff, mul_ite]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      constructor
      · unfold sympForm
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · unfold sympForm
        apply Finset.sum_eq_zero
        intro i _
        ring
    · intro u hu
      funext a
      rcases split a with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simpa only [right_test, Pi.zero_apply] using hu (e (R i))
      · simpa only [left_test, neg_eq_zero, Pi.zero_apply] using hu (e (L i))
    · intro u v hu hv
      change ∀ i, u (R i) = 0 at hu
      change ∀ i, v (R i) = 0 at hv
      change (∑ i, (u (L i) * v (R i) - u (R i) * v (L i))) = 0
      simp [hu, hv]
    · intro u hu
      change ∀ i, u (R i) = 0
      intro i
      have hmem : e (L i) ∈ lagSub m := by
        change ∀ j, e (L i) (R j) = 0
        intro j
        simp [e, (hd i j).symm]
      simpa only [left_test, neg_eq_zero] using hu _ hmem
    · let f : lagSub m →ₗ[ℚ] (Fin (m + 1) → ℚ) :=
        { toFun := fun u i => u.val (L i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hi : Function.Injective f := by
        intro u v h
        apply Subtype.ext
        funext a
        rcases split a with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact congrFun h i
        · exact (u.property i).trans (v.property i).symm
      have hs : Function.Surjective f := by
        intro w
        let u (a : Fin (2 * (m + 1))) : ℚ :=
          if h : a.val < m + 1 then w ⟨a.val, h⟩ else 0
        refine ⟨⟨u, ?_⟩, ?_⟩
        · change ∀ i, u (R i) = 0
          intro i
          have hr : ¬ (R i).val < m + 1 := by
            change ¬ m + 1 + i.val < m + 1
            omega
          exact dif_neg hr
        · funext i
          change u (L i) = w i
          have hl : (L i).val < m + 1 := i.isLt
          rw [show u (L i) = w ⟨(L i).val, hl⟩ from dif_pos hl]
      simpa using (LinearEquiv.ofBijective f ⟨hi, hs⟩).finrank_eq
