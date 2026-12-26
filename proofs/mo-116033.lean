import OMAStatements.S_mo_116033

open Finsupp
open OMA.S_mo_116033

theorem OMA.solution : type_of% @OMA.S_mo_116033.main := by
  intro R _ n
  have eps_s : ∀ (i : Fin n) (S : Finset (Fin n)) (m : Multiset (Fin n)) (r : R),
      eps i (single (S, m) r) = if i ∈ S then 0 else single (insert i S, m) (r * sgn R i S) := by
    intro i S m r
    simp only [eps, linearCombination_single]
    split_ifs <;> simp [smul_single]
  have del_s : ∀ (i : Fin n) (S : Finset (Fin n)) (m : Multiset (Fin n)) (r : R),
      del i (single (S, m) r) = if i ∈ m then single (S, m.erase i) r else 0 := by
    intro i S m r
    simp only [del, linearCombination_single]
    split_ifs <;> simp [smul_single]
  have ext : ∀ f g : Koszul R n →ₗ[R] Koszul R n,
      (∀ S m, f (single (S, m) 1) = g (single (S, m) 1)) → f = g := by
    intro f g h
    refine lhom_ext' fun b => LinearMap.ext_ring ?_
    exact h b.1 b.2
  have sins : ∀ (i j : Fin n) (S : Finset (Fin n)), j ∉ S →
      sgn R i (insert j S) = (if j < i then -1 else 1) * sgn R i S := by
    intro i j S hj
    simp only [sgn, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ, mul_comm]
    · rw [one_mul]
  have e2 : ∀ i : Fin n, eps (R := R) i ∘ₗ eps i = 0 := by
    intro i
    refine ext _ _ fun S m => ?_
    rw [LinearMap.comp_apply, eps_s, LinearMap.zero_apply]
    split_ifs with h
    · rw [map_zero]
    · rw [eps_s, if_pos (Finset.mem_insert_self _ _)]
  have eac : ∀ i j : Fin n, eps (R := R) i ∘ₗ eps j = -(eps (R := R) j ∘ₗ eps i) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [e2 i]; exact (neg_zero (G := Koszul R n →ₗ[R] Koszul R n)).symm
    refine ext _ _ fun S m => ?_
    have hji : j ≠ i := Ne.symm hij
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, eps_s j, eps_s i S]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj]
    · simp [hi, hj, eps_s]
    · simp [hi, hj, eps_s]
    · rw [if_neg hj, if_neg hi, eps_s, eps_s, if_neg (by simp [hij, hi]),
        if_neg (by simp [hji, hj]), Finset.insert_comm, ← single_neg]
      congr 1
      rw [sins i j S hj, sins j i S hi]
      rcases lt_or_gt_of_ne hij with h | h
      · rw [if_neg (not_lt_of_gt h), if_pos h]; ring
      · rw [if_pos h, if_neg (not_lt_of_gt h)]; ring
  have dc : ∀ i j : Fin n, del (R := R) i ∘ₗ del j = del j ∘ₗ del i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    refine ext _ _ fun S m => ?_
    have hji : j ≠ i := Ne.symm hij
    rw [LinearMap.comp_apply, LinearMap.comp_apply, del_s j, del_s i S]
    by_cases hi : i ∈ m <;> by_cases hj : j ∈ m
    · rw [if_pos hj, if_pos hi, del_s, del_s, if_pos ((Multiset.mem_erase_of_ne hij).mpr hi),
        if_pos ((Multiset.mem_erase_of_ne hji).mpr hj), Multiset.erase_comm]
    · simp [hi, hj, del_s, Multiset.mem_erase_of_ne hji]
    · simp [hi, hj, del_s, Multiset.mem_erase_of_ne hij]
    · simp [hi, hj]
  have de : ∀ i j : Fin n, del (R := R) i ∘ₗ eps j = eps j ∘ₗ del i := by
    intro i j
    refine ext _ _ fun S m => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, eps_s, del_s]
    by_cases hj : j ∈ S <;> by_cases hi : i ∈ m <;> simp [hi, hj, eps_s, del_s]
  have dif_ap : ∀ x : Koszul R n, dif x = ∑ i, eps i (del i x) := by
    intro x; simp [dif]
  have dife : ∀ i : Fin n, dif (R := R) ∘ₗ eps i = -(eps (R := R) i ∘ₗ dif) := by
    intro i
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.comp_apply, dif_ap, dif_ap, map_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := LinearMap.congr_fun (de j i) x
    have h2 := LinearMap.congr_fun (eac j i) (del j x)
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h1 h2
    rw [h1, h2]
  have difd : ∀ i : Fin n, dif (R := R) ∘ₗ del i = del i ∘ₗ dif := by
    intro i
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, dif_ap, dif_ap, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := LinearMap.congr_fun (dc j i) x
    have h2 := LinearMap.congr_fun (de i j) (del j x)
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2]
  have dd : dif (R := R) (n := n) ∘ₗ dif = 0 := by
    refine LinearMap.ext fun x => ?_
    set F : Fin n → Fin n → Koszul R n := fun i j => eps i (eps j (del i (del j x))) with hF
    have e : dif (dif x) = ∑ i, ∑ j, F i j := by
      rw [dif_ap (dif x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := LinearMap.congr_fun (difd i) x
      simp only [LinearMap.comp_apply] at h1
      rw [← h1, dif_ap, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 := LinearMap.congr_fun (dc j i) x
      simp only [LinearMap.comp_apply] at h2
      simp only [hF, h2]
    have anti : ∀ i j, F i j + F j i = 0 := by
      intro i j
      have h1 := LinearMap.congr_fun (eac i j) (del i (del j x))
      have h2 := LinearMap.congr_fun (dc j i) x
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h1 h2
      simp only [hF]
      rw [h1, h2, neg_add_cancel]
    have diag : ∀ i, F i i = 0 := by
      intro i
      exact LinearMap.congr_fun (e2 i) (del i (del i x))
    rw [LinearMap.comp_apply, LinearMap.zero_apply, e, ← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => anti p.1 p.2)
      (fun p _ hp h => hp ?_) (fun p _ => by simp) (fun p _ => by simp)
    have : p.2 = p.1 := congrArg Prod.fst h
    change F p.1 p.2 = 0
    rw [this]; exact diag _
  have free : ∀ (S : Finset (Fin n)) (m : Multiset (Fin n)),
      ((S.sort (· ≤ ·)).map (eps (R := R))).prod (single (∅, m) 1) = single (S, m) 1 := by
    intro S m
    induction S using Finset.induction_on_min with
    | empty => simp
    | insert a s ha ih =>
      have has : a ∉ s := fun h => lt_irrefl a (ha a h)
      rw [Finset.sort_insert (r := (· ≤ ·)) (fun b hb => (ha b hb).le) has, List.map_cons,
        List.prod_cons, Module.End.mul_apply, ih, eps_s, if_neg has]
      have : sgn R a s = 1 := by
        have : s.filter (· < a) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun b hb => not_lt_of_gt (ha b hb)
        simp [sgn, this]
      rw [this, mul_one]
  have homot : ∃ h : Koszul R n →ₗ[R] Koszul R n, dif ∘ₗ h + h ∘ₗ dif = LinearMap.id - augm := by
    let H : Finset (Fin n) × Multiset (Fin n) → Koszul R n := fun b =>
      if hT : (b.1 ∪ b.2.toFinset).Nonempty then
        if (b.1 ∪ b.2.toFinset).min' hT ∈ b.1 then
          single (b.1.erase ((b.1 ∪ b.2.toFinset).min' hT),
            (b.1 ∪ b.2.toFinset).min' hT ::ₘ b.2) 1
        else 0
      else 0
    let h : Koszul R n →ₗ[R] Koszul R n := linearCombination R H
    have h_s : ∀ (S : Finset (Fin n)) (m : Multiset (Fin n)) (r : R) (i0 : Fin n),
        (i0 ∈ S ∨ i0 ∈ m) → (∀ j, j ∈ S ∨ j ∈ m → i0 ≤ j) →
        h (single (S, m) r) = if i0 ∈ S then single (S.erase i0, i0 ::ₘ m) r else 0 := by
      intro S m r i0 h0 hmin
      have hm : i0 ∈ S ∪ m.toFinset := by simpa using h0
      have hT : (S ∪ m.toFinset).Nonempty := ⟨i0, hm⟩
      have e : (S ∪ m.toFinset).min' hT = i0 :=
        le_antisymm (Finset.min'_le _ _ hm)
          (Finset.le_min' _ _ _ fun y hy => hmin y (by simpa using hy))
      simp only [h, linearCombination_single, H, dif_pos hT, e]
      split_ifs <;> simp [smul_single]
    refine ⟨h, ext _ _ fun S m => ?_⟩
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    by_cases hT : (S ∪ m.toFinset).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hT
      obtain ⟨hS, hm⟩ := hT
      have hm' : m = 0 := Multiset.toFinset_eq_empty.mp hm
      subst hS hm'
      have a : augm (single ((∅ : Finset (Fin n)), (0 : Multiset (Fin n))) (1 : R)) =
          single (∅, 0) 1 := by
        simp [augm, linearCombination_single]
      have b : h (single ((∅ : Finset (Fin n)), (0 : Multiset (Fin n))) (1 : R)) = 0 := by
        simp [h, H, linearCombination_single]
      have c : dif (single ((∅ : Finset (Fin n)), (0 : Multiset (Fin n))) (1 : R)) = 0 := by
        rw [dif_ap]
        exact Finset.sum_eq_zero fun i _ => by rw [del_s, if_neg (by simp), map_zero]
      simp [a, b, c]
    have a : augm (single (S, m) (1 : R)) = 0 := by
      have : ¬ (S = ∅ ∧ m = 0) := by
        rintro ⟨rfl, rfl⟩; simp at hT
      simp only [augm, linearCombination_single, if_neg this, smul_zero]
    rw [a, sub_zero]
    set i0 := (S ∪ m.toFinset).min' hT with hi0
    have h0 : i0 ∈ S ∨ i0 ∈ m := by
      have := Finset.min'_mem _ hT
      rw [← hi0] at this; simpa using this
    have hmin : ∀ j, j ∈ S ∨ j ∈ m → i0 ≤ j := fun j hj =>
      Finset.min'_le _ _ (by simpa using hj)
    have s1 : ∀ T : Finset (Fin n), (∀ j ∈ T, i0 ≤ j) → sgn R i0 T = 1 := by
      intro T hT'
      have : T.filter (· < i0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun b hb => not_lt_of_ge (hT' b hb)
      simp [sgn, this]
    rw [h_s S m 1 i0 h0 hmin, dif_ap (single (S, m) 1), map_sum]
    by_cases hiS : i0 ∈ S
    · rw [if_pos hiS, dif_ap, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i0]
      · have t1 : eps i0 (del i0 (single (S.erase i0, i0 ::ₘ m) (1 : R))) = single (S, m) 1 := by
          rw [del_s, if_pos (Multiset.mem_cons_self _ _), Multiset.erase_cons_head, eps_s,
            if_neg (Finset.notMem_erase _ _), Finset.insert_erase hiS, one_mul,
            s1 _ fun j hj => hmin j (Or.inl (Finset.mem_of_mem_erase hj))]
        have t2 : h (eps i0 (del i0 (single (S, m) (1 : R)))) = 0 := by
          rw [del_s]
          split_ifs
          · rw [eps_s, if_pos hiS, map_zero]
          · rw [map_zero, map_zero]
        rw [t1, t2, add_zero]
      · intro j _ hj
        rw [del_s (S := S.erase i0), del_s (S := S)]
        by_cases hjm : j ∈ m
        swap
        · simp [hjm, hj]
        rw [if_pos hjm, if_pos (Multiset.mem_cons_of_mem hjm), Multiset.erase_cons_tail _ (Ne.symm hj),
          eps_s, eps_s]
        by_cases hjS : j ∈ S
        · rw [if_pos hjS, if_pos (Finset.mem_erase.mpr ⟨hj, hjS⟩), map_zero, add_zero]
        rw [if_neg hjS, if_neg (fun c => hjS (Finset.mem_of_mem_erase c))]
        have hlt : i0 < j := lt_of_le_of_ne (hmin j (Or.inr hjm)) (Ne.symm hj)
        rw [h_s _ _ _ i0 (Or.inl (Finset.mem_insert_of_mem hiS)) (fun k hk => by
          rcases hk with hk | hk
          · rcases Finset.mem_insert.mp hk with rfl | hk
            · exact hlt.le
            · exact hmin k (Or.inl hk)
          · exact hmin k (Or.inr (Multiset.mem_of_mem_erase hk))),
          if_pos (Finset.mem_insert_of_mem hiS), Finset.erase_insert_of_ne hj]
        have sg : sgn R j S = -sgn R j (S.erase i0) := by
          conv_lhs => rw [← Finset.insert_erase hiS]
          rw [sins j i0 _ (Finset.notMem_erase _ _), if_pos hlt, neg_one_mul]
        rw [sg, mul_neg, single_neg, add_neg_cancel]
      · intro c; exact absurd (Finset.mem_univ _) c
    · have him : i0 ∈ m := h0.resolve_left hiS
      rw [if_neg hiS, map_zero, zero_add, Finset.sum_eq_single i0]
      · rw [del_s, if_pos him, eps_s, if_neg hiS, one_mul, s1 S fun j hj => hmin j (Or.inl hj),
          h_s _ _ _ i0 (Or.inl (Finset.mem_insert_self _ _)) (fun k hk => by
            rcases hk with hk | hk
            · rcases Finset.mem_insert.mp hk with rfl | hk
              · exact le_rfl
              · exact hmin k (Or.inl hk)
            · exact hmin k (Or.inr (Multiset.mem_of_mem_erase hk))),
          if_pos (Finset.mem_insert_self _ _), Finset.erase_insert hiS, Multiset.cons_erase him]
      · intro j _ hj
        rw [del_s]
        split_ifs with hjm
        swap
        · rw [map_zero, map_zero]
        rw [eps_s]
        split_ifs with hjS
        · rw [map_zero]
        have hlt : i0 < j := lt_of_le_of_ne (hmin j (Or.inr hjm)) (Ne.symm hj)
        have c : i0 ∉ insert j S := by simp [hiS, Ne.symm hj]
        rw [h_s _ _ _ i0 (Or.inr ((Multiset.mem_erase_of_ne (Ne.symm hj)).mpr him)) (fun k hk => by
          rcases hk with hk | hk
          · rcases Finset.mem_insert.mp hk with rfl | hk
            · exact hlt.le
            · exact hmin k (Or.inl hk)
          · exact hmin k (Or.inr (Multiset.mem_of_mem_erase hk))), if_neg c]
      · intro c; exact absurd (Finset.mem_univ _) c
  refine ⟨e2, eac, free, dife, dd, homot, ?_, difd, dc, ?_, ?_⟩
  · intro x
    rw [dif_ap]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
  · intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro m hm
      have : m = 0 := Multiset.card_eq_zero.mp hm
      simp [this]
    | append_singleton l a ih =>
      intro m hm
      rw [List.map_append, List.prod_append, Module.End.mul_apply]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [del_s]
      have e : ((l ++ [a] : List (Fin n)) : Multiset (Fin n)) = a ::ₘ (l : Multiset (Fin n)) := by
        rw [← Multiset.coe_add, add_comm]; rfl
      split_ifs with ha hm' hm'
      · rw [ih _ (by rw [Multiset.card_erase_of_mem ha, hm]; simp), if_pos]
        rw [hm', e, Multiset.erase_cons_head]
      · rw [ih _ (by rw [Multiset.card_erase_of_mem ha, hm]; simp), if_neg]
        intro c
        apply hm'
        rw [e, ← c, Multiset.cons_erase ha]
      · exact absurd (by rw [hm', e]; exact Multiset.mem_cons_self _ _) ha
      · rw [map_zero]
  · intro k
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]
