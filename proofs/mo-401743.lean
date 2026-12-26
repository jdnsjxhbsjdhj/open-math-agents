import OMAStatements.S_mo_401743

open OMA.S_mo_401743 Finset

namespace P401743

variable (k : Type) [CommRing k]

noncomputable def homMon (b : Mon) : Mon →₀ k :=
  if H : (b.1.support ∪ b.2).Nonempty then
    (if (b.1.support ∪ b.2).min' H ∈ b.2 then 0
     else Finsupp.single (b.1 - Finsupp.single ((b.1.support ∪ b.2).min' H) 1,
       insert ((b.1.support ∪ b.2).min' H) b.2) 1)
  else 0

noncomputable def hom : (Mon →₀ k) →ₗ[k] (Mon →₀ k) := Finsupp.linearCombination k (homMon k)

lemma bock_single (b : Mon) (c : k) : bock k (Finsupp.single b c) = c • bockMon k b := by
  simp [bock, Finsupp.linearCombination_single]

lemma hom_single (b : Mon) (c : k) : hom k (Finsupp.single b c) = c • homMon k b := by
  simp [hom, Finsupp.linearCombination_single]

lemma homMon_eq (b : Mon) (i : ℕ) (mem : i ∈ b.1.support ∪ b.2)
    (le : ∀ j ∈ b.1.support ∪ b.2, i ≤ j) :
    homMon k b = if i ∈ b.2 then 0
      else Finsupp.single (b.1 - Finsupp.single i 1, insert i b.2) 1 := by
  have H : (b.1.support ∪ b.2).Nonempty := ⟨i, mem⟩
  have e : (b.1.support ∪ b.2).min' H = i :=
    le_antisymm (min'_le _ _ mem) (le_min' _ _ _ le)
  simp only [homMon, dif_pos H, e]

lemma sq (b : Mon) : bock k (bockMon k b) = 0 := by
  obtain ⟨m, S⟩ := b
  have e : bock k (bockMon k (m, S)) = ∑ x ∈ S.sigma (fun j => S.erase j),
      Finsupp.single (m + Finsupp.single x.1 1 + Finsupp.single x.2 1, (S.erase x.1).erase x.2)
        ((-1 : k) ^ (S.filter (· < x.1)).card *
          (-1) ^ ((S.erase x.1).filter (· < x.2)).card) := by
    rw [sum_sigma]
    conv_lhs => arg 2; unfold bockMon
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [bock_single, bockMon, smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]
  rw [e]
  have key : ∀ j l, j ∈ S → l ∈ S → j < l →
      (-1 : k) ^ (S.filter (· < j)).card * (-1) ^ ((S.erase j).filter (· < l)).card +
      (-1 : k) ^ (S.filter (· < l)).card * (-1) ^ ((S.erase l).filter (· < j)).card = 0 := by
    intro j l hj _ h
    have a : (S.erase l).filter (· < j) = S.filter (· < j) := by
      rw [filter_erase, erase_eq_of_notMem]
      simp only [mem_filter, not_and]; intro _; omega
    have b : ((S.erase j).filter (· < l)).card + 1 = (S.filter (· < l)).card := by
      rw [filter_erase, card_erase_add_one]
      exact mem_filter.2 ⟨hj, h⟩
    rw [a, ← b, pow_succ]; ring
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, l⟩ h
    simp only [mem_sigma, mem_erase] at h
    obtain ⟨hj, ne, hl⟩ := h
    have s1 : (S.erase l).erase j = (S.erase j).erase l := erase_right_comm
    have s2 : m + Finsupp.single l 1 + Finsupp.single j 1 =
        m + Finsupp.single j 1 + Finsupp.single l 1 := add_right_comm _ _ _
    simp only [s1, s2, ← Finsupp.single_add]
    rw [Finsupp.single_eq_zero]
    rcases lt_or_gt_of_ne ne with c | c
    · rw [add_comm]; exact key l j hl hj c
    · exact key j l hj hl c
  · rintro ⟨j, l⟩ h _ c
    simp only [mem_sigma, mem_erase] at h
    exact h.2.1 (congrArg Sigma.fst c)
  · rintro ⟨j, l⟩ h
    simp only [mem_sigma, mem_erase] at h ⊢
    exact ⟨h.2.2, h.2.1.symm, h.1⟩
  · intro x _; rfl

lemma homotopy (b : Mon) :
    bock k (homMon k b) + hom k (bockMon k b) =
      Finsupp.single b 1 - (if b = (0, ∅) then Finsupp.single b 1 else 0) := by
  obtain ⟨m, S⟩ := b
  by_cases H : (m.support ∪ S).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty, union_eq_empty] at H
    obtain ⟨h1, rfl⟩ := H
    rw [Finsupp.support_eq_empty] at h1
    subst h1
    simp [homMon, bockMon]
  have ne : (m, S) ≠ ((0 : ℕ →₀ ℕ), (∅ : Finset ℕ)) := by
    intro c
    rw [Prod.mk.injEq] at c
    rw [c.1, c.2] at H
    simp at H
  rw [if_neg ne, sub_zero]
  set i := (m.support ∪ S).min' H with hi
  have mem : i ∈ m.support ∪ S := min'_mem _ _
  have le : ∀ j ∈ m.support ∪ S, i ≤ j := fun j hj => min'_le _ _ hj
  have dS : hom k (bockMon k (m, S)) = ∑ j ∈ S, (-1 : k) ^ (S.filter (· < j)).card •
      homMon k (m + Finsupp.single j 1, S.erase j) := by
    rw [bockMon, map_sum]
    exact sum_congr rfl fun j _ => hom_single k _ _
  -- the pivot survives in every term of the boundary
  have supp : ∀ j ∈ S, ∀ x ∈ (m + Finsupp.single j 1).support ∪ S.erase j, i ≤ x := by
    intro j hj x hx
    rcases mem_union.1 hx with h | h
    · rcases mem_union.1 (Finsupp.support_add h) with h | h
      · exact le x (mem_union_left _ h)
      · have := Finsupp.support_single_subset h
        rw [mem_singleton] at this
        exact this ▸ le j (mem_union_right _ hj)
    · exact le x (mem_union_right _ (mem_of_mem_erase h))
  by_cases hS : i ∈ S
  · rw [homMon_eq k (m, S) i mem le, if_pos hS, map_zero, zero_add, dS,
      sum_eq_single_of_mem i hS]
    · have f0 : S.filter (· < i) = ∅ :=
        filter_eq_empty_iff.2 fun x hx => not_lt.2 (le x (mem_union_right _ hx))
      have mem' : i ∈ (m + Finsupp.single i 1).support ∪ S.erase i :=
        mem_union_left _ (by simp [Finsupp.mem_support_iff])
      rw [homMon_eq k _ i mem' (supp i hS), if_neg (notMem_erase i S), f0, card_empty,
        pow_zero, one_smul, add_tsub_cancel_right, insert_erase hS]
    · intro j hj ji
      have h' : i ∈ S.erase j := mem_erase.2 ⟨ji.symm, hS⟩
      rw [homMon_eq k _ i (mem_union_right _ h') (supp j hj), if_pos h', smul_zero]
  · have mi : m i ≠ 0 := by
      rcases mem_union.1 mem with h | h
      · exact Finsupp.mem_support_iff.1 h
      · exact absurd h hS
    have low : ∀ x ∈ S, i < x := fun x hx =>
      lt_of_le_of_ne (le x (mem_union_right _ hx)) (fun c => hS (c ▸ hx))
    have f0 : (insert i S).filter (· < i) = ∅ :=
      filter_eq_empty_iff.2 fun x hx => by
        rcases mem_insert.1 hx with rfl | h
        · exact lt_irrefl _
        · exact not_lt.2 (low x h).le
    have back : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 mi))
    rw [homMon_eq k (m, S) i mem le, if_neg hS, bock_single, one_smul, dS, bockMon]
    simp only
    rw [sum_insert hS, f0, card_empty, pow_zero, erase_insert hS, back, add_assoc,
      ← sum_add_distrib, sum_eq_zero, add_zero]
    intro j hj
    have ji : j ≠ i := (low j hj).ne'
    have mem' : i ∈ (m + Finsupp.single j 1).support ∪ S.erase j :=
      mem_union_left _ (by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]
        omega)
    have nm : i ∉ S.erase j := fun c => hS (mem_of_mem_erase c)
    rw [homMon_eq k _ i mem' (supp j hj), if_neg nm]
    have c1 : ((insert i S).filter (· < j)).card = (S.filter (· < j)).card + 1 := by
      rw [filter_insert, if_pos (low j hj), card_insert_of_notMem]
      exact fun c => hS (mem_filter.1 c).1
    have c2 : m - Finsupp.single i 1 + Finsupp.single j 1 =
        m + Finsupp.single j 1 - Finsupp.single i 1 := by
      rw [tsub_add_eq_add_tsub]
      exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 mi)
    rw [erase_insert_of_ne ji.symm, c1, c2, Finsupp.smul_single, smul_eq_mul, mul_one,
      pow_succ, ← Finsupp.single_add, Finsupp.single_eq_zero]
    ring

noncomputable def aug : (Mon →₀ k) →ₗ[k] (Mon →₀ k) :=
  Finsupp.linearCombination k (fun b => if b = (0, ∅) then Finsupp.single b 1 else 0)

lemma homotopy' (x : Mon →₀ k) : bock k (hom k x) + hom k (bock k x) = x - aug k x := by
  have : (bock k).comp (hom k) + (hom k).comp (bock k) = LinearMap.id - aug k := by
    refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
    have := homotopy k b
    simpa [aug, bock_single, hom_single, Finsupp.linearCombination_single] using this
  exact LinearMap.congr_fun this x

lemma deg_add (p : ℕ) (m : ℕ →₀ ℕ) (S : Finset ℕ) (j : ℕ) :
    deg p (m + Finsupp.single j 1, S) = deg p (m, S) + (2 * p ^ (j + 1) - 2) := by
  unfold deg
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_single_index (by simp)]
  simp only [one_mul]; omega

lemma deg_ins (p : ℕ) (m : ℕ →₀ ℕ) (S : Finset ℕ) (j : ℕ) (hj : j ∉ S) :
    deg p (m, insert j S) = deg p (m, S) + (2 * p ^ (j + 1) - 1) := by
  unfold deg
  rw [sum_insert hj]; dsimp only; omega

lemma wt (p j : ℕ) (hp : 2 ≤ p) : j + 2 ≤ 2 * p ^ (j + 1) - 2 := by
  have h1 : 2 ^ (j + 1) ≤ p ^ (j + 1) := Nat.pow_le_pow_left hp _
  have h2 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
  omega

lemma part_bock (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (x : Mon →₀ k) (hx : x ∈ part k p (n + 1)) :
    bock k x ∈ part k p n := by
  have : part k p (n + 1) ≤ (part k p n).comap (bock k) := by
    unfold part
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨⟨m, S⟩, h, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, bock_single, one_smul]
    refine sum_mem fun j hj => ?_
    refine Finsupp.single_mem_supported _ _ ?_
    change deg p (m + Finsupp.single j 1, S.erase j) = n
    change deg p (m, S) = n + 1 at h
    have e := deg_ins p m (S.erase j) j (notMem_erase j S)
    rw [insert_erase hj] at e
    dsimp only at e h
    have w := wt p j hp
    rw [deg_add]; omega
  exact this hx

lemma part_hom (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (x : Mon →₀ k) (hx : x ∈ part k p n) :
    hom k x ∈ part k p (n + 1) := by
  have : part k p n ≤ (part k p (n + 1)).comap (hom k) := by
    unfold part
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨⟨m, S⟩, h, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hom_single, one_smul]
    unfold homMon
    split_ifs with H hS
    · exact zero_mem _
    · refine Finsupp.single_mem_supported _ _ ?_
      set i := (m.support ∪ S).min' H with hi
      have mi : m i ≠ 0 := by
        rcases mem_union.1 (min'_mem _ H) with h | h
        · exact Finsupp.mem_support_iff.1 h
        · exact absurd h hS
      have back : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 mi))
      change deg p (m - Finsupp.single i 1, insert i S) = n + 1
      change deg p (m, S) = n at h
      have a := deg_add p (m - Finsupp.single i 1) S i
      rw [back] at a
      have w := wt p i hp
      rw [deg_ins p _ S i hS]; omega
    · exact zero_mem _
  exact this hx

lemma aug_zero (p n : ℕ) (hn : 1 ≤ n) (x : Mon →₀ k) (hx : x ∈ part k p n) : aug k x = 0 := by
  have : part k p n ≤ LinearMap.ker (aug k) := by
    unfold part
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨b, h, rfl⟩
    have : b ≠ (0, ∅) := by
      rintro rfl
      change deg p (0, ∅) = n at h
      simp [deg] at h
      omega
    simp [aug, Finsupp.linearCombination_single, this]
  exact this hx

lemma exact (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (hn : 1 ≤ n) (x : Mon →₀ k) (hx : x ∈ part k p n)
    (d0 : bock k x = 0) : ∃ y ∈ part k p (n + 1), bock k y = x := by
  refine ⟨hom k x, part_hom k p hp n x hx, ?_⟩
  have := homotopy' k x
  rwa [d0, map_zero, add_zero, aug_zero k p n hn x hx, sub_zero] at this

lemma part_one (p : ℕ) (hp : 2 ≤ p) (x : Mon →₀ k) (hx : x ∈ part k p 1) : x = 0 := by
  have none : {b : Mon | deg p b = 1} = ∅ := by
    ext ⟨m, S⟩
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    by_cases hS : S.Nonempty
    · obtain ⟨j, hj⟩ := hS
      have e := deg_ins p m (S.erase j) j (notMem_erase j S)
      rw [insert_erase hj] at e
      have := wt p j hp
      omega
    rw [not_nonempty_iff_eq_empty] at hS
    by_cases hm : m = 0
    · subst hm hS
      simp [deg] at h
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hm
    have back : m - Finsupp.single j 1 + Finsupp.single j 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))
    have a := deg_add p (m - Finsupp.single j 1) S j
    rw [back] at a
    have := wt p j hp
    omega
  unfold part at hx
  rw [none, Finsupp.supported_empty] at hx
  exact (Submodule.mem_bot k).1 hx

lemma fin (p : ℕ) (hp : 2 ≤ p) (n : ℕ) : {b : Mon | deg p b = n}.Finite := by
  apply Set.Finite.subset
    (((range (n + 1)).finsupp (fun _ => range (n + 1))) ×ˢ (range (n + 1)).powerset).finite_toSet
  rintro ⟨m, S⟩ h
  change deg p (m, S) = n at h
  have mb : ∀ j, m j ≠ 0 → j ≤ n ∧ m j ≤ n := by
    intro j hj
    have w := wt p j hp
    have : m j * (2 * p ^ (j + 1) - 2) ≤ m.sum fun i e => e * (2 * p ^ (i + 1) - 2) :=
      single_le_sum (f := fun i => m i * (2 * p ^ (i + 1) - 2)) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hj)
    have le : m j * (2 * p ^ (j + 1) - 2) ≤ n := by
      unfold deg at h; dsimp only at h; omega
    have a : 1 * (2 * p ^ (j + 1) - 2) ≤ m j * (2 * p ^ (j + 1) - 2) :=
      Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.2 hj)
    have b : m j * 1 ≤ m j * (2 * p ^ (j + 1) - 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [mem_coe, mem_product, mem_finsupp_iff, mem_powerset]
  refine ⟨⟨fun j hj => ?_, fun j _ => ?_⟩, fun j hj => ?_⟩
  · rw [mem_range]
    have := (mb j (Finsupp.mem_support_iff.1 hj)).1
    omega
  · rw [mem_range]
    by_cases c : m j = 0
    · change m j < n + 1; omega
    · have := (mb j c).2
      change m j < n + 1; omega
  · rw [mem_range]
    have e := deg_ins p m (S.erase j) j (notMem_erase j S)
    rw [insert_erase hj] at e
    dsimp only at e h
    have := wt p j hp
    omega

lemma dim (F : Type) [Field F] (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    Module.Finite F (part F p n) ∧
      Module.finrank F (part F p n) = Nat.card {b : Mon // deg p b = n} := by
  have : Finite {b : Mon | deg p b = n} := (fin p hp n).to_subtype
  have := Fintype.ofFinite {b : Mon | deg p b = n}
  have e : part F p n ≃ₗ[F] ({b : Mon | deg p b = n} →₀ F) := Finsupp.supportedEquivFinsupp _
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card]
  rfl

lemma ranks (F : Type) [Field F] (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    rk F p (n + 1) + rk F p n = Nat.card {b : Mon // deg p b = n + 1} := by
  have := (dim F p hp (n + 1)).1
  rw [← (dim F p hp (n + 1)).2]
  have RN := LinearMap.finrank_range_add_finrank_ker (K := F) (V := part F p (n + 1))
    (V₂ := Mon →₀ F) ((bock F).domRestrict (part F p (n + 1)))
  rw [LinearMap.range_domRestrict] at RN
  have K : LinearMap.ker ((bock F).domRestrict (part F p (n + 1))) =
      ((part F p (n + 1 + 1)).map (bock F)).comap (part F p (n + 1)).subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.mem_map]
    change bock F x = 0 ↔ ∃ y ∈ part F p (n + 1 + 1), bock F y = x
    constructor
    · exact exact F p hp (n + 1) (by omega) x hx
    · rintro ⟨y, _, rfl⟩
      have : bock F (bock F y) = 0 := by
        have h : (bock F).comp (bock F) = 0 := by
          refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
          simpa [bock_single] using sq F b
        exact LinearMap.congr_fun h y
      exact this
  have le : (part F p (n + 1 + 1)).map (bock F) ≤ part F p (n + 1) := by
    rintro _ ⟨y, hy, rfl⟩
    exact part_bock F p hp (n + 1) y hy
  rw [K, (Submodule.comapSubtypeEquivOfLe le).finrank_eq] at RN
  unfold rk
  omega

end P401743

theorem OMA.solution : type_of% @OMA.S_mo_401743.main := by
  intro p hp
  refine ⟨fun k _ => ⟨fun x => ?_, fun n => P401743.part_bock k p hp n,
    P401743.exact k p hp, P401743.part_one k p hp⟩, fun F _ => ⟨?_,
    fun n => (P401743.dim F p hp n).2, P401743.ranks F p hp⟩⟩
  · have h : (bock k).comp (bock k) = 0 := by
      refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
      simpa [P401743.bock_single] using P401743.sq k b
    exact LinearMap.congr_fun h x
  · have : (part F p 1).map (bock F) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨y, hy, rfl⟩
      rw [P401743.part_one F p hp y hy, map_zero]; exact zero_mem _
    unfold rk
    rw [zero_add, this, finrank_bot]
