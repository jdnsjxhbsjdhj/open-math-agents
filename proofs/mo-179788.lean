import OMAStatements.S_mo_179788

open OMA.S_mo_179788 Equiv Equiv.Perm

namespace O263S

def s2 : Perm (Fin 5) := swap 0 1 * swap 3 4
def f5 : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4

theorem c3_mem : c3 ∈ A5 := by
  unfold A5 c3
  rw [mem_alternatingGroup, Perm.sign_mul, sign_swap (by decide), sign_swap (by decide)]
  rfl

theorem s2_mem : s2 ∈ A5 := by
  unfold A5 s2
  rw [mem_alternatingGroup, Perm.sign_mul, sign_swap (by decide), sign_swap (by decide)]
  rfl

theorem f5_mem : f5 ∈ A5 := by
  unfold A5 f5
  rw [mem_alternatingGroup, Perm.sign_mul, Perm.sign_mul, Perm.sign_mul, sign_swap (by decide),
    sign_swap (by decide), sign_swap (by decide), sign_swap (by decide)]
  rfl

theorem order_c3 : orderOf c3 = 3 :=
  orderOf_eq_prime (by unfold c3; decide) (by unfold c3; decide)

theorem memZ3 {h : Perm (Fin 5)} (hh : h ∈ Z3) : h = 1 ∨ h = c3 ∨ h = c3 ^ 2 := by
  unfold Z3 at hh
  rw [mem_zpowers_iff_mem_range_orderOf, order_c3] at hh
  simp only [Finset.mem_image, Finset.mem_range] at hh
  obtain ⟨a, ha, rfl⟩ := hh
  interval_cases a <;> simp

theorem Z3_le : Z3 ≤ A5 := by
  unfold Z3
  rw [Subgroup.zpowers_le]
  exact c3_mem

theorem card_A5 : Nat.card A5 = 60 := by
  unfold A5
  rw [nat_card_alternatingGroup]
  simp [Nat.factorial]

theorem fixall (z : Perm (Fin 5)) (h0 : z 0 = 0) (h1 : z 1 = 1) (h2 : z 2 = 2) (h3 : z 3 = 3)
    (h4 : z 4 = 4) : z = 1 := by
  ext x
  fin_cases x <;> simp [h0, h1, h2, h3, h4]

theorem even_fix (y : Perm (Fin 5)) (hy : y ∈ A5) (h2 : y 2 = 2) (h3 : y 3 = 3) (h4 : y 4 = 4) :
    y = 1 := by
  have key : ∀ m : Fin 5, m ≠ 2 → m ≠ 3 → m ≠ 4 → m = 0 ∨ m = 1 := by decide
  have n02 : y 0 ≠ 2 := fun h => absurd (y.injective (h.trans h2.symm)) (by decide)
  have n03 : y 0 ≠ 3 := fun h => absurd (y.injective (h.trans h3.symm)) (by decide)
  have n04 : y 0 ≠ 4 := fun h => absurd (y.injective (h.trans h4.symm)) (by decide)
  have n12 : y 1 ≠ 2 := fun h => absurd (y.injective (h.trans h2.symm)) (by decide)
  have n13 : y 1 ≠ 3 := fun h => absurd (y.injective (h.trans h3.symm)) (by decide)
  have n14 : y 1 ≠ 4 := fun h => absurd (y.injective (h.trans h4.symm)) (by decide)
  rcases key _ n02 n03 n04 with h0 | h0
  · have n10 : y 1 ≠ 0 := fun h => absurd (y.injective (h.trans h0.symm)) (by decide)
    have h1 : y 1 = 1 := by
      rcases key _ n12 n13 n14 with h | h
      · exact absurd h n10
      · exact h
    exact fixall y h0 h1 h2 h3 h4
  · have n11 : y 1 ≠ 1 := fun h => absurd (y.injective (h.trans h0.symm)) (by decide)
    have h1 : y 1 = 0 := by
      rcases key _ n12 n13 n14 with h | h
      · exact h
      · exact absurd h n11
    have hz : y * swap 0 1 = 1 := by
      apply fixall <;> simp [Perm.mul_apply, swap_apply_of_ne_of_ne, h0, h1, h2, h3, h4]
    have hy' : y = swap 0 1 := by
      have := mul_eq_one_iff_eq_inv.mp hz
      rw [this, swap_inv]
    unfold A5 at hy
    rw [mem_alternatingGroup, hy', sign_swap (by decide)] at hy
    exact absurd hy (by decide)

/-- The normal core of a subgroup has index dividing the factorial of its index. -/
theorem core_dvd {G : Type*} [Group G] [Finite G] (H : Subgroup G) : H.normalCore.index ∣ Nat.factorial H.index := by
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ H)).range

theorem Z3_fix {h : Perm (Fin 5)} (hh : h ∈ Z3) : h 3 = 3 ∧ h 4 = 4 := by
  rcases memZ3 hh with rfl | rfl | rfl <;> first | decide | (unfold c3; decide)

end O263S

open O263S

theorem OMA.solution : type_of% @OMA.S_mo_179788.main := by
  refine ⟨Z3_le, ?_, ?_, ?_⟩
  · -- index 20
    have h1 := (Z3.subgroupOf A5).card_mul_index
    have h2 : Nat.card (Z3.subgroupOf A5) = 3 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Z3_le).toEquiv]
      unfold Z3
      rw [Nat.card_zpowers, order_c3]
    rw [h2, card_A5] at h1
    omega
  · -- not maximal: the stabilizer of 4 in A5 lies strictly between
    refine ⟨MulAction.stabilizer (Perm (Fin 5)) (4 : Fin 5) ⊓ A5, ?_, ?_⟩
    · rw [SetLike.lt_iff_le_and_exists]
      refine ⟨?_, swap 0 1 * swap 2 3, Subgroup.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · unfold Z3
        rw [Subgroup.zpowers_le]
        refine Subgroup.mem_inf.2 ⟨?_, c3_mem⟩
        rw [MulAction.mem_stabilizer_iff, Perm.smul_def]
        unfold c3
        decide
      · rw [MulAction.mem_stabilizer_iff, Perm.smul_def]
        decide
      · unfold A5
        rw [mem_alternatingGroup, Perm.sign_mul, sign_swap (by decide), sign_swap (by decide)]
        rfl
      · intro h
        have := (Z3_fix h).1
        revert this
        decide
    · rw [SetLike.lt_iff_le_and_exists]
      refine ⟨inf_le_right, f5, f5_mem, ?_⟩
      intro h
      have := (Subgroup.mem_inf.1 h).1
      rw [MulAction.mem_stabilizer_iff, Perm.smul_def] at this
      revert this
      unfold f5
      decide
  · intro K hHK hKA hN
    -- elements of Z3 lie in K
    have c3K : c3 ∈ K := hHK (Subgroup.mem_zpowers c3)
    -- closure of K under conjugation by s2
    have sconj : ∀ k ∈ K, s2⁻¹ * k * s2 ∈ K := by
      intro k hk
      have hx : k * s2 * 1 ∈ {x | ∃ k ∈ K, ∃ h ∈ Z3, x = k * s2 * h} :=
        ⟨k, hk, 1, Z3.one_mem, rfl⟩
      rw [← hN s2 s2_mem] at hx
      obtain ⟨h, hh, k', hk', heq⟩ := hx
      have hk'eq : k' = s2⁻¹ * h⁻¹ * (k * s2) := by
        rw [show k' = (h * s2)⁻¹ * (h * s2 * k') by group, ← heq]
        group
      have e : s2⁻¹ * k * s2 = (s2⁻¹ * h * s2) * k' := by
        rw [hk'eq]
        group
      rw [e]
      refine K.mul_mem (hHK ?_) hk'
      rcases memZ3 hh with rfl | rfl | rfl
      · simp
      · have : s2⁻¹ * c3 * s2 = c3 ^ 2 := by unfold s2 c3; decide
        rw [this]
        exact Z3.pow_mem (Subgroup.mem_zpowers c3) 2
      · have : s2⁻¹ * c3 ^ 2 * s2 = c3 := by unfold s2 c3; decide
        rw [this]
        exact Subgroup.mem_zpowers c3
    by_cases hcase : ∃ k ∈ K, (k 3 = 0 ∨ k 3 = 1 ∨ k 3 = 2) ∨ (k 4 = 0 ∨ k 4 = 1 ∨ k 4 = 2)
    · right
      -- every point is reached from 0
      have reach : ∀ k ∈ K, ∀ j : Fin 5, (k j = 0 ∨ k j = 1 ∨ k j = 2) → ∃ k' ∈ K, k' 0 = j := by
        intro k hk j hj
        rcases hj with h | h | h
        · exact ⟨k⁻¹, K.inv_mem hk, by rw [Perm.inv_eq_iff_eq, h]⟩
        · refine ⟨k⁻¹ * c3, K.mul_mem (K.inv_mem hk) c3K, ?_⟩
          rw [Perm.mul_apply, Perm.inv_eq_iff_eq, h]
          unfold c3
          decide
        · refine ⟨k⁻¹ * (c3 * c3), K.mul_mem (K.inv_mem hk) (K.mul_mem c3K c3K), ?_⟩
          rw [Perm.mul_apply, Perm.inv_eq_iff_eq, h]
          unfold c3
          decide
      have hs012 : ∀ m : Fin 5, (m = 0 ∨ m = 1 ∨ m = 2) → (s2⁻¹ m = 0 ∨ s2⁻¹ m = 1 ∨ s2⁻¹ m = 2) := by
        unfold s2
        decide
      have hs3 : s2 3 = 4 := by unfold s2; decide
      have hs4 : s2 4 = 3 := by unfold s2; decide
      have r34 : (∃ k' ∈ K, k' 0 = 3) ∧ (∃ k' ∈ K, k' 0 = 4) := by
        obtain ⟨k, hk, h3 | h4⟩ := hcase
        · refine ⟨reach k hk 3 h3, reach _ (sconj k hk) 4 ?_⟩
          rw [Perm.mul_apply, Perm.mul_apply, hs4]
          exact hs012 _ h3
        · refine ⟨reach _ (sconj k hk) 3 ?_, reach k hk 4 h4⟩
          rw [Perm.mul_apply, Perm.mul_apply, hs3]
          exact hs012 _ h4
      have orbit0 : ∀ j : Fin 5, ∃ k ∈ K, k 0 = j := by
        intro j
        fin_cases j
        · exact ⟨1, K.one_mem, rfl⟩
        · exact ⟨c3, c3K, by unfold c3; decide⟩
        · exact ⟨c3 * c3, K.mul_mem c3K c3K, by unfold c3; decide⟩
        · exact r34.1
        · exact r34.2
      letI : MulAction.IsPretransitive K (Fin 5) := by
        refine ⟨fun x y => ?_⟩
        obtain ⟨kx, hkx, ex⟩ := orbit0 x
        obtain ⟨ky, hky, ey⟩ := orbit0 y
        refine ⟨⟨ky * kx⁻¹, K.mul_mem hky (K.inv_mem hkx)⟩, ?_⟩
        rw [Subgroup.smul_def, Perm.smul_def]
        show (ky * kx⁻¹) x = y
        rw [Perm.mul_apply, show kx⁻¹ x = 0 by rw [Perm.inv_eq_iff_eq, ex], ey]
      have h5 : 5 ∣ Nat.card K := by
        have := MulAction.index_stabilizer_of_transitive K (0 : Fin 5)
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
        have h := Subgroup.index_dvd_card (MulAction.stabilizer K (0 : Fin 5))
        rw [this] at h
        exact h
      have h3 : 3 ∣ Nat.card K := by
        rw [← order_c3]
        exact K.orderOf_dvd_natCard c3K
      set K' := K.subgroupOf A5 with hK'
      have hcardK' : Nat.card K' = Nat.card K :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKA).toEquiv
      have hmul := K'.card_mul_index
      rw [hcardK', card_A5] at hmul
      have h15 : 15 ∣ Nat.card K := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h5
      obtain ⟨m, hm⟩ := h15
      rw [hm] at hmul
      have hidx : K'.index * m = 4 := by nlinarith
      have hdvd24 : K'.normalCore.index ∣ 24 := by
        have hc := core_dvd K'
        have hle : K'.index ≤ 4 := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · rw [h0] at hidx; omega
          · nlinarith
        have hpos : 0 < K'.index := by
          rcases Nat.eq_zero_or_pos K'.index with h0 | h0
          · rw [h0] at hidx; omega
          · exact h0
        have : Nat.factorial K'.index ∣ 24 := by
          interval_cases (K'.index) <;> decide
        exact hc.trans this
      have hnorm : K'.normalCore.Normal := Subgroup.normalCore_normal K'
      haveI : IsSimpleGroup A5 := by unfold A5; infer_instance
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hb | ht
      · rw [hb, Subgroup.index_bot, card_A5] at hdvd24
        norm_num at hdvd24
      · have htop : K' = ⊤ := top_le_iff.mp (ht ▸ Subgroup.normalCore_le K')
        exact le_antisymm hKA (Subgroup.subgroupOf_eq_top.mp htop)
    · left
      push Not at hcase
      have pres : ∀ k ∈ K, (k 3 = 3 ∨ k 3 = 4) ∧ (k 4 = 3 ∨ k 4 = 4) := by
        intro k hk
        obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ := hcase k hk
        have key : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → m ≠ 2 → m = 3 ∨ m = 4 := by decide
        exact ⟨key _ a0 a1 a2, key _ b0 b1 b2⟩
      refine le_antisymm (fun k hk => ?_) hHK
      have hx : 1 * f5 * k ∈ {x | ∃ h ∈ Z3, ∃ k ∈ K, x = h * f5 * k} :=
        ⟨1, Z3.one_mem, k, hk, rfl⟩
      rw [hN f5 f5_mem] at hx
      obtain ⟨k', hk', h, hh, heq⟩ := hx
      set y := k * h⁻¹ with hy
      have hyK : y ∈ K := K.mul_mem hk (hHK (Z3.inv_mem hh))
      have hk'eq : k' = f5 * y * f5⁻¹ := by
        rw [show k' = (k' * f5 * h) * h⁻¹ * f5⁻¹ by group, ← heq, hy]
        group
      have hf3 : f5⁻¹ 3 = 2 := by unfold f5; decide
      have hf4 : f5⁻¹ 4 = 3 := by unfold f5; decide
      have hback : ∀ m : Fin 5, (f5 m = 3 ∨ f5 m = 4) → (m = 2 ∨ m = 3) := by unfold f5; decide
      have p3 := (pres k' hk').1
      have p4 := (pres k' hk').2
      rw [hk'eq, Perm.mul_apply, Perm.mul_apply, hf3] at p3
      rw [hk'eq, Perm.mul_apply, Perm.mul_apply, hf4] at p4
      have y2 := hback _ p3
      have y3 := hback _ p4
      have yp := pres y hyK
      have hy3 : y 3 = 3 := by
        rcases y3 with h | h
        · rcases yp.1 with h' | h'
          · exact h'
          · rw [h] at h'; exact absurd h' (by decide)
        · exact h
      have hy4 : y 4 = 4 := by
        rcases yp.2 with h' | h'
        · exact absurd (y.injective (h'.trans hy3.symm)) (by decide)
        · exact h'
      have hy2 : y 2 = 2 := by
        rcases y2 with h' | h'
        · exact h'
        · exact absurd (y.injective (h'.trans hy3.symm)) (by decide)
      have y1 : y = 1 := even_fix y (hKA hyK) hy2 hy3 hy4
      have : k = h := by
        have := congrArg (· * h) y1
        simp only [hy, inv_mul_cancel_right, one_mul] at this
        exact this
      rw [this]
      exact hh
