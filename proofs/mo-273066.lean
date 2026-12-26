import OMAStatements.S_mo_273066

open OMA.S_mo_273066

universe u

private theorem invKer {I G : Type u} [Preorder I] [AddCommGroup G]
    (H : I → AddSubgroup G) (ha : ∀ {i j}, i ≤ j → H j ≤ H i) :
    (toInvLimQuot H ha).ker = ⨅ i, H i := by
  ext g
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_iInf]
  constructor
  · intro hg i
    apply (QuotientAddGroup.eq_zero_iff _).mp
    exact congrArg (fun s : InvLimQuot H ha => s.val i) hg
  · intro hg
    apply Subtype.ext
    funext i
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hg i)

private theorem dyadicMem (n : ℕ) (x : ℤ) :
    x ∈ dyadicSub n ↔ (2 : ℤ) ^ n ∣ x := by
  simp [dyadicSub, AddSubgroup.mem_zmultiples_iff, dvd_def, mul_comm, eq_comm]

private theorem dyadicAnti {n m : ℕ} (h : n ≤ m) :
    dyadicSub m ≤ dyadicSub n := by
  intro x hx
  exact (dyadicMem n x).mpr ((pow_dvd_pow (2 : ℤ) h).trans ((dyadicMem m x).mp hx))

private theorem dyadicZero : (⨅ n : ℕ, dyadicSub n) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [AddSubgroup.mem_bot]
  by_contra h
  have hd := (dyadicMem (x.natAbs + 1) x).mp
    ((AddSubgroup.mem_iInf.mp hx) (x.natAbs + 1))
  have habs := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow] at habs
  change 2 ^ (x.natAbs + 1) ∣ x.natAbs at habs
  have hp : x.natAbs < 2 ^ (x.natAbs + 1) :=
    (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
  exact (not_le_of_gt hp) (Nat.le_of_dvd (Int.natAbs_pos.mpr h) habs)

private theorem thirdStep (n : ℕ) :
    thirdElem (n + 1) = thirdElem n + (4 : ℤ) ^ n := by
  exact Finset.sum_range_succ _ _

private theorem thirdIdentity (n : ℕ) : 3 * thirdElem n + 1 = (4 : ℤ) ^ n := by
  induction n with
  | zero => simp [thirdElem]
  | succ n ih =>
    rw [thirdStep, pow_succ]
    linarith

private theorem fourMem {n m : ℕ} (h : n ≤ m) :
    (4 : ℤ) ^ m ∈ dyadicSub n := by
  apply dyadicAnti h
  apply (dyadicMem m _).mpr
  have hf : (4 : ℤ) = 2 * 2 := by norm_num
  rw [hf, mul_pow]
  exact dvd_mul_right _ _

private theorem thirdCompat {n m : ℕ} (h : n ≤ m) :
    (QuotientAddGroup.mk (thirdElem m) : ℤ ⧸ dyadicSub n) =
      QuotientAddGroup.mk (thirdElem n) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    change (QuotientAddGroup.mk' (dyadicSub n)) (thirdElem (m + 1)) = _
    change (QuotientAddGroup.mk' (dyadicSub n)) (thirdElem m) = _ at ih
    rw [thirdStep, map_add, ih]
    have hz : (QuotientAddGroup.mk' (dyadicSub n)) ((4 : ℤ) ^ m) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (fourMem hm)
    rw [hz, add_zero]

private theorem dyadicNotSurj : ¬ Function.Surjective (toInvLimQuot dyadicSub @dyadicAnti) := by
  intro hs
  let s : InvLimQuot dyadicSub @dyadicAnti :=
    ⟨fun n => QuotientAddGroup.mk (thirdElem n), fun h => thirdCompat h⟩
  obtain ⟨x, hx⟩ := hs s
  have hz : 3 * x + 1 ∈ (⨅ n : ℕ, dyadicSub n) := by
    apply AddSubgroup.mem_iInf.mpr
    intro n
    let q := QuotientAddGroup.mk' (dyadicSub n)
    have hn : q x = q (thirdElem n) :=
      congrArg (fun s : InvLimQuot dyadicSub @dyadicAnti => s.val n) hx
    have he : q (3 * x + 1) = q (3 * thirdElem n + 1) := by
      rw [show 3 * x = (3 : ℤ) • x by rfl,
        show 3 * thirdElem n = (3 : ℤ) • thirdElem n by rfl, map_add, map_add,
        map_zsmul, map_zsmul, hn]
    apply (QuotientAddGroup.eq_zero_iff _).mp
    exact he.trans (by rw [thirdIdentity]; exact (QuotientAddGroup.eq_zero_iff _).mpr (fourMem le_rfl))
  rw [dyadicZero, AddSubgroup.mem_bot] at hz
  omega

theorem OMA.solution : type_of% @OMA.S_mo_273066.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I _ G _ H ha
    refine ⟨invKer H ha, ?_⟩
    rw [← invKer H ha, AddMonoidHom.ker_eq_bot_iff]
  · refine ⟨@dyadicAnti, dyadicZero, @dyadicAnti, ?_, dyadicNotSurj⟩
    apply (AddMonoidHom.ker_eq_bot_iff _).mp
    rw [invKer, dyadicZero]
  · refine ⟨ℤ, inferInstance, fun _ => ⊤, fun _ => le_rfl, inferInstance, ?_⟩
    intro hi
    have he : (⨅ _ : ℕ, (⊤ : AddSubgroup ℤ)) = ⊥ := by
      rw [← invKer (fun _ : ℕ => (⊤ : AddSubgroup ℤ)) (fun _ => le_rfl)]
      exact (AddMonoidHom.ker_eq_bot_iff _).mpr hi
    have h : (1 : ℤ) ∈ (⨅ _ : ℕ, (⊤ : AddSubgroup ℤ)) := by simp
    simpa [he] using h
  · intro K _ α _ _ G _ μ hc _ _
    exact ⟨G, inferInstance, μ, AddEquiv.refl G, fun _ _ => rfl, hc⟩
