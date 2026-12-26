import OMAStatements.S_mo_325181

open OMA.S_mo_325181

namespace OMA.P325181

open Classical

variable {A : Type} [AddCommGroup A]

/-! ### The full simplex -/

/-- The coboundary without a condition on the simplices. -/
noncomputable def dd {N : ℕ} (f : Finset (Fin N) → A) (s : Finset (Fin N)) : A := ∑ i ∈ s, sg i s • f (s.erase i)

theorem d_mem {N : ℕ} {K : Set (Finset (Fin N))} {s : Finset (Fin N)} (h : s ∈ K) (f : Finset (Fin N) → A) :
    d K A f s = dd f s := if_pos h

theorem d_not_mem {N : ℕ} {K : Set (Finset (Fin N))} {s : Finset (Fin N)} (h : s ∉ K) (f : Finset (Fin N) → A) :
    d K A f s = 0 := if_neg h

theorem sg_erase_gt {N : ℕ} {i j : Fin N} (h : i < j) (s : Finset (Fin N)) : sg i (s.erase j) = sg i s := by
  unfold sg
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨(h2.trans h).ne, h1⟩, h2⟩

theorem sg_erase_lt {N : ℕ} {i j : Fin N} (h : i < j) {s : Finset (Fin N)} (hi : i ∈ s) :
    sg j (s.erase i) = -sg j s := by
  have h1 : (s.erase i).filter (· < j) = (s.filter (· < j)).erase i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have h2 : i ∈ s.filter (· < j) := Finset.mem_filter.2 ⟨hi, h⟩
  have h3 := Finset.card_erase_add_one h2
  unfold sg
  rw [h1, ← h3, pow_succ]
  ring

theorem sg_pair_lt {N : ℕ} {s : Finset (Fin N)} {i j : Fin N} (hi : i ∈ s) (h : i < j) :
    sg i s * sg j (s.erase i) + sg j s * sg i (s.erase j) = 0 := by
  rw [sg_erase_gt h, sg_erase_lt h hi]; ring

theorem sg_pair {N : ℕ} {s : Finset (Fin N)} {i j : Fin N} (hi : i ∈ s) (hj : j ∈ s) (h : i ≠ j) :
    sg i s * sg j (s.erase i) + sg j s * sg i (s.erase j) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact sg_pair_lt hi h
  · rw [add_comm]; exact sg_pair_lt hj h

theorem dd_dd {N : ℕ} (f : Finset (Fin N) → A) (s : Finset (Fin N)) : dd (dd f) s = 0 := by
  unfold dd
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at h
    obtain ⟨hi, hji, hj⟩ := h
    simp only
    rw [Finset.erase_right_comm (a := j) (b := i), ← add_smul, sg_pair hi hj hji.symm, zero_smul]
  · rintro ⟨i, j⟩ h - he
    simp only [Finset.mem_sigma, Finset.mem_erase] at h
    simp only [Sigma.mk.injEq] at he
    exact h.2.1 he.1
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at h ⊢
    exact ⟨h.2.2, h.2.1.symm, h.1⟩
  · rintro ⟨i, j⟩ h
    rfl

/-- The cone with vertex `0`. -/
noncomputable def hh {N : ℕ} (f : Finset (Fin (N + 1)) → A) (s : Finset (Fin (N + 1))) : A :=
  if (0 : Fin (N + 1)) ∈ s then 0 else f (insert 0 s)

theorem sg_zero {N : ℕ} (s : Finset (Fin (N + 1))) : sg (0 : Fin (N + 1)) s = 1 := by
  unfold sg
  rw [Finset.filter_eq_empty_iff.2 (fun k _ => Fin.not_lt_zero k)]
  simp

theorem sg_insert {N : ℕ} {s : Finset (Fin (N + 1))} (h0 : (0 : Fin (N + 1)) ∉ s) {i : Fin (N + 1)} (hi : i ∈ s) :
    sg i (insert 0 s) = -sg i s := by
  have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
  have h := sg_erase_lt (Fin.pos_iff_ne_zero.2 hi0) (Finset.mem_insert_self (0 : Fin (N + 1)) s)
  rw [Finset.erase_insert h0] at h
  rw [h, neg_neg]

theorem homotopy {N : ℕ} (f : Finset (Fin (N + 1)) → A) (s : Finset (Fin (N + 1))) :
    dd (hh f) s + hh (dd f) s = f s := by
  by_cases h0 : (0 : Fin (N + 1)) ∈ s
  · have h1 : hh (dd f) s = 0 := if_pos h0
    rw [h1, add_zero]
    unfold dd
    rw [Finset.sum_eq_single 0]
    · rw [sg_zero, one_smul]
      unfold hh
      rw [if_neg (Finset.notMem_erase _ _), Finset.insert_erase h0]
    · intro i _ hi0
      have h2 : hh f (s.erase i) = 0 := if_pos (Finset.mem_erase.2 ⟨hi0.symm, h0⟩)
      rw [h2, smul_zero]
    · intro h; exact absurd h0 h
  · have h1 : hh (dd f) s = dd f (insert 0 s) := if_neg h0
    rw [h1]
    unfold dd
    rw [Finset.sum_insert h0, sg_zero, one_smul, Finset.erase_insert h0, add_left_comm, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero, add_zero]
    intro i hi
    have hi0 : (0 : Fin (N + 1)) ≠ i := fun h => h0 (h ▸ hi)
    have h2 : hh f (s.erase i) = f (insert 0 (s.erase i)) := if_neg fun h => h0 (Finset.mem_of_mem_erase h)
    rw [h2, sg_insert h0 hi, Finset.erase_insert_of_ne hi0, neg_smul, add_neg_cancel]

/-! ### Complexes which contain all faces without the vertex 0 -/

section General

variable {N : ℕ} {K : Set (Finset (Fin (N + 1)))} (hK1 : ∀ s ∈ K, s.Nonempty)
  (hK2 : ∀ s : Finset (Fin (N + 1)), s.Nonempty → (0 : Fin (N + 1)) ∉ s → s ∈ K)

include hK1 hK2

theorem exact_of {k : ℕ} (hk : 1 ≤ k) {f : Finset (Fin (N + 1)) → A} (hf : f ∈ Z K A k)
    (hf2 : ∀ s, s.Nonempty → s ∉ K → dd f s = 0) : f ∈ (Coch K A k).map (d K A) := by
  obtain ⟨hf1, hf3⟩ := AddSubgroup.mem_inf.1 hf
  have hdd : ∀ s : Finset (Fin (N + 1)), s.Nonempty → dd f s = 0 := by
    intro s hs
    by_cases h : s ∈ K
    · rw [← d_mem h, AddMonoidHom.mem_ker.1 hf3]; rfl
    · exact hf2 s hs h
  refine AddSubgroup.mem_map.2 ⟨hh f, ?_, ?_⟩
  · intro s hs
    unfold hh
    split_ifs with h0
    · rfl
    · refine hf1 _ fun h => hs ?_
      have h1 := h.2
      rw [Finset.card_insert_of_notMem h0] at h1
      have h2 : s.card = k := by omega
      exact ⟨hK2 s (Finset.card_pos.1 (by omega)) h0, h2⟩
  · funext s
    by_cases h : s ∈ K
    · rw [d_mem h]
      have h1 := homotopy f s
      have h2 : hh (dd f) s = 0 := by
        unfold hh
        split_ifs
        · rfl
        · exact hdd _ (Finset.insert_nonempty _ _)
      rw [h2, add_zero] at h1
      exact h1
    · rw [d_not_mem h]
      exact (hf1 s fun h2 => h h2.1).symm

theorem subsingleton_of {k : ℕ} (h : ∀ f ∈ Z K A k, f ∈ (Coch K A k).map (d K A)) : Subsingleton (Coh K A k) := by
  refine ⟨fun x y => ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b => exact QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 (h _ (-a + b).2))

theorem equiv_of {k : ℕ} (φ : (Finset (Fin (N + 1)) → A) →+ A)
    (h1 : ∀ f ∈ Z K A k, (φ f = 0 ↔ f ∈ (Coch K A k).map (d K A))) (h2 : ∀ a, ∃ f ∈ Z K A k, φ f = a) :
    Nonempty (Coh K A k ≃+ A) := by
  let ψ : Z K A k →+ A := φ.comp (Z K A k).subtype
  have hker : ((Coch K A k).map (d K A)).addSubgroupOf (Z K A k) = ψ.ker := by
    ext f
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    exact (h1 f.1 f.2).symm
  have hsurj : Function.Surjective ψ := by
    intro a
    obtain ⟨f, hf, hfa⟩ := h2 a
    exact ⟨⟨f, hf⟩, hfa⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)⟩

/-- Degree zero. -/
theorem coh_zero (hK3 : ∀ s : Finset (Fin (N + 1)), s.card = 1 ∨ s.card = 2 → s ∈ K) : Nonempty (Coh K A 0 ≃+ A) := by
  refine equiv_of hK1 hK2 (Pi.evalAddMonoidHom (fun _ => A) ({0} : Finset (Fin (N + 1)))) ?_ ?_
  · intro f hf
    obtain ⟨hf1, hf3⟩ := AddSubgroup.mem_inf.1 hf
    have hf0 : f ∅ = 0 := hf1 _ (by simp)
    constructor
    · intro h0
      have h0' : f {0} = 0 := h0
      have hz : f = 0 := by
        funext s
        by_cases hs : s ∈ K ∧ s.card = 0 + 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hs.2
          by_cases hi : i = 0
          · rw [hi]; exact h0'
          · have h1 := homotopy f {i}
            have h2 : (0 : Fin (N + 1)) ∉ ({i} : Finset (Fin (N + 1))) := by
              rw [Finset.mem_singleton]; exact fun h => hi h.symm
            have h3 : hh (dd f) {i} = 0 := by
              unfold hh
              rw [if_neg h2, ← d_mem (hK3 _ (Or.inr (Finset.card_pair (Ne.symm hi)))), AddMonoidHom.mem_ker.1 hf3]
              rfl
            have h4 : dd (hh f) {i} = 0 := by
              unfold dd
              rw [Finset.sum_singleton, Finset.erase_singleton]
              unfold hh
              rw [if_neg (Finset.notMem_empty _)]
              show sg i {i} • f {0} = 0
              rw [h0', smul_zero]
            rw [h3, h4, add_zero] at h1
            exact h1.symm
        · exact hf1 s hs
      rw [hz]; exact AddSubgroup.zero_mem _
    · intro h
      obtain ⟨g, hg, rfl⟩ := AddSubgroup.mem_map.1 h
      have hg0 : g = 0 := by
        funext s
        refine hg s fun h => ?_
        have := Finset.card_pos.2 (hK1 s h.1)
        omega
      rw [hg0, map_zero]; rfl
  · intro a
    let e : Finset (Fin (N + 1)) → A := fun s => if s = ∅ then a else 0
    have he1 : ∀ s : Finset (Fin (N + 1)), s.card ≠ 1 → dd e s = 0 := by
      intro s hs
      unfold dd
      refine Finset.sum_eq_zero fun i hi => ?_
      have h1 : s.erase i ≠ ∅ := by
        intro h
        have h2 := Finset.card_erase_add_one hi
        rw [h, Finset.card_empty] at h2
        omega
      rw [show e (s.erase i) = 0 from if_neg h1, smul_zero]
    refine ⟨dd e, AddSubgroup.mem_inf.2 ⟨fun s hs => he1 s fun h => hs ⟨hK3 s (Or.inl h), h⟩, ?_⟩, ?_⟩
    · rw [AddMonoidHom.mem_ker]
      funext s
      by_cases h : s ∈ K
      · rw [d_mem h, dd_dd]; rfl
      · rw [d_not_mem h]; rfl
    · show dd e {0} = a
      unfold dd
      rw [Finset.sum_singleton, sg_zero, one_smul, Finset.erase_singleton]
      exact if_pos rfl

end General

/-! ### Balls and spheres -/

theorem ball_pos (m k : ℕ) (hk : 1 ≤ k) : Subsingleton (Coh (ball m) A k) :=
  subsingleton_of (fun _ h => h) (fun _ h _ => h) fun _ hf =>
    exact_of (fun _ h => h) (fun _ h _ => h) hk hf fun _ h h' => absurd h h'

theorem ball_zero (m : ℕ) : Nonempty (Coh (ball m) A 0 ≃+ A) :=
  coh_zero (fun _ h => h) (fun _ h _ => h) fun s h => Finset.card_pos.1 (by omega)

theorem sph1 (m : ℕ) : ∀ s ∈ sphere m, s.Nonempty := fun _ h => h.1

theorem sph2 (m : ℕ) : ∀ s : Finset (Fin (m + 2)), s.Nonempty → (0 : Fin (m + 2)) ∉ s → s ∈ sphere m :=
  fun _ h h0 => ⟨h, fun hu => h0 (hu ▸ Finset.mem_univ _)⟩

theorem sph_not {m : ℕ} {s : Finset (Fin (m + 2))} (h : s.Nonempty) (hs : s ∉ sphere m) : s = Finset.univ := by
  by_contra hu
  exact hs ⟨h, hu⟩

theorem card_u (m : ℕ) : (Finset.univ : Finset (Fin (m + 2))).card = m + 2 := by simp

theorem card_ue {m : ℕ} (i : Fin (m + 2)) : ((Finset.univ : Finset (Fin (m + 2))).erase i).card = m + 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), card_u]; rfl

theorem sphere_zero (m : ℕ) (hm : 1 ≤ m) : Nonempty (Coh (sphere m) A 0 ≃+ A) := by
  refine coh_zero (sph1 m) (sph2 m) fun s h => ⟨Finset.card_pos.1 (by omega), fun hu => ?_⟩
  rw [hu, card_u] at h
  omega

theorem sphere_mid (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≠ m) : Subsingleton (Coh (sphere m) A k) := by
  refine subsingleton_of (sph1 m) (sph2 m) fun f hf => exact_of (sph1 m) (sph2 m) hk hf fun s h h' => ?_
  rw [sph_not h h']
  unfold dd
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(AddSubgroup.mem_inf.1 hf).1 _ (fun h2 => hkm (by have := h2.2; rw [card_ue] at this; omega)), smul_zero]

/-- The boundary of the missing simplex. -/
noncomputable def top (m : ℕ) : (Finset (Fin (m + 2)) → A) →+ A where
  toFun f := dd f Finset.univ
  map_zero' := by unfold dd; simp
  map_add' f g := by unfold dd; simp [Finset.sum_add_distrib]

theorem sphere_top (m : ℕ) (hm : 1 ≤ m) : Nonempty (Coh (sphere m) A m ≃+ A) := by
  refine equiv_of (sph1 m) (sph2 m) (top m) ?_ ?_
  · intro f hf
    constructor
    · intro h
      refine exact_of (sph1 m) (sph2 m) hm hf fun s h1 h2 => ?_
      rw [sph_not h1 h2]; exact h
    · intro h
      obtain ⟨g, -, rfl⟩ := AddSubgroup.mem_map.1 h
      show dd (d (sphere m) A g) Finset.univ = 0
      rw [← dd_dd g Finset.univ]
      unfold dd
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (Finset.univ : Finset (Fin (m + 2))).erase i ∈ sphere m := by
        refine ⟨Finset.card_pos.1 (by rw [card_ue]; omega), fun hu => ?_⟩
        have h2 := card_ue i
        rw [hu, card_u] at h2
        omega
      rw [d_mem h1]; rfl
  · intro a
    let f : Finset (Fin (m + 2)) → A := fun s => if s = Finset.univ.erase 0 then a else 0
    refine ⟨f, AddSubgroup.mem_inf.2 ⟨fun s hs => if_neg fun h => hs ?_, ?_⟩, ?_⟩
    · subst h
      exact ⟨sph2 m _ (Finset.card_pos.1 (by rw [card_ue]; omega)) (Finset.notMem_erase _ _), card_ue 0⟩
    · rw [AddMonoidHom.mem_ker]
      funext s
      by_cases h : s ∈ sphere m
      · rw [d_mem h]
        unfold dd
        refine Finset.sum_eq_zero fun i hi => ?_
        have h1 : s.erase i ≠ Finset.univ.erase 0 := by
          intro he
          have h2 := Finset.card_erase_add_one hi
          rw [he, card_ue] at h2
          apply h.2
          rw [← Finset.card_eq_iff_eq_univ, ← h2, Fintype.card_fin]
        rw [show f (s.erase i) = 0 from if_neg h1, smul_zero]
      · rw [d_not_mem h]; rfl
    · show dd f Finset.univ = a
      unfold dd
      rw [Finset.sum_eq_single 0]
      · rw [sg_zero, one_smul]; exact if_pos rfl
      · intro i _ hi
        have h1 : (Finset.univ : Finset (Fin (m + 2))).erase i ≠ Finset.univ.erase 0 := by
          intro he
          have h2 : (0 : Fin (m + 2)) ∈ (Finset.univ : Finset (Fin (m + 2))).erase i :=
            Finset.mem_erase.2 ⟨Ne.symm hi, Finset.mem_univ _⟩
          rw [he] at h2
          exact Finset.notMem_erase _ _ h2
        rw [show f (Finset.univ.erase i) = 0 from if_neg h1, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

end OMA.P325181

open OMA.P325181

theorem OMA.solution : type_of% @OMA.S_mo_325181.main := by
  intro A _
  have hS : ∀ m n i : ℕ, 1 ≤ m → i ≤ n → ((i = n ∨ i + m = n) → Nonempty (Sect (sphere m) A n i ≃+ A)) ∧
      (i ≠ n → i + m ≠ n → Subsingleton (Sect (sphere m) A n i)) := by
    intro m n i hm hi
    refine ⟨?_, fun h1 h2 => sphere_mid m (n - i) (by omega) (by omega)⟩
    rintro (h | h)
    · have h1 : n - i = 0 := by omega
      show Nonempty (Coh (sphere m) A (n - i) ≃+ A)
      rw [h1]; exact sphere_zero m hm
    · have h1 : n - i = m := by omega
      show Nonempty (Coh (sphere m) A (n - i) ≃+ A)
      rw [h1]; exact sphere_top m hm
  refine ⟨?_, hS, ?_⟩
  · intro m n i hi
    refine ⟨fun h => ?_, fun h => ball_pos m (n - i) (by omega)⟩
    have h1 : n - i = 0 := by omega
    show Nonempty (Coh (ball m) A (n - i) ≃+ A)
    rw [h1]; exact ball_zero m
  · intro hA m n hm hn
    constructor
    · intro h
      by_contra hmn
      have h1 := (hS m n 0 hm (Nat.zero_le _)).2 (by omega) (by omega)
      exact not_subsingleton _ h1
    · intro h
      obtain ⟨e⟩ := (hS m n 0 hm (Nat.zero_le _)).1 (Or.inr (by omega))
      exact e.toEquiv.nontrivial
