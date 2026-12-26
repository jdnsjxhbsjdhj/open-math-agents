import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R3_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos241_erdos_241_variants_generalization_R3_H2_R1.H1 := by
  classical
  intro N r hr A hA no
  let P := fun s : ℕ => ∃ m : Multiset ℕ, m.card = r ∧ (∀ x ∈ m, x ∈ A) ∧ m.sum = s
  let S := (Icc 1 (r * N)).filter P
  let rep := fun s => if h : P s then h.choose else (0 : Multiset ℕ)
  have spec (s : ℕ) (hs : s ∈ S) :
      (rep s).card = r ∧ (∀ x ∈ rep s, x ∈ A) ∧ (rep s).sum = s := by
    have h := (mem_filter.mp hs).2
    simp only [rep, dif_pos h]
    exact h.choose_spec
  let orders := fun s => (rep s).toList.permutations.toFinset
  let tuple := fun f : Fin r → A => List.ofFn (fun i => (f i).val)
  have inj : Function.Injective tuple := by
    intro f g h
    have e := List.ofFn_injective h
    exact funext fun i => Subtype.ext (congrFun e i)
  change A.card ^ r ≤ r.factorial * S.card
  have count : (univ.image tuple).card = A.card ^ r := by
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [mul_comm, ← count]
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul S orders _ ?_)
  · intro l hl
    obtain ⟨f, _, rfl⟩ := mem_image.mp hl
    let m : Multiset ℕ := ↑(tuple f)
    have hm : m.card = r := by simp [m, tuple]
    have ha : ∀ x ∈ m, x ∈ A := by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
      exact (f i).property
    have lo := Multiset.card_nsmul_le_sum (s := m)
      (fun x hx => (mem_Icc.mp (hA (ha x hx))).1)
    have hi := m.sum_le_card_nsmul N (fun x hx => (mem_Icc.mp (hA (ha x hx))).2)
    simp only [hm, smul_eq_mul, mul_one] at lo hi
    have hs : m.sum ∈ S := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega, hi⟩, m, hm, ha, rfl⟩
    obtain ⟨hc, hb, he⟩ := spec _ hs
    refine mem_biUnion.mpr ⟨_, hs, List.mem_toFinset.mpr (List.mem_permutations.mpr ?_)⟩
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList]
    exact by_contra fun ne => no ⟨m, _, hm, hc, ha, hb, he.symm, ne⟩
  · intro s hs
    exact (List.toFinset_card_le _).trans (by
      simp [List.length_permutations, (spec s hs).1])
