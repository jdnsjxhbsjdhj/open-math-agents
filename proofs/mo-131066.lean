import OMAStatements.S_mo_131066
import Mathlib

open OMA.S_mo_131066

private lemma graphBall_mono_set {C : Type*} (adj : C → C → Prop) :
    ∀ (l : ℕ) {Y1 Y2 : Set C}, Y1 ⊆ Y2 → graphBall adj l Y1 ⊆ graphBall adj l Y2
  | 0, _, _, h => h
  | l + 1, _, _, h => by
    have ih := graphBall_mono_set adj l h
    rintro x (hx | ⟨a, ha, hadj⟩)
    · exact Or.inl (ih hx)
    · exact Or.inr ⟨a, ih ha, hadj⟩

private lemma graphBall_mono_step {C : Type*} (adj : C → C → Prop) {l1 l2 : ℕ}
    (hl : l1 ≤ l2) (Y : Set C) : graphBall adj l1 Y ⊆ graphBall adj l2 Y := by
  induction hl with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

private lemma graphBall_add {C : Type*} (adj : C → C → Prop) :
    ∀ (l1 l2 : ℕ) (Y : Set C),
      graphBall adj l1 (graphBall adj l2 Y) = graphBall adj (l1 + l2) Y
  | 0, l2, Y => by simp [graphBall]
  | l1 + 1, l2, Y => by
    have ih := graphBall_add adj l1 l2 Y
    simp only [Nat.succ_add, graphBall, ih]

private lemma graphBall_union {C : Type*} (adj : C → C → Prop) :
    ∀ (l : ℕ) (Y1 Y2 : Set C),
      graphBall adj l (Y1 ∪ Y2) = graphBall adj l Y1 ∪ graphBall adj l Y2
  | 0, _, _ => rfl
  | l + 1, Y1, Y2 => by
    have ih := graphBall_union adj l Y1 Y2
    ext x
    simp only [graphBall, ih, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ((h | h) | ⟨a, ha | ha, hadj⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr ⟨a, ha, hadj⟩)
      · exact Or.inr (Or.inr ⟨a, ha, hadj⟩)
    · rintro ((h | ⟨a, ha, hadj⟩) | (h | ⟨a, ha, hadj⟩))
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨a, Or.inl ha, hadj⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨a, Or.inr ha, hadj⟩

private lemma graphBall_empty {C : Type*} (adj : C → C → Prop) :
    ∀ l : ℕ, graphBall adj l ∅ = ∅
  | 0 => rfl
  | l + 1 => by
    ext x
    simp [graphBall, graphBall_empty adj l]

private lemma cellCl_idem {C : Type*} (le : C → C → Prop)
    (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c) (S : Set C) :
    cellCl le (cellCl le S) = cellCl le S := by
  ext a
  constructor
  · rintro ⟨b, ⟨c, hc, hbc⟩, hab⟩
    exact ⟨c, hc, htrans a b c hab hbc⟩
  · rintro ⟨c, hc, hac⟩
    exact ⟨a, ⟨c, hc, hac⟩, hrefl a⟩

theorem OMA.solution : type_of% @OMA.S_mo_131066.main := by
  intro C le adj hrefl htrans
  have h1 : ∀ (l : ℕ) (Y : Set C),
      combBall le adj 0 Y = cellCl le Y ∧
      Y ⊆ cellCl le Y ∧
      cellCl le Y ⊆ combBall le adj l Y ∧
      cellCl le (combBall le adj l Y) = combBall le adj l Y := by
    intro l Y
    refine ⟨rfl, fun a ha => ⟨a, ha, hrefl a⟩, ?_, cellCl_idem le hrefl htrans _⟩
    rintro a ⟨b, hb, hab⟩
    exact ⟨b, graphBall_mono_step adj (Nat.zero_le l) Y hb, hab⟩
  have h2 : ∀ (l1 l2 : ℕ) (Y1 Y2 : Set C),
      Y1 ⊆ Y2 → l1 ≤ l2 → combBall le adj l1 Y1 ⊆ combBall le adj l2 Y2 := by
    intro l1 l2 Y1 Y2 hY hl a ⟨b, hb, hab⟩
    exact ⟨b, graphBall_mono_step adj hl Y2 (graphBall_mono_set adj l1 hY hb), hab⟩
  have h3 : ∀ (l : ℕ) (Y1 Y2 : Set C),
      combBall le adj l (Y1 ∪ Y2) = combBall le adj l Y1 ∪ combBall le adj l Y2 ∧
      combBall le adj l ∅ = ∅ := by
    intro l Y1 Y2
    constructor
    · ext a
      simp only [combBall, graphBall_union, cellCl, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨b, hb1 | hb2, hab⟩
        · exact Or.inl ⟨b, hb1, hab⟩
        · exact Or.inr ⟨b, hb2, hab⟩
      · rintro (⟨b, hb1, hab⟩ | ⟨b, hb2, hab⟩)
        · exact ⟨b, Or.inl hb1, hab⟩
        · exact ⟨b, Or.inr hb2, hab⟩
    · ext a
      simp [combBall, graphBall_empty, cellCl]
  have h4 : ∀ (l1 l2 : ℕ) (Y : Set C),
      graphBall adj l1 (graphBall adj l2 Y) = graphBall adj (l1 + l2) Y :=
    fun l1 l2 Y => graphBall_add adj l1 l2 Y
  have h5 : ∀ [Fintype C] (Y : Set C),
      (∀ l : ℕ, graphBall adj l Y = graphBall adj (l + 1) Y →
        ∀ m : ℕ, l ≤ m → graphBall adj m Y = graphBall adj l Y ∧
          combBall le adj m Y = combBall le adj l Y) ∧
      ∃ l ≤ Fintype.card C, graphBall adj l Y = graphBall adj (l + 1) Y := by
    intro _ Y
    have hstab : ∀ l : ℕ, graphBall adj l Y = graphBall adj (l + 1) Y →
        ∀ m : ℕ, l ≤ m → graphBall adj m Y = graphBall adj l Y ∧
          combBall le adj m Y = combBall le adj l Y := by
      intro l heq m hm
      have hg : graphBall adj m Y = graphBall adj l Y := by
        induction hm with
        | refl => rfl
        | @step m' _ ih =>
          change graphBall adj m' Y ∪ { b : C | ∃ a ∈ graphBall adj m' Y, adj a b } = _
          rw [ih]
          exact heq.symm
      exact ⟨hg, by unfold combBall; rw [hg]⟩
    refine ⟨hstab, ?_⟩
    classical
    by_contra hnone
    push Not at hnone
    have hcard : ∀ k : ℕ, k ≤ Fintype.card C + 1 → k ≤ (graphBall adj k Y).toFinset.card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hss : graphBall adj k Y ⊂ graphBall adj (k + 1) Y :=
          Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, hnone k (by omega)⟩
        have hfs : (graphBall adj k Y).toFinset ⊂ (graphBall adj (k + 1) Y).toFinset := by
          rw [Set.toFinset_ssubset_toFinset]; exact hss
        have hlt := Finset.card_lt_card hfs
        have hprev := ih (by omega)
        omega
    have hbig := hcard (Fintype.card C + 1) le_rfl
    have hle := Finset.card_le_univ (graphBall adj (Fintype.card C + 1) Y).toFinset
    omega
  exact ⟨h1, h2, h3, h4, h5⟩
