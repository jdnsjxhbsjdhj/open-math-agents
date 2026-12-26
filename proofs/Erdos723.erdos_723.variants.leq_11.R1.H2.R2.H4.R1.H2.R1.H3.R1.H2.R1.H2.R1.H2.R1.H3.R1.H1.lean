import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Basic

/-!
Normalize the three-secant through support points 1 and 18. Point-pair uniqueness
restricts its third support point to six columns. Swaps of the corresponding
heavy rows, columns, and light-row blocks put that point at index 11.
-/

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Medium : Fin 37 → Rows := fun b => .inr (.inl b)

private def innerLayout (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def outerLayout (q : Fin 92) : Finset (Fin 6) :=
  (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
    List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset

private def shortRowPoint (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((innerLayout p).card + 2) p)[c.val]!

private def thirdPoint (k : Fin 6) : Fin 19 := ⟨11 + k.val, by omega⟩

private theorem thirdPoint_options :
    ∀ x : Fin 19, x ≠ 0 → x ≠ 17 → Disjoint (innerLayout 1) (innerLayout x) →
      Disjoint (innerLayout 18) (innerLayout x) → ∃ k, thirdPoint k = x := by
  decide +kernel

private theorem second_support (M : Rows → Points → Bool)
    (rowPair : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (pointPair : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (three : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (Medium b) (.inl p) = true).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1)
    (columns : ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) =
      innerLayout p)
    (first : ∀ p : Fin 19, M (Medium 0) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) :
    ∃ (b : Fin 37) (k : Fin 6), b ≠ 0 ∧
      ∀ p : Fin 19, M (Medium b) (.inl p) = decide (p = 1 ∨ p = thirdPoint k ∨ p = 18) := by
  have heavy_incidence (a : Fin 6) (p : Fin 19) :
      M (.inl a) (.inl p) = true ↔ a ∈ innerLayout p := by
    rw [← columns p]
    simp
  have distinct : (Sum.inl (1 : Fin 19) : Points) ≠ .inl 18 := by decide
  obtain ⟨row, ⟨atOne, atEnd⟩, _⟩ := pointPair (.inl 1) (.inl 18) distinct
  have isMedium : ∃ b : Fin 37, row = Medium b := by
    rcases row with a | (b | c)
    · have separate : Disjoint (innerLayout 1) (innerLayout 18) := by decide +kernel
      exact (Finset.disjoint_left.mp separate (heavy_incidence a 1 |>.mp atOne)
        (heavy_incidence a 18 |>.mp atEnd)).elim
    · exact ⟨b, rfl⟩
    · have equal := (Finset.card_le_one.mp (le_of_eq (one c))) (1 : Fin 19)
        (mem_filter.mpr ⟨mem_univ _, atOne⟩) (18 : Fin 19)
        (mem_filter.mpr ⟨mem_univ _, atEnd⟩)
      exact (distinct (congrArg Sum.inl equal)).elim
  obtain ⟨b, rfl⟩ := isMedium
  have bNonzero : b ≠ 0 := by
    rintro rfl
    rw [first 1] at atOne
    exact Bool.false_ne_true atOne
  let s := univ.filter fun p : Fin 19 => M (Medium b) (.inl p) = true
  have h1 : (1 : Fin 19) ∈ s := mem_filter.mpr ⟨mem_univ _, atOne⟩
  have h18 : (18 : Fin 19) ∈ s := mem_filter.mpr ⟨mem_univ _, atEnd⟩
  have small : ({1, 18} : Finset (Fin 19)).card < s.card := by
    rw [show s.card = 3 from three b]
    decide +kernel
  obtain ⟨x, hx, hxoutside⟩ := exists_mem_notMem_of_card_lt_card small
  have xNe1 : x ≠ 1 := fun h => hxoutside (by simp [h])
  have xNe18 : x ≠ 18 := fun h => hxoutside (by simp [h])
  have atX := (mem_filter.mp hx).2
  have support_eq : ({1, x, 18} : Finset (Fin 19)) = s := by
    apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact h1
      · exact hx
      · exact h18
    · rw [show s.card = 3 from three b]
      simp [Ne.symm xNe1, xNe18, show (1 : Fin 19) ≠ 18 by decide]
  have exclude_first (p : Fin 19) (hp : p ≠ 18) (hfirst : M (Medium 0) (.inl p) = true) :
      x ≠ p := by
    rintro rfl
    obtain ⟨_, _, unique⟩ := rowPair (Medium b) (Medium 0) (by simpa [Medium] using bNonzero)
    have endFirst : M (Medium 0) (.inl 18) = true := by simp [first]
    exact hp (Sum.inl.inj ((unique _ ⟨atX, hfirst⟩).trans (unique _ ⟨atEnd, endFirst⟩).symm))
  have compatible (p : Fin 19) (hxne : x ≠ p) (hp : M (Medium b) (.inl p) = true) :
      Disjoint (innerLayout p) (innerLayout x) := by
    apply disjoint_left.mpr
    intro a hap hax
    obtain ⟨_, _, unique⟩ := pointPair (.inl x) (.inl p) (fun h => hxne (Sum.inl.inj h))
    have collision : Medium b = (Sum.inl a : Rows) :=
      (unique _ ⟨atX, hp⟩).trans
        (unique _ ⟨(heavy_incidence a x).mpr hax, (heavy_incidence a p).mpr hap⟩).symm
    cases collision
  obtain ⟨k, hk⟩ := thirdPoint_options x
    (exclude_first 0 (by decide) (by simp [first]))
    (exclude_first 17 (by decide) (by simp [first]))
    (compatible 1 xNe1 atOne) (compatible 18 xNe18 atEnd)
  refine ⟨b, k, bNonzero, fun p => ?_⟩
  have member : M (Medium b) (.inl p) = true ↔ p = 1 ∨ p = thirdPoint k ∨ p = 18 := by
    calc
      M (Medium b) (.inl p) = true ↔ p ∈ s := by simp [s]
      _ ↔ _ := by rw [hk, ← support_eq]; simp
  cases hp : M (Medium b) (.inl p) <;> simp_all

-- The consecutive blocks contain, respectively, columns of the same incidence
-- profile and the light rows based at the same support point.
private def swapBlocks {n : Nat} [NeZero n] (left right width : Nat) : Equiv.Perm (Fin n) :=
  (List.range width).foldl (fun e j =>
    e.trans (Equiv.swap (Fin.ofNat n (left + j)) (Fin.ofNat n (right + j)))) (.refl _)

private def heavyPerm (k : Fin 6) : Equiv.Perm (Fin 6) :=
  swapBlocks 1 (1 + k.val / 2) 1

private def innerPerm (k : Fin 6) : Equiv.Perm (Fin 19) :=
  (swapBlocks 11 (11 + k.val % 2) 1).trans
    ((swapBlocks 3 (3 + 2 * (k.val / 2)) 2).trans
      (swapBlocks 11 (11 + 2 * (k.val / 2)) 2))

private def outerPerm (k : Fin 6) : Equiv.Perm (Fin 92) :=
  swapBlocks 7 (7 + 6 * (k.val / 2)) 6

private def shortPerm (k : Fin 6) : Equiv.Perm (Fin 68) :=
  (swapBlocks 44 (44 + 3 * (k.val % 2)) 3).trans
    ((swapBlocks 14 (14 + 8 * (k.val / 2)) 8).trans
      (swapBlocks 44 (44 + 6 * (k.val / 2)) 6))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem relabel_checks :
    ∀ k : Fin 6,
      (∀ a p, heavyPerm k a ∈ innerLayout (innerPerm k p) ↔ a ∈ innerLayout p) ∧
      (∀ a q, heavyPerm k a ∈ outerLayout (outerPerm k q) ↔ a ∈ outerLayout q) ∧
      (∀ c, shortRowPoint (shortPerm k c) = innerPerm k (shortRowPoint c)) ∧
      (∀ p, (innerPerm k p = 0 ∨ innerPerm k p = 17 ∨ innerPerm k p = 18) ↔
        (p = 0 ∨ p = 17 ∨ p = 18)) ∧
      (∀ q, (35 ≤ (outerPerm k q).val ∧ (outerPerm k q).val < 43) ↔
        (35 ≤ q.val ∧ q.val < 43)) ∧
      (∀ p, (innerPerm k p = 1 ∨ innerPerm k p = thirdPoint k ∨ innerPerm k p = 18) ↔
        (p = 1 ∨ p = 11 ∨ p = 18)) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro M rowPair pointPair three one columns first
  obtain ⟨b, k, bNonzero, h⟩ := second_support M rowPair pointPair three one columns first
  obtain ⟨hInner, hOuter, hShort, hFirst, hInterval, hSecond⟩ := relabel_checks k
  let σ : Equiv.Perm (Fin 37) := Equiv.swap 1 b
  have fixedZero : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm bNonzero)
  have mappedOne : σ 1 = b := Equiv.swap_apply_left _ _
  refine ⟨heavyPerm k, σ, shortPerm k, innerPerm k, outerPerm k, hInner, hOuter, hShort,
    fixedZero, hFirst, hInterval, ?_⟩
  intro p
  rw [mappedOne, h (innerPerm k p)]
  simp [hSecond p]
