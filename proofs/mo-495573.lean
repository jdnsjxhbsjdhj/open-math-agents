import OMAStatements.S_mo_495573
import Mathlib

namespace OMA.P_mo_495573

open OMA.S_mo_495573

lemma leaves_pos (t : BinTree) : 1 ≤ t.leaves := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => simp [BinTree.leaves]; omega

lemma mem_trees_iff (n : ℕ) (t : BinTree) : t ∈ trees n ↔ t.leaves = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    match n with
    | 0 => simp [trees]; have := leaves_pos t; omega
    | 1 =>
      cases t with
      | leaf => simp [trees, BinTree.leaves]
      | node l r =>
        simp [trees, BinTree.leaves]
        have := leaves_pos l; have := leaves_pos r; omega
    | m + 2 =>
      rw [trees]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, l, hl, r, hr, rfl⟩
        have hi := i.isLt
        have hli := (ih (i.val + 1) (by omega) l).mp hl
        have hri := (ih (m + 1 - i.val) (by omega) r).mp hr
        simp [BinTree.leaves, hli, hri]; omega
      · intro ht
        cases t with
        | leaf => simp [BinTree.leaves] at ht
        | node l r =>
          simp only [BinTree.leaves] at ht
          have hlp := leaves_pos l
          have hrp := leaves_pos r
          refine ⟨⟨l.leaves - 1, by omega⟩, l, ?_, r, ?_, rfl⟩
          · exact (ih (l.leaves - 1 + 1) (by omega) l).mpr (by omega)
          · exact (ih (m + 1 - (l.leaves - 1)) (by omega) r).mpr (by omega)

lemma tamariNext_props (t u : BinTree) (h : u ∈ tamariNext t) :
    u.leaves = t.leaves ∧ u.leftWeight < t.leftWeight := by
  induction t generalizing u with
  | leaf => simp [tamariNext] at h
  | node l r ihl ihr =>
    simp only [tamariNext, Finset.mem_union, Finset.mem_image] at h
    rcases h with (hroot | ⟨l', hl', rfl⟩) | ⟨r', hr', rfl⟩
    · cases l with
      | leaf => simp at hroot
      | node a b =>
        simp only [Finset.mem_singleton] at hroot; subst hroot
        have ha := leaves_pos a; have hb := leaves_pos b; have hr := leaves_pos r
        constructor
        · simp [BinTree.leaves]; omega
        · simp only [BinTree.leftWeight, BinTree.leaves]
          omega
    · rcases ihl l' hl' with ⟨hll, hlw⟩
      constructor
      · simp [BinTree.leaves, hll]
      · simp only [BinTree.leftWeight, hll]; omega
    · rcases ihr r' hr' with ⟨hrl, hrw⟩
      constructor
      · simp [BinTree.leaves, hrl]
      · simp only [BinTree.leftWeight, hrl]; omega

lemma leftComb_leaves (n : ℕ) : (leftComb n).leaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leftComb, BinTree.leaves, ih]

lemma rightComb_leaves (n : ℕ) : (rightComb n).leaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rightComb, BinTree.leaves, ih]; omega

lemma tamariNext_rightComb (n : ℕ) : tamariNext (rightComb n) = ∅ := by
  induction n with
  | zero => simp [rightComb, tamariNext]
  | succ n ih => simp [rightComb, tamariNext, ih]

lemma trees_1 : trees 1 = {.leaf} := by rw [trees]

lemma trees_2 : trees 2 = {.node .leaf .leaf} := by
  rw [trees]; simp [Fin.sum_univ_one, trees_1]

lemma trees_3 : trees 3 =
    {.node .leaf (.node .leaf .leaf), .node (.node .leaf .leaf) .leaf} := by
  rw [trees]
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, l, hl, r, hr, rfl⟩
    fin_cases i <;> simp [trees_1, trees_2] at hl hr <;> simp [hl, hr]
  · rintro (rfl | rfl)
    · exact ⟨0, .leaf, by simp [trees_1], .node .leaf .leaf, by simp [trees_2], rfl⟩
    · exact ⟨1, .node .leaf .leaf, by simp [trees_2], .leaf, by simp [trees_1], rfl⟩

lemma trees_4 : trees 4 =
    {.node .leaf (.node .leaf (.node .leaf .leaf)),
     .node .leaf (.node (.node .leaf .leaf) .leaf),
     .node (.node .leaf .leaf) (.node .leaf .leaf),
     .node (.node .leaf (.node .leaf .leaf)) .leaf,
     .node (.node (.node .leaf .leaf) .leaf) .leaf} := by
  rw [trees]
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, l, hl, r, hr, rfl⟩
    fin_cases i <;> simp [trees_1, trees_2, trees_3] at hl hr <;>
      (rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> simp)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, _, by simp [trees_1], _, by simp [trees_3], rfl⟩
    · exact ⟨0, _, by simp [trees_1], _, by simp [trees_3], rfl⟩
    · exact ⟨1, _, by simp [trees_2], _, by simp [trees_2], rfl⟩
    · exact ⟨2, _, by simp [trees_3], _, by simp [trees_1], rfl⟩
    · exact ⟨2, _, by simp [trees_3], _, by simp [trees_1], rfl⟩

lemma trees_5 : trees 5 =
    {.node .leaf (.node .leaf (.node .leaf (.node .leaf .leaf))),
     .node .leaf (.node .leaf (.node (.node .leaf .leaf) .leaf)),
     .node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf)),
     .node .leaf (.node (.node .leaf (.node .leaf .leaf)) .leaf),
     .node .leaf (.node (.node (.node .leaf .leaf) .leaf) .leaf),
     .node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf)),
     .node (.node .leaf .leaf) (.node (.node .leaf .leaf) .leaf),
     .node (.node .leaf (.node .leaf .leaf)) (.node .leaf .leaf),
     .node (.node (.node .leaf .leaf) .leaf) (.node .leaf .leaf),
     .node (.node .leaf (.node .leaf (.node .leaf .leaf))) .leaf,
     .node (.node .leaf (.node (.node .leaf .leaf) .leaf)) .leaf,
     .node (.node (.node .leaf .leaf) (.node .leaf .leaf)) .leaf,
     .node (.node (.node .leaf (.node .leaf .leaf)) .leaf) .leaf,
     .node (.node (.node (.node .leaf .leaf) .leaf) .leaf) .leaf} := by
  rw [trees]
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, l, hl, r, hr, rfl⟩
    fin_cases i
    · change l ∈ trees 1 at hl; change r ∈ trees 4 at hr
      simp only [trees_1, trees_4, Finset.mem_singleton, Finset.mem_insert] at hl hr
      subst hl; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp
    · change l ∈ trees 2 at hl; change r ∈ trees 3 at hr
      simp only [trees_2, trees_3, Finset.mem_singleton, Finset.mem_insert] at hl hr
      subst hl; rcases hr with rfl | rfl <;> simp
    · change l ∈ trees 3 at hl; change r ∈ trees 2 at hr
      simp only [trees_3, trees_2, Finset.mem_singleton, Finset.mem_insert] at hl hr
      subst hr; rcases hl with rfl | rfl <;> simp
    · change l ∈ trees 4 at hl; change r ∈ trees 1 at hr
      simp only [trees_4, trees_1, Finset.mem_singleton, Finset.mem_insert] at hl hr
      subst hr; rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, _, by simp [trees_1], _, by simp [trees_4], rfl⟩
    · exact ⟨0, _, by simp [trees_1], _, by simp [trees_4], rfl⟩
    · exact ⟨0, _, by simp [trees_1], _, by simp [trees_4], rfl⟩
    · exact ⟨0, _, by simp [trees_1], _, by simp [trees_4], rfl⟩
    · exact ⟨0, _, by simp [trees_1], _, by simp [trees_4], rfl⟩
    · exact ⟨1, _, by simp [trees_2], _, by simp [trees_3], rfl⟩
    · exact ⟨1, _, by simp [trees_2], _, by simp [trees_3], rfl⟩
    · exact ⟨2, _, by simp [trees_3], _, by simp [trees_2], rfl⟩
    · exact ⟨2, _, by simp [trees_3], _, by simp [trees_2], rfl⟩
    · exact ⟨3, _, by simp [trees_4], _, by simp [trees_1], rfl⟩
    · exact ⟨3, _, by simp [trees_4], _, by simp [trees_1], rfl⟩
    · exact ⟨3, _, by simp [trees_4], _, by simp [trees_1], rfl⟩
    · exact ⟨3, _, by simp [trees_4], _, by simp [trees_1], rfl⟩
    · exact ⟨3, _, by simp [trees_4], _, by simp [trees_1], rfl⟩

end OMA.P_mo_495573

open OMA.P_mo_495573 OMA.S_mo_495573 in
theorem OMA.solution : type_of% @OMA.S_mo_495573.main := by
  intro n t u
  refine ⟨mem_trees_iff n t, tamariNext_props t u,
    fun h => lt_irrefl _ (tamariNext_props t t h).2,
    by rw [trees_2]; decide, by rw [trees_3]; decide,
    by rw [trees_4]; decide, by rw [trees_5]; decide,
    ⟨by unfold associaEdges; rw [trees_4]; decide,
     by unfold associaEdges; rw [trees_5]; decide⟩,
    by unfold associaDeg; rw [trees_4]; decide,
    by unfold associaDeg; rw [trees_5]; decide,
    by norm_num,
    ⟨leftComb_leaves n, rightComb_leaves n, tamariNext_rightComb n⟩⟩
