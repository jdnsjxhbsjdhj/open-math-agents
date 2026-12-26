import OMAStatements.S_minimum_matchsticks_for_consecutive_squares

-- Credit: @ArcaneSgtPepper
-- Source: https://oeis.org/A294249
-- Thanks to @brownjasonlee for the projection method and suggestion to
-- wrap modulo 144. The upper bound is Benjamin Chaffin’s construction.
-- Each ordered pair in D records a line and the starting coordinate
-- of one unit stick on that line. Only the values for k = 1,...,47 matter.
-- Placing all starts at zero charges a line only for its longest side.
-- The lemmas below prove the construction and the passage from the
-- unbounded plane to the two finite estimates, without a box assumption.

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R2

open Finset OMA.S_minimum_matchsticks_for_consecutive_squares

/-- Endpoint activation cost on the periodic line. -/
def H1 : Prop :=
  let D := fun (x y : ℕ → ZMod 144) =>
    (Icc 1 47).biUnion fun k =>
      ({x k, x k + k} : Finset (ZMod 144)) ×ˢ
        ((range k).image fun i : ℕ => y k + i)
  ∀ x : ℕ → ZMod 144, x 47 = 0 → 448 ≤ (D x 0).card

/-- Only pairs with at most 42 extra sticks need be considered. -/
def H2 : Prop :=
  let D := fun (x y : ℕ → ZMod 144) =>
    (Icc 1 47).biUnion fun k =>
      ({x k, x k + k} : Finset (ZMod 144)) ×ˢ
        ((range k).image fun i : ℕ => y k + i)
  ∀ x y : ℕ → ZMod 144, x 47 = 0 → y 47 = 0 →
    (D x 0).card ≤ (D y 0).card → (D x 0).card ≤ 469 → (D y 0).card ≤ 490 →
    (D x y).card + (D y x).card ≤ (D x 0).card + (D y 0).card + 42 →
    939 ≤ (D x y).card + (D y x).card

-- At every abscissa, choose the longest segment. Translate the initial
-- interval of that length onto this segment. The first coordinate recovers
-- the translation, so the maps on different lines give one injection.
lemma projection (x y : ℕ → ZMod 144) :
    let D := fun (u v : ℕ → ZMod 144) =>
      (Icc 1 47).biUnion fun k =>
        ({u k, u k + k} : Finset (ZMod 144)) ×ˢ
          ((range k).image fun i : ℕ => v k + i)
    (D x 0).card ≤ (D x y).card := by
  intro D
  let S (u : ZMod 144) := (Icc (1 : ℕ) 47).filter fun k =>
    u ∈ ({x k, x k + k} : Finset (ZMod 144))
  let M (u : ZMod 144) := (S u).sup id
  let F (p : ZMod 144 × ZMod 144) := (p.1, y (M p.1) + p.2)
  refine card_le_card_of_injOn F ?_ ?_
  · rintro ⟨u,v⟩ hp
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hs : k ∈ S u := mem_filter.mpr ⟨hk,hu⟩
    have hm : M u ∈ S u := by
      simpa [M] using (sup_mem_of_nonempty (f := id) (show (S u).Nonempty from ⟨k,hs⟩))
    obtain ⟨hk',hu'⟩ := mem_filter.mp hm
    apply mem_biUnion.mpr
    refine ⟨M u,hk',mem_product.mpr ⟨hu',mem_image.mpr ⟨i,?_,?_⟩⟩⟩
    · exact mem_range.mpr ((mem_range.mp hi).trans_le (le_sup (f := id) hs))
    · simp [F]
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    simp only [F, Prod.mk.injEq] at he
    obtain ⟨rfl,h⟩ := he
    rw [add_left_cancel h]

-- Every real edge has one well-defined orientation and one lower endpoint.
-- Map it to a tagged residue, translating the largest square to the origin.
lemma wrap (X Y : ℕ → ℤ) :
    let D := fun (u v : ℕ → ZMod 144) =>
      (Icc 1 47).biUnion fun k =>
        ({u k, u k + k} : Finset (ZMod 144)) ×ˢ
          ((range k).image fun i : ℕ => v k + i)
    let x := fun k => ((X k - X 47 : ℤ) : ZMod 144)
    let y := fun k => ((Y k - Y 47 : ℤ) : ZMod 144)
    (D x y).card + (D y x).card ≤ (edgesUsed 47 X Y).card := by
  intro D x y
  let F : Sym2 (ℤ × ℤ) → (ZMod 144 × ZMod 144) ⊕ (ZMod 144 × ZMod 144) :=
    Sym2.lift ⟨fun p q =>
      let u := ((min p.1 q.1 - X 47 : ℤ) : ZMod 144)
      let v := ((min p.2 q.2 - Y 47 : ℤ) : ZMod 144)
      if p.1 = q.1 then Sum.inl (u,v) else Sum.inr (v,u),
      by intro p q; simp only [min_comm p.1 q.1, min_comm p.2 q.2, eq_comm (a := p.1) (b := q.1)]⟩
  have vert (a b : ℤ) :
      F (vEdge a b) = Sum.inl (((a - X 47 : ℤ) : ZMod 144), ((b - Y 47 : ℤ) : ZMod 144)) := by
    simp [F, vEdge]
  have horiz (a b : ℤ) :
      F (hEdge a b) = Sum.inr (((b - Y 47 : ℤ) : ZMod 144), ((a - X 47 : ℤ) : ZMod 144)) := by
    simp [F, hEdge]
  rw [← card_disjSum]
  apply card_le_card_of_surjOn F
  rintro (⟨u,v⟩ | ⟨u,v⟩) hp
  · obtain ⟨k,hk,h⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hp)
    obtain ⟨hu,hv⟩ := mem_product.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · refine ⟨vEdge (X k) (Y k + i),mem_biUnion.mpr ⟨k,hk,?_⟩,?_⟩
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩))
      · rw [vert]; simp [x,y]; ring
    · refine ⟨vEdge (X k + k) (Y k + i),mem_biUnion.mpr ⟨k,hk,?_⟩,?_⟩
      · exact mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩)
      · rw [vert]; simp [x,y]; constructor <;> ring
  · obtain ⟨k,hk,h⟩ := mem_biUnion.mp (inr_mem_disjSum.mp hp)
    obtain ⟨hu,hv⟩ := mem_product.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · refine ⟨hEdge (X k + i) (Y k),mem_biUnion.mpr ⟨k,hk,?_⟩,?_⟩
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩)))
      · rw [horiz]; simp [x,y]; ring
    · refine ⟨hEdge (X k + i) (Y k + k),mem_biUnion.mpr ⟨k,hk,?_⟩,?_⟩
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩)))
      · rw [horiz]; simp [x,y]; constructor <;> ring

-- Benjamin Chaffin, https://oeis.org/A294249/a294249.txt, n = 47.
-- In either orientation, the regular segments occupy nine lower lines
-- and five upper lines. Only the two smallest squares need extra sticks.
set_option maxRecDepth 2500 in
set_option maxHeartbeats 1200000 in
lemma construction : a 47 ≤ 939 := by
  let x (k : ℕ) := if k < 3 then 43 else 5 * ((47-k) / 5)
  let y (k : ℕ) := if k < 3 then 0 else 5 * ((47-k) / 5)
  let W (t : ℕ) := if t % 5 = 0 ∧ t ≤ 40 then Ico t 47
    else if 43 ≤ t then range t else ∅
  let A := (range 48).biUnion fun t => ({t} : Finset ℕ) ×ˢ W t
  let T : Finset (ℕ × ℕ) := {(1,43),(2,43),(2,44)}
  have aBound : A.card ≤ 468 := by
    refine card_biUnion_le.trans ?_
    simp only [card_product, card_singleton, one_mul]
    unfold W
    decide +kernel
  have tBound : T.card = 3 := by unfold T; decide
  have memA (u v : ℕ) : (u,v) ∈ A ↔ u < 48 ∧
      ((u % 5 = 0 ∧ u ≤ 40 ∧ u ≤ v ∧ v < 47) ∨ (43 ≤ u ∧ v < u)) := by
    have e : (u,v) ∈ A ↔ u ∈ range 48 ∧ v ∈ W u := by
      simp only [A,mem_biUnion,mem_product,mem_singleton]
      constructor
      · intro h
        obtain ⟨t,ht,rfl,h₂⟩ := h
        exact ⟨ht,h₂⟩
      · rintro ⟨hu,hv⟩
        exact ⟨u,hu,rfl,hv⟩
    rw [e,mem_range]
    unfold W
    split_ifs <;> simp <;> omega
  have sides (k i : ℕ) (hk : k ∈ Icc 1 47) (hi : i ∈ range k) :
      (y k,x k+i) ∈ A ∧ (y k+k,x k+i) ∈ A ∪ T ∧
      (x k,y k+i) ∈ A ∧ (x k+k,y k+i) ∈ A := by
    rw [mem_Icc] at hk
    rw [mem_range] at hi
    rw [mem_union,memA,memA,memA,memA]
    by_cases h : k < 3
    · simp [T,x,y,h]
      omega
    · simp only [x,y,if_neg h]
      have e : 5 * ((47-k) / 5) % 5 = 0 := by simp
      refine ⟨?_,Or.inl ?_,?_,?_⟩ <;> omega
  let H (p : ℕ × ℕ) := hEdge p.2 p.1
  let V (p : ℕ × ℕ) := vEdge p.1 p.2
  let X := fun k => (x k : ℤ)
  let Y := fun k => (y k : ℤ)
  have cov : edgesUsed 47 X Y ⊆ (A ∪ T).image H ∪ A.image V := by
    intro e he
    rw [mem_union,mem_image,mem_image]
    rw [edgesUsed,mem_biUnion] at he
    rcases he with ⟨k,hk,he⟩
    simp only [perimeter,mem_union,mem_image] at he
    rcases he with ((⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩
    · exact Or.inl ⟨(y k,x k+i), mem_union_left _ (sides k i hk hi).1, by simp [H,X,Y]⟩
    · exact Or.inl ⟨_,(sides k i hk hi).2.1,by simp [H,X,Y]⟩
    · exact Or.inr ⟨_,(sides k i hk hi).2.2.1,by simp [V,X,Y]⟩
    · exact Or.inr ⟨_,(sides k i hk hi).2.2.2,by simp [V,X,Y]⟩
  have hc : a 47 ≤ (edgesUsed 47 X Y).card := Nat.sInf_le ⟨X,Y,rfl⟩
  refine hc.trans ((card_le_card cov).trans ((card_union_le _ _).trans ?_))
  apply (Nat.add_le_add card_image_le card_image_le).trans
  have hu := card_union_le A T
  omega

theorem main : H1 → H2 → type_of% @OMA.S_minimum_matchsticks_for_consecutive_squares.main := by
  intro price packed
  refine le_antisymm construction ?_
  have ne : {m : ℕ | ∃ X Y : ℕ → ℤ, (edgesUsed 47 X Y).card = m}.Nonempty :=
    ⟨_,0,0,rfl⟩
  obtain ⟨X,Y,hXY⟩ := Nat.sInf_mem ne
  change (edgesUsed 47 X Y).card = a 47 at hXY
  rw [← hXY]
  let x := fun k => ((X k - X 47 : ℤ) : ZMod 144)
  let y := fun k => ((Y k - Y 47 : ℤ) : ZMod 144)
  let D := fun (u v : ℕ → ZMod 144) =>
    (Icc 1 47).biUnion fun k =>
      ({u k, u k + k} : Finset (ZMod 144)) ×ˢ
        ((range k).image fun i : ℕ => v k + i)
  have ox : x 47 = 0 := by simp [x]
  have oy : y 47 = 0 := by simp [y]
  have px : 448 ≤ (D x 0).card := price x ox
  have py : 448 ≤ (D y 0).card := price y oy
  have vx : (D x 0).card ≤ (D x y).card := projection x y
  have vy : (D y 0).card ≤ (D y x).card := projection y x
  suffices h : 939 ≤ (D x y).card + (D y x).card from h.trans (wrap X Y)
  by_contra bad
  rcases le_total (D x 0).card (D y 0).card with h | h
  · apply bad
    have u : (D x 0).card ≤ 469 := by omega
    have v : (D y 0).card ≤ 490 := by omega
    have w : (D x y).card + (D y x).card ≤ (D x 0).card + (D y 0).card + 42 := by omega
    exact packed x y ox oy h u v w
  · apply bad
    rw [add_comm]
    have u : (D y 0).card ≤ 469 := by omega
    have v : (D x 0).card ≤ 490 := by omega
    have w : (D y x).card + (D x y).card ≤ (D y 0).card + (D x 0).card + 42 := by omega
    exact packed y x oy ox h u v w

end OMA.R_minimum_matchsticks_for_consecutive_squares_R2
