import OMAStatements.S_does_a_perfect_mondrian_partition_exist_p_0018

/-!
# Existence of a perfect Mondrian partition (24 rectangles, side 4,435,200)

-- Source: https://github.com/platers/mondrian-problem (MIT License, 2026)
-- Explicit 24-rectangle perfect Mondrian dissection of the 4,435,200 × 4,435,200 square
-- (each rectangle has area 819,624,960,000 and all 48 side lengths are pairwise distinct).

We verify the dissection cleanly inside the kernel:
1. Coordinate compression onto the 14 distinct x-coordinates (`13` strips) and 13 distinct
   y-coordinates (`12` strips) reduces `∀ i < n, ∀ j < n, ∃! k, Covers (R k) i j` to a
   `13 × 12` index table check.
2. Equal area is verified directly on the 24 rectangles.
3. Pairwise non-congruence follows from strict monotonicity of the sorted list of all 48
   side lengths (widths and heights), using a bijection `Fin 48 → Fin 48`.
-/

namespace PerfectMondrian24

open OMA.S_does_a_perfect_mondrian_partition_exist_p_0018

private def sideLen : ℕ := 4435200

private def targetArea : ℕ := 819624960000

private def xs : Fin 14 → ℕ
  | 0 => 0
  | 1 => 211200
  | 2 => 563200
  | 3 => 739200
  | 4 => 950400
  | 5 => 1386000
  | 6 => 1478400
  | 7 => 1894200
  | 8 => 1971200
  | 9 => 2587200
  | 10 => 3049200
  | 11 => 3482325
  | 12 => 4011700
  | 13 => 4435200

private def ys : Fin 13 → ℕ
  | 0 => 0
  | 1 => 211680
  | 2 => 446880
  | 3 => 715680
  | 4 => 1102752
  | 5 => 1618848
  | 6 => 2328480
  | 7 => 2651040
  | 8 => 2772000
  | 9 => 3511200
  | 10 => 3880800
  | 11 => 4102560
  | 12 => 4435200

private def rect (k : Fin 24) : ℕ × ℕ × ℕ × ℕ :=
  match k.val with
    | 0 => (0, 0, 211200, 3880800)
    | 1 => (211200, 0, 352000, 2328480)
    | 2 => (563200, 0, 3872000, 211680)
    | 3 => (563200, 211680, 387200, 2116800)
    | 4 => (950400, 211680, 3484800, 235200)
    | 5 => (950400, 446880, 435600, 1881600)
    | 6 => (1386000, 446880, 3049200, 268800)
    | 7 => (1386000, 715680, 508200, 1612800)
    | 8 => (1894200, 715680, 2117500, 387072)
    | 9 => (4011700, 715680, 423500, 1935360)
    | 10 => (1894200, 1102752, 1588125, 516096)
    | 11 => (3482325, 1102752, 529375, 1548288)
    | 12 => (1894200, 1618848, 1155000, 709632)
    | 13 => (3049200, 1618848, 433125, 1892352)
    | 14 => (211200, 2328480, 528000, 1552320)
    | 15 => (739200, 2328480, 1848000, 443520)
    | 16 => (2587200, 2328480, 462000, 1774080)
    | 17 => (3482325, 2651040, 952875, 860160)
    | 18 => (739200, 2772000, 739200, 1108800)
    | 19 => (1478400, 2772000, 492800, 1663200)
    | 20 => (1971200, 2772000, 616000, 1330560)
    | 21 => (3049200, 3511200, 1386000, 591360)
    | 22 => (0, 3880800, 1478400, 554400)
    | 23 => (1971200, 4102560, 2464000, 332640)
    | _ => (0, 0, 0, 0)

private def x0Idx (k : Fin 24) : Fin 14 :=
  match k.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 2
    | 4 => 4
    | 5 => 4
    | 6 => 5
    | 7 => 5
    | 8 => 7
    | 9 => 12
    | 10 => 7
    | 11 => 11
    | 12 => 7
    | 13 => 10
    | 14 => 1
    | 15 => 3
    | 16 => 9
    | 17 => 11
    | 18 => 3
    | 19 => 6
    | 20 => 8
    | 21 => 10
    | 22 => 0
    | 23 => 8
    | _ => 0

private def x1Idx (k : Fin 24) : Fin 14 :=
  match k.val with
    | 0 => 1
    | 1 => 2
    | 2 => 13
    | 3 => 4
    | 4 => 13
    | 5 => 5
    | 6 => 13
    | 7 => 7
    | 8 => 12
    | 9 => 13
    | 10 => 11
    | 11 => 12
    | 12 => 10
    | 13 => 11
    | 14 => 3
    | 15 => 9
    | 16 => 10
    | 17 => 13
    | 18 => 6
    | 19 => 8
    | 20 => 9
    | 21 => 13
    | 22 => 6
    | 23 => 13
    | _ => 0

private def y0Idx (k : Fin 24) : Fin 13 :=
  match k.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 1
    | 4 => 1
    | 5 => 2
    | 6 => 2
    | 7 => 3
    | 8 => 3
    | 9 => 3
    | 10 => 4
    | 11 => 4
    | 12 => 5
    | 13 => 5
    | 14 => 6
    | 15 => 6
    | 16 => 6
    | 17 => 7
    | 18 => 8
    | 19 => 8
    | 20 => 8
    | 21 => 9
    | 22 => 10
    | 23 => 11
    | _ => 0

private def y1Idx (k : Fin 24) : Fin 13 :=
  match k.val with
    | 0 => 10
    | 1 => 6
    | 2 => 1
    | 3 => 6
    | 4 => 2
    | 5 => 6
    | 6 => 3
    | 7 => 6
    | 8 => 4
    | 9 => 7
    | 10 => 5
    | 11 => 7
    | 12 => 6
    | 13 => 9
    | 14 => 10
    | 15 => 8
    | 16 => 11
    | 17 => 9
    | 18 => 10
    | 19 => 12
    | 20 => 11
    | 21 => 11
    | 22 => 12
    | 23 => 12
    | _ => 0

private def ownerVal : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 0
  | 0, 4 => 0
  | 0, 5 => 0
  | 0, 6 => 0
  | 0, 7 => 0
  | 0, 8 => 0
  | 0, 9 => 0
  | 0, 10 => 22
  | 0, 11 => 22
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => 1
  | 1, 6 => 14
  | 1, 7 => 14
  | 1, 8 => 14
  | 1, 9 => 14
  | 1, 10 => 22
  | 1, 11 => 22
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 3
  | 2, 3 => 3
  | 2, 4 => 3
  | 2, 5 => 3
  | 2, 6 => 14
  | 2, 7 => 14
  | 2, 8 => 14
  | 2, 9 => 14
  | 2, 10 => 22
  | 2, 11 => 22
  | 3, 0 => 2
  | 3, 1 => 3
  | 3, 2 => 3
  | 3, 3 => 3
  | 3, 4 => 3
  | 3, 5 => 3
  | 3, 6 => 15
  | 3, 7 => 15
  | 3, 8 => 18
  | 3, 9 => 18
  | 3, 10 => 22
  | 3, 11 => 22
  | 4, 0 => 2
  | 4, 1 => 4
  | 4, 2 => 5
  | 4, 3 => 5
  | 4, 4 => 5
  | 4, 5 => 5
  | 4, 6 => 15
  | 4, 7 => 15
  | 4, 8 => 18
  | 4, 9 => 18
  | 4, 10 => 22
  | 4, 11 => 22
  | 5, 0 => 2
  | 5, 1 => 4
  | 5, 2 => 6
  | 5, 3 => 7
  | 5, 4 => 7
  | 5, 5 => 7
  | 5, 6 => 15
  | 5, 7 => 15
  | 5, 8 => 18
  | 5, 9 => 18
  | 5, 10 => 22
  | 5, 11 => 22
  | 6, 0 => 2
  | 6, 1 => 4
  | 6, 2 => 6
  | 6, 3 => 7
  | 6, 4 => 7
  | 6, 5 => 7
  | 6, 6 => 15
  | 6, 7 => 15
  | 6, 8 => 19
  | 6, 9 => 19
  | 6, 10 => 19
  | 6, 11 => 19
  | 7, 0 => 2
  | 7, 1 => 4
  | 7, 2 => 6
  | 7, 3 => 8
  | 7, 4 => 10
  | 7, 5 => 12
  | 7, 6 => 15
  | 7, 7 => 15
  | 7, 8 => 19
  | 7, 9 => 19
  | 7, 10 => 19
  | 7, 11 => 19
  | 8, 0 => 2
  | 8, 1 => 4
  | 8, 2 => 6
  | 8, 3 => 8
  | 8, 4 => 10
  | 8, 5 => 12
  | 8, 6 => 15
  | 8, 7 => 15
  | 8, 8 => 20
  | 8, 9 => 20
  | 8, 10 => 20
  | 8, 11 => 23
  | 9, 0 => 2
  | 9, 1 => 4
  | 9, 2 => 6
  | 9, 3 => 8
  | 9, 4 => 10
  | 9, 5 => 12
  | 9, 6 => 16
  | 9, 7 => 16
  | 9, 8 => 16
  | 9, 9 => 16
  | 9, 10 => 16
  | 9, 11 => 23
  | 10, 0 => 2
  | 10, 1 => 4
  | 10, 2 => 6
  | 10, 3 => 8
  | 10, 4 => 10
  | 10, 5 => 13
  | 10, 6 => 13
  | 10, 7 => 13
  | 10, 8 => 13
  | 10, 9 => 21
  | 10, 10 => 21
  | 10, 11 => 23
  | 11, 0 => 2
  | 11, 1 => 4
  | 11, 2 => 6
  | 11, 3 => 8
  | 11, 4 => 11
  | 11, 5 => 11
  | 11, 6 => 11
  | 11, 7 => 17
  | 11, 8 => 17
  | 11, 9 => 21
  | 11, 10 => 21
  | 11, 11 => 23
  | 12, 0 => 2
  | 12, 1 => 4
  | 12, 2 => 6
  | 12, 3 => 9
  | 12, 4 => 9
  | 12, 5 => 9
  | 12, 6 => 9
  | 12, 7 => 17
  | 12, 8 => 17
  | 12, 9 => 21
  | 12, 10 => 21
  | 12, 11 => 23
  | _, _ => 0

private def owner (a : Fin 13) (b : Fin 12) : Fin 24 :=
  ⟨ownerVal a.val b.val, by
    have ha : a.val < 13 := a.isLt
    have hb : b.val < 12 := b.isLt
    have : ∀ x < 13, ∀ y < 12, ownerVal x y < 24 := by decide
    exact this a.val ha b.val hb⟩

private lemma xs_zero : xs ⟨0, by decide⟩ = 0 := rfl
private lemma xs_last : xs ⟨13, by decide⟩ = sideLen := rfl
private lemma ys_zero : ys ⟨0, by decide⟩ = 0 := rfl
private lemma ys_last : ys ⟨12, by decide⟩ = sideLen := rfl

private lemma xs_strictMono : ∀ a b : Fin 14, a < b → xs a < xs b := by
  decide

private lemma ys_strictMono : ∀ a b : Fin 13, a < b → ys a < ys b := by
  decide

private lemma exists_strip {m : ℕ} (f : Fin (m + 1) → ℕ)
    (h0 : f ⟨0, Nat.zero_lt_succ m⟩ = 0)
    (t : ℕ) (ht : t < f ⟨m, Nat.lt_succ_self m⟩) :
    ∃ a : Fin m, f ⟨a.val, by omega⟩ ≤ t ∧ t < f ⟨a.val + 1, by omega⟩ := by
  suffices ∀ d : ℕ, (hd : d ≤ m) → t < f ⟨d, by omega⟩ →
      ∃ a : Fin m, f ⟨a.val, by omega⟩ ≤ t ∧ t < f ⟨a.val + 1, by omega⟩ from
    this m le_rfl ht
  intro d
  induction d with
  | zero =>
    intro _ hlt
    rw [h0] at hlt
    omega
  | succ d ih =>
    intro hd hlt
    by_cases hle : f ⟨d, by omega⟩ ≤ t
    · exact ⟨⟨d, by omega⟩, hle, hlt⟩
    · exact ih (by omega) (Nat.lt_of_not_ge hle)

private lemma rect_x0_eq (k : Fin 24) : (rect k).1 = xs (x0Idx k) := by
  fin_cases k <;> rfl

private lemma rect_x1_eq (k : Fin 24) : (rect k).1 + (rect k).2.2.1 = xs (x1Idx k) := by
  fin_cases k <;> rfl

private lemma rect_y0_eq (k : Fin 24) : (rect k).2.1 = ys (y0Idx k) := by
  fin_cases k <;> rfl

private lemma rect_y1_eq (k : Fin 24) : (rect k).2.1 + (rect k).2.2.2 = ys (y1Idx k) := by
  fin_cases k <;> rfl

private lemma rect_bounds (k : Fin 24) :
    1 ≤ (rect k).2.2.1 ∧ 1 ≤ (rect k).2.2.2 ∧
      (rect k).1 + (rect k).2.2.1 ≤ sideLen ∧ (rect k).2.1 + (rect k).2.2.2 ≤ sideLen := by
  fin_cases k <;> decide

private lemma rect_area (k : Fin 24) :
    (rect k).2.2.1 * (rect k).2.2.2 = targetArea := by
  fin_cases k <;> decide

private lemma strip_covers_iff (a : Fin 13) (b : Fin 12) (k : Fin 24) :
    ((x0Idx k).val ≤ a.val ∧ a.val < (x1Idx k).val ∧
      (y0Idx k).val ≤ b.val ∧ b.val < (y1Idx k).val) ↔ k = owner a b := by
  have h : ∀ (a' : Fin 13) (b' : Fin 12) (k' : Fin 24),
      ((x0Idx k').val ≤ a'.val ∧ a'.val < (x1Idx k').val ∧
        (y0Idx k').val ≤ b'.val ∧ b'.val < (y1Idx k').val) ↔ k'.val = ownerVal a'.val b'.val := by
    decide
  rw [h a b k]
  exact ⟨fun heq => Fin.ext heq, fun heq => congrArg Fin.val heq⟩

private lemma le_of_mono_lt {m : ℕ} (f : Fin (m + 1) → ℕ)
    (hm : ∀ u v : Fin (m + 1), u < v → f u < f v)
    (u : Fin (m + 1)) (a : Fin m) (t : ℕ)
    (h1 : f ⟨a.val, by omega⟩ ≤ t) (h2 : t < f ⟨a.val + 1, by omega⟩) :
    f u ≤ t ↔ u.val ≤ a.val := by
  constructor
  · intro hle
    by_contra hgt
    have hlt : (⟨a.val + 1, by omega⟩ : Fin (m + 1)) ≤ u := by
      change a.val + 1 ≤ u.val; omega
    have hfu : f ⟨a.val + 1, by omega⟩ ≤ f u := by
      rcases eq_or_lt_of_le hlt with heq | hlt'
      · rw [heq]
      · exact le_of_lt (hm _ _ hlt')
    omega
  · intro hle
    have hfu : f u ≤ f ⟨a.val, by omega⟩ := by
      rcases eq_or_lt_of_le hle with heq | hlt'
      · have : u = ⟨a.val, by omega⟩ := Fin.ext heq
        rw [this]
      · exact le_of_lt (hm _ _ hlt')
    omega

private lemma lt_of_mono_lt {m : ℕ} (f : Fin (m + 1) → ℕ)
    (hm : ∀ u v : Fin (m + 1), u < v → f u < f v)
    (u : Fin (m + 1)) (a : Fin m) (t : ℕ)
    (h1 : f ⟨a.val, by omega⟩ ≤ t) (h2 : t < f ⟨a.val + 1, by omega⟩) :
    t < f u ↔ a.val < u.val := by
  constructor
  · intro hlt
    by_contra hge
    have hle : u ≤ ⟨a.val, by omega⟩ := by change u.val ≤ a.val; omega
    have hfu : f u ≤ f ⟨a.val, by omega⟩ := by
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq]
      · exact le_of_lt (hm _ _ hlt')
    omega
  · intro hlt
    have hle : (⟨a.val + 1, by omega⟩ : Fin (m + 1)) ≤ u := by
      change a.val + 1 ≤ u.val; omega
    have hfu : f ⟨a.val + 1, by omega⟩ ≤ f u := by
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq]
      · exact le_of_lt (hm _ _ hlt')
    omega

private lemma covers_eq_idx (i j : ℕ) (a : Fin 13) (b : Fin 12)
    (hxa : xs ⟨a.val, by omega⟩ ≤ i) (hxb : i < xs ⟨a.val + 1, by omega⟩)
    (hya : ys ⟨b.val, by omega⟩ ≤ j) (hyb : j < ys ⟨b.val + 1, by omega⟩)
    (k : Fin 24) :
    Covers (rect k) i j ↔ k = owner a b := by
  unfold Covers
  rw [rect_x1_eq, rect_x0_eq, rect_y1_eq, rect_y0_eq]
  rw [le_of_mono_lt xs xs_strictMono (x0Idx k) a i hxa hxb,
      lt_of_mono_lt xs xs_strictMono (x1Idx k) a i hxa hxb,
      le_of_mono_lt ys ys_strictMono (y0Idx k) b j hya hyb,
      lt_of_mono_lt ys ys_strictMono (y1Idx k) b j hya hyb]
  exact strip_covers_iff a b k

private def sideVal (t : Fin 48) : ℕ :=
  let r := rect ⟨t.val / 2, by omega⟩
  if t.val % 2 = 0 then r.2.2.1 else r.2.2.2

private def sortedVal (p : Fin 48) : ℕ :=
  match p.val with
    | 0 => 211200
    | 1 => 211680
    | 2 => 235200
    | 3 => 268800
    | 4 => 332640
    | 5 => 352000
    | 6 => 387072
    | 7 => 387200
    | 8 => 423500
    | 9 => 433125
    | 10 => 435600
    | 11 => 443520
    | 12 => 462000
    | 13 => 492800
    | 14 => 508200
    | 15 => 516096
    | 16 => 528000
    | 17 => 529375
    | 18 => 554400
    | 19 => 591360
    | 20 => 616000
    | 21 => 709632
    | 22 => 739200
    | 23 => 860160
    | 24 => 952875
    | 25 => 1108800
    | 26 => 1155000
    | 27 => 1330560
    | 28 => 1386000
    | 29 => 1478400
    | 30 => 1548288
    | 31 => 1552320
    | 32 => 1588125
    | 33 => 1612800
    | 34 => 1663200
    | 35 => 1774080
    | 36 => 1848000
    | 37 => 1881600
    | 38 => 1892352
    | 39 => 1935360
    | 40 => 2116800
    | 41 => 2117500
    | 42 => 2328480
    | 43 => 2464000
    | 44 => 3049200
    | 45 => 3484800
    | 46 => 3872000
    | 47 => 3880800
    | _ => 0

private def sideRank (t : Fin 48) : Fin 48 :=
  match t.val with
    | 0 => 0
    | 1 => 47
    | 2 => 5
    | 3 => 42
    | 4 => 46
    | 5 => 1
    | 6 => 7
    | 7 => 40
    | 8 => 45
    | 9 => 2
    | 10 => 10
    | 11 => 37
    | 12 => 44
    | 13 => 3
    | 14 => 14
    | 15 => 33
    | 16 => 41
    | 17 => 6
    | 18 => 8
    | 19 => 39
    | 20 => 32
    | 21 => 15
    | 22 => 17
    | 23 => 30
    | 24 => 26
    | 25 => 21
    | 26 => 9
    | 27 => 38
    | 28 => 16
    | 29 => 31
    | 30 => 36
    | 31 => 11
    | 32 => 12
    | 33 => 35
    | 34 => 24
    | 35 => 23
    | 36 => 22
    | 37 => 25
    | 38 => 13
    | 39 => 34
    | 40 => 20
    | 41 => 27
    | 42 => 28
    | 43 => 19
    | 44 => 29
    | 45 => 18
    | 46 => 43
    | 47 => 4
    | _ => 0

private lemma sideVal_eq_sorted (t : Fin 48) : sideVal t = sortedVal (sideRank t) := by
  fin_cases t <;> rfl

private lemma sortedVal_chain : ∀ p : Fin 47,
    sortedVal ⟨p.val, by omega⟩ < sortedVal ⟨p.val + 1, by omega⟩ := by
  decide

private lemma sortedVal_strictMono (p q : Fin 48) (h : p < q) : sortedVal p < sortedVal q := by
  have hpq : p.val < q.val := h
  have step : ∀ a b : ℕ, (hab : a < b) → (hb : b < 48) →
      sortedVal ⟨a, by omega⟩ < sortedVal ⟨b, hb⟩ := by
    intro a b
    induction b with
    | zero => intro hab _; omega
    | succ b ih =>
      intro hab hb
      by_cases h' : a = b
      · subst h'
        exact sortedVal_chain ⟨a, by omega⟩
      · exact lt_trans (ih (by omega) (by omega)) (sortedVal_chain ⟨b, by omega⟩)
  exact step p.val q.val hpq q.isLt

private lemma sideVal_injective (s t : Fin 48) (h : sideVal s = sideVal t) : s = t := by
  have hs : sortedVal (sideRank s) = sortedVal (sideRank t) := by
    rw [← sideVal_eq_sorted s, ← sideVal_eq_sorted t, h]
  have hrank : sideRank s = sideRank t := by
    rcases lt_trichotomy (sideRank s) (sideRank t) with hlt | heq | hgt
    · exact absurd hs (ne_of_lt (sortedVal_strictMono _ _ hlt))
    · exact heq
    · exact absurd hs (ne_of_gt (sortedVal_strictMono _ _ hgt))
  have hinj : Function.Injective sideRank := by decide
  exact hinj hrank

private lemma not_congruent (k l : Fin 24) (hkl : k ≠ l) : ¬ Congruent (rect k) (rect l) := by
  intro hc
  have hwk : sideVal ⟨2 * k.val, by omega⟩ = (rect k).2.2.1 := by
    simp [sideVal]
  have hwl : sideVal ⟨2 * l.val, by omega⟩ = (rect l).2.2.1 := by
    simp [sideVal]
  have hhl : sideVal ⟨2 * l.val + 1, by omega⟩ = (rect l).2.2.2 := by
    have hdiv : (⟨(2 * l.val + 1) / 2, by omega⟩ : Fin 24) = l := Fin.ext (by dsimp; omega)
    simp [sideVal, hdiv]
  rcases hc with ⟨hw, _⟩ | ⟨hw, _⟩
  · have := sideVal_injective ⟨2 * k.val, by omega⟩ ⟨2 * l.val, by omega⟩ (by rw [hwk, hwl, hw])
    have hv : 2 * k.val = 2 * l.val := congrArg Fin.val this
    exact hkl (Fin.ext (by omega))
  · have := sideVal_injective ⟨2 * k.val, by omega⟩ ⟨2 * l.val + 1, by omega⟩ (by rw [hwk, hhl, hw])
    have hv : 2 * k.val = 2 * l.val + 1 := congrArg Fin.val this
    omega

end PerfectMondrian24

theorem OMA.solution : type_of% @OMA.S_does_a_perfect_mondrian_partition_exist_p_0018.main := by
  refine ⟨PerfectMondrian24.sideLen, 24, PerfectMondrian24.rect, by decide, ?_, ?_, ?_⟩
  · refine ⟨PerfectMondrian24.rect_bounds, ?_⟩
    intro i j hi hj
    obtain ⟨a, hxa, hxb⟩ :=
      PerfectMondrian24.exists_strip PerfectMondrian24.xs PerfectMondrian24.xs_zero i hi
    obtain ⟨b, hya, hyb⟩ :=
      PerfectMondrian24.exists_strip PerfectMondrian24.ys PerfectMondrian24.ys_zero j hj
    refine ⟨PerfectMondrian24.owner a b, ?_, ?_⟩
    · exact (PerfectMondrian24.covers_eq_idx i j a b hxa hxb hya hyb _).mpr rfl
    · intro k hk
      exact (PerfectMondrian24.covers_eq_idx i j a b hxa hxb hya hyb k).mp hk
  · exact PerfectMondrian24.not_congruent
  · intro k l
    rw [PerfectMondrian24.rect_area k, PerfectMondrian24.rect_area l]
