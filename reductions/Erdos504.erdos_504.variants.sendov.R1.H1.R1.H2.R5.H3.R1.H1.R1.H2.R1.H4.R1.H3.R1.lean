import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-!
# At most 57 points of grade 5 in the case `n = 8`, third split by the words that occur

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R5.H3.R1.H1.R1.H2.R1.H4.R1.H3.

* A point has a sign word with five sign changes in a half-turn. `has c` says that a point has the word whose set of
  possible directions is `c`, up to rotation.
* `Hk`: a word of the list with number `k` occurs, and no word of an earlier list occurs.
* Outside Lean, a branch and bound search with linear programming bounds closes each case.

-- Credit: @bigdegenenergy
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * 15) →
    (∀ x y, x ≠ y → d y x + 15 = d x y ∨ d x y + 15 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 15 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 15 ∧ 2 ≤ v ∧ v ≤ 15 ∧ 2 ≤ w ∧ w ≤ 15) ∨
      (15 ≤ u ∧ u + 2 ≤ 2 * 15 ∧ 15 ≤ v ∧ v + 2 ≤ 2 * 15 ∧ 15 ≤ w ∧ w + 2 ≤ 2 * 15)) →
    (∀ x t, b x (t + 15) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range 15).filter (fun t => b x t ≠ b x (t + 1))).card = 5) →
    let has (c : ℕ) : Prop := ∃ x, ∃ r < 30, ∀ t < 30, (b x (r + t) && b x (r + t + 1)) = c.testBit t
    (∀ c ∈ ([17053923, 17184993, 18364551, 25704519, 25442403, 25966659, 18626691, 8797281, 17316039] : List ℕ), ¬ has c) →
    (∃ c ∈ ([12860451] : List ℕ), has c) →
    N ≤ 57

def H2 : Prop :=
  ∀ {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * 15) →
    (∀ x y, x ≠ y → d y x + 15 = d x y ∨ d x y + 15 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 15 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 15 ∧ 2 ≤ v ∧ v ≤ 15 ∧ 2 ≤ w ∧ w ≤ 15) ∨
      (15 ≤ u ∧ u + 2 ≤ 2 * 15 ∧ 15 ≤ v ∧ v + 2 ≤ 2 * 15 ∧ 15 ≤ w ∧ w + 2 ≤ 2 * 15)) →
    (∀ x t, b x (t + 15) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range 15).filter (fun t => b x t ≠ b x (t + 1))).card = 5) →
    let has (c : ℕ) : Prop := ∃ x, ∃ r < 30, ∀ t < 30, (b x (r + t) && b x (r + t + 1)) = c.testBit t
    (∀ c ∈ ([17053923, 17184993, 18364551, 25704519, 25442403, 25966659, 18626691, 8797281, 17316039, 12860451] : List ℕ), ¬ has c) →
    (∃ c ∈ ([17578179, 25573473] : List ℕ), has c) →
    N ≤ 57

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 N d b bd rev tri anti isl fit gr _ av ex
  let has (c : ℕ) : Prop := ∃ x, ∃ r < 30, ∀ t < 30, (b x (r + t) && b x (r + t + 1)) = c.testBit t
  by_cases g1 : ∃ c ∈ ([12860451] : List ℕ), has c
  · refine h1 d b bd rev tri anti isl fit gr ?_ g1
    intro c hc h
    exact av c hc h
  by_cases g2 : ∃ c ∈ ([17578179, 25573473] : List ℕ), has c
  · refine h2 d b bd rev tri anti isl fit gr ?_ g2
    intro c hc h
    rw [show ([17053923, 17184993, 18364551, 25704519, 25442403, 25966659, 18626691, 8797281, 17316039, 12860451] : List ℕ) = [17053923, 17184993, 18364551, 25704519, 25442403, 25966659, 18626691, 8797281, 17316039] ++ ([12860451]) from rfl, List.mem_append] at hc
    rcases hc with hc | hc
    · exact av c hc h
    · exact g1 ⟨c, hc, h⟩
  exfalso
  obtain ⟨c, hc, h⟩ := ex
  rw [show ([12860451, 17578179, 25573473] : List ℕ) = [12860451] ++ ([17578179, 25573473]) from rfl, List.mem_append] at hc
  rcases hc with hc | hc
  · exact g1 ⟨c, hc, h⟩
  · exact g2 ⟨c, hc, h⟩

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
