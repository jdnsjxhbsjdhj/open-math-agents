import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# At most 57 points of grade 5 in the case `n = 8`: the first two word orbits, split by joint occurrence of words

Second reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R5.H3.R1.H1.R1.H2.R1.H1.

* A point has a sign word with five sign changes in a half-turn. `pat L` says that the words whose sets of possible
  directions are the entries of `L` occur together, up to a common rotation.
* `Hk`: one of the word patterns of group `k` occurs, and the listed patterns of earlier groups do not occur.
  Each pattern is listed with its mirror image.
* The patterns are the top nodes of a branch and bound tree. Outside Lean each group closes with linear
  programming certificates, so each `H` is a finite check.

-- Credit: @bigdegenenergy
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2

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
    let pat (L : List ℕ) : Prop := ∃ r < 30, ∀ c ∈ L, ∃ x, ∀ t < 30,
      (b x (r + t) && b x (r + t + 1)) = c.testBit t
    (∃ L ∈ ([[17053923, 67642311, 237224208], [835127328, 955319304, 35713308], [17053923, 67642311], [835127328,
      955319304]] : List (List ℕ)), pat L) →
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
    let pat (L : List ℕ) : Prop := ∃ r < 30, ∀ c ∈ L, ∃ x, ∀ t < 30,
      (b x (r + t) && b x (r + t + 1)) = c.testBit t
    (∀ L ∈ ([[17053923, 67642311], [835127328, 955319304]] : List (List ℕ)), ¬ pat L) →
    (∃ L ∈ ([[17053923, 264519714], [835127328, 285247740], [17053923, 101196231], [835127328, 954270744],
      [17053923, 75375105], [835127328, 537993096]] : List (List ℕ)), pat L) →
    N ≤ 57

def H3 : Prop :=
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
    let pat (L : List ℕ) : Prop := ∃ r < 30, ∀ c ∈ L, ∃ x, ∀ t < 30,
      (b x (r + t) && b x (r + t + 1)) = c.testBit t
    (∀ L ∈ ([[17053923, 67642311], [835127328, 955319304], [17053923, 264519714], [835127328, 285247740],
      [17053923, 101196231], [835127328, 954270744], [17053923, 75375105], [835127328, 537993096]] : List (List ℕ)), ¬ pat L) →
    (∃ L ∈ ([[17053923], [835127328], [18364551, 51261633], [944178720, 549657648], [18364551, 603000840],
      [944178720, 67249137]] : List (List ℕ)), pat L) →
    N ≤ 57

def H4 : Prop :=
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
    let pat (L : List ℕ) : Prop := ∃ r < 30, ∀ c ∈ L, ∃ x, ∀ t < 30,
      (b x (r + t) && b x (r + t + 1)) = c.testBit t
    (∀ L ∈ ([[17053923], [835127328], [18364551, 51261633], [944178720, 549657648], [18364551, 603000840],
      [944178720, 67249137]] : List (List ℕ)), ¬ pat L) →
    (∃ L ∈ ([[18364551, 264519714], [944178720, 285247740], [18364551], [944178720]] : List (List ℕ)), pat L) →
    N ≤ 57

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 N d b bd rev tri anti isl fit gr _ ex
  let pat (L : List ℕ) : Prop := ∃ r < 30, ∀ c ∈ L, ∃ x, ∀ t < 30,
    (b x (r + t) && b x (r + t + 1)) = c.testBit t
  by_cases g1 : ∃ L ∈ ([[17053923, 67642311, 237224208], [835127328, 955319304, 35713308], [17053923, 67642311], [835127328,
      955319304]] : List (List ℕ)), pat L
  · exact h1 d b bd rev tri anti isl fit gr g1
  by_cases g2 : ∃ L ∈ ([[17053923, 264519714], [835127328, 285247740], [17053923, 101196231], [835127328, 954270744],
      [17053923, 75375105], [835127328, 537993096]] : List (List ℕ)), pat L
  · refine h2 d b bd rev tri anti isl fit gr ?_ g2
    intro L hL h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact g1 ⟨_, by simp, h⟩
    · exact g1 ⟨_, by simp, h⟩
  by_cases g3 : ∃ L ∈ ([[17053923], [835127328], [18364551, 51261633], [944178720, 549657648], [18364551, 603000840],
      [944178720, 67249137]] : List (List ℕ)), pat L
  · refine h3 d b bd rev tri anti isl fit gr ?_ g3
    intro L hL h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g1 ⟨_, by simp, h⟩
    · exact g1 ⟨_, by simp, h⟩
    · exact g2 ⟨_, by simp, h⟩
    · exact g2 ⟨_, by simp, h⟩
    · exact g2 ⟨_, by simp, h⟩
    · exact g2 ⟨_, by simp, h⟩
    · exact g2 ⟨_, by simp, h⟩
    · exact g2 ⟨_, by simp, h⟩
  by_cases g4 : ∃ L ∈ ([[18364551, 264519714], [944178720, 285247740], [18364551], [944178720]] : List (List ℕ)), pat L
  · refine h4 d b bd rev tri anti isl fit gr ?_ g4
    intro L hL h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
    · exact g3 ⟨_, by simp, h⟩
    · exact g3 ⟨_, by simp, h⟩
    · exact g3 ⟨_, by simp, h⟩
    · exact g3 ⟨_, by simp, h⟩
    · exact g3 ⟨_, by simp, h⟩
    · exact g3 ⟨_, by simp, h⟩
  exfalso
  have per : ∀ x t, b x (t + 30) = b x t := by
    intro x t
    rw [show t + 30 = t + 15 + 15 by ring, anti, anti, Bool.not_not]
  have sh : ∀ (c m s : ℕ), s < 30 → (∀ t < 30, m.testBit t = c.testBit ((s + t) % 30)) →
      (∃ x, ∃ r < 30, ∀ t < 30, (b x (r + t) && b x (r + t + 1)) = c.testBit t) → pat [m] := by
    rintro c m s hs hm ⟨x, r, hr, h⟩
    refine ⟨(r + s) % 30, Nat.mod_lt _ (by norm_num), fun k hk => ⟨x, fun t ht => ?_⟩⟩
    rw [List.mem_singleton.mp hk, hm t ht, ← h _ (Nat.mod_lt _ (by norm_num))]
    have p : ∀ q u, b x (u + 30 * q) = b x u := by
      intro q
      induction q with
      | zero => intro u; rfl
      | succ q ih => intro u; rw [show u + 30 * (q + 1) = u + 30 * q + 30 by ring, per, ih]
    have e1 : ∀ u v : ℕ, u % 30 = v % 30 → b x u = b x v := by
      intro u v huv
      rw [← Nat.mod_add_div u 30, ← Nat.mod_add_div v 30, p, p, huv]
    rw [e1 ((r + s) % 30 + t) (r + (s + t) % 30) (by omega),
      e1 ((r + s) % 30 + t + 1) (r + (s + t) % 30 + 1) (by omega)]
  obtain ⟨c, hc, h⟩ := ex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact g3 ⟨[17053923], by simp, sh _ _ 0 (by norm_num) (by decide +kernel) h⟩
  · exact g3 ⟨[835127328], by simp, sh _ _ 19 (by norm_num) (by decide +kernel) h⟩
  · exact g4 ⟨[18364551], by simp, sh _ _ 0 (by norm_num) (by decide +kernel) h⟩
  · exact g4 ⟨[944178720], by simp, sh _ _ 14 (by norm_num) (by decide +kernel) h⟩

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2
