import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Level-2 balanced 4-way split of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1` into four `reject3` leaves. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1

/-- Leaf sub-case H1 of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1`. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,false),(100,true),(99,false),(92,true)],
      [(106,false),(100,true),(99,false),(92,false),(134,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Leaf sub-case H2 of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1`. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,false),(100,true),(99,false),(92,false),(134,false),(141,true)],
      [(106,false),(100,true),(99,false),(92,false),(134,false),(141,false),(148,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Leaf sub-case H3 of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1`. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,false),(100,true),(99,false),(92,false),(134,false),(141,false),(148,false),(155,true)],
      [(106,false),(100,true),(99,false),(92,false),(134,false),(141,false),(148,false),(155,false),(162,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Leaf sub-case H4 of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1`. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,false),(100,true),(99,false),(92,false),(134,false),(141,false),(148,false),(155,false),(162,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  subst hFmem
  cases e92 : c 92 with
  | true =>
    refine h1 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,true),(99,false),(92,true)], by simp, ?_⟩
    intro q hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hq (106, false) (by simp)
    · exact hq (100, true) (by simp)
    · exact hq (99, false) (by simp)
    · exact e92
  | false =>
    cases e134 : c 134 with
    | true =>
      refine h1 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,true),(99,false),(92,false),(134,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact hq (106, false) (by simp)
      · exact hq (100, true) (by simp)
      · exact hq (99, false) (by simp)
      · exact e92
      · exact e134
    | false =>
      cases e141 : c 141 with
      | true =>
        refine h2 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,true),(99,false),(92,false),(134,false),(141,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (106, false) (by simp)
        · exact hq (100, true) (by simp)
        · exact hq (99, false) (by simp)
        · exact e92
        · exact e134
        · exact e141
      | false =>
        cases e148 : c 148 with
        | true =>
          refine h2 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,true),(99,false),(92,false),(134,false),(141,false),(148,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (106, false) (by simp)
          · exact hq (100, true) (by simp)
          · exact hq (99, false) (by simp)
          · exact e92
          · exact e134
          · exact e141
          · exact e148
        | false =>
          cases e155 : c 155 with
          | true =>
            refine h3 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,true),(99,false),(92,false),(134,false),(141,false),(148,false),(155,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (106, false) (by simp)
            · exact hq (100, true) (by simp)
            · exact hq (99, false) (by simp)
            · exact e92
            · exact e134
            · exact e141
            · exact e148
            · exact e155
          | false =>
            cases e162 : c 162 with
            | true =>
              refine h3 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,true),(99,false),(92,false),(134,false),(141,false),(148,false),(155,false),(162,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hq (106, false) (by simp)
              · exact hq (100, true) (by simp)
              · exact hq (99, false) (by simp)
              · exact e92
              · exact e134
              · exact e141
              · exact e148
              · exact e155
              · exact e162
            | false =>
              refine h4 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,true),(99,false),(92,false),(134,false),(141,false),(148,false),(155,false),(162,false)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hq (106, false) (by simp)
              · exact hq (100, true) (by simp)
              · exact hq (99, false) (by simp)
              · exact e92
              · exact e134
              · exact e141
              · exact e148
              · exact e155
              · exact e162

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
