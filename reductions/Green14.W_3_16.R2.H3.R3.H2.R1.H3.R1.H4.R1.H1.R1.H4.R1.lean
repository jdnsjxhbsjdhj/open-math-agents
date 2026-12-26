import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Level-1 balanced 4-way split of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4` (`i = 3, w = 1`, `c 94 = c 82 = c 85 = false`). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1

/-- Mid-level sub-case H1 of `i = 3, w = 1, H4`. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,false),(100,true),(99,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Mid-level sub-case H2 of `i = 3, w = 1, H4`. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,true)],
      [(106,false),(100,true),(99,true)],
      [(106,false),(100,false),(88,false),(130,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Mid-level sub-case H3 of `i = 3, w = 1, H4`. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,false),(100,false),(88,true)],
      [(106,false),(100,false),(88,false),(130,false),(136,true),(115,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Mid-level sub-case H4 of `i = 3, w = 1, H4`. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,false),(100,false),(88,false),(130,false),(136,true),(115,true)],
      [(106,false),(100,false),(88,false),(130,false),(136,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 c hcent h94 h82 h85 hav
  obtain ⟨h113, h124, hne, hw⟩ := hcent
  have h110 : c 110 = true := hw 0 (by decide)
  have h111 : c 111 = false := hw 1 (by decide)
  have h112 : c 112 = false := hw 2 (by decide)
  have h127 : c 127 = false := by
    have h := hne 0 (by decide); rw [h110] at h; cases hx : c 127 <;> simp_all
  have h126 : c 126 = true := by
    have h := hne 1 (by decide); rw [h111] at h; cases hx : c 126 <;> simp_all
  have h125 : c 125 = true := by
    have h := hne 2 (by decide); rw [h112] at h; cases hx : c 125 <;> simp_all
  cases e106 : c 106 with
  | true =>
    refine h2 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,true)], by simp, ?_⟩
    intro q hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    · exact e106
  | false =>
    cases e100 : c 100 with
    | true =>
      cases e99 : c 99 with
      | true =>
        refine h2 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,true),(99,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact e106
        · exact e100
        · exact e99
      | false =>
        refine h1 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,true),(99,false)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact e106
        · exact e100
        · exact e99
    | false =>
      cases e88 : c 88 with
      | true =>
        refine h3 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact e106
        · exact e100
        · exact e88
      | false =>
        cases e130 : c 130 with
        | true =>
          refine h2 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,false),(130,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact e106
          · exact e100
          · exact e88
          · exact e130
        | false =>
          cases e136 : c 136 with
          | true =>
            cases e115 : c 115 with
            | true =>
              refine h4 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,false),(130,false),(136,true),(115,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
              · exact e106
              · exact e100
              · exact e88
              · exact e130
              · exact e136
              · exact e115
            | false =>
              refine h3 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,false),(130,false),(136,true),(115,false)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
              · exact e106
              · exact e100
              · exact e88
              · exact e130
              · exact e136
              · exact e115
          | false =>
            refine h4 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,false),(130,false),(136,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact e106
            · exact e100
            · exact e88
            · exact e130
            · exact e136

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
