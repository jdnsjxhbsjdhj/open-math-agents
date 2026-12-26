import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Level-2 balanced 4-way split of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4` into four `reject3` leaves. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1

/-- Leaf sub-case H1 of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4`. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,false),(100,false),(88,false),(130,false),(136,true),(115,true)],
      [(106,false),(100,false),(88,false),(130,false),(136,false),(148,true),(109,false),(115,false),(103,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Leaf sub-case H2 of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4`. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,false),(100,false),(88,false),(130,false),(136,false),(148,true),(109,true)],
      [(106,false),(100,false),(88,false),(130,false),(136,false),(148,true),(109,false),(115,true)],
      [(106,false),(100,false),(88,false),(130,false),(136,false),(148,true),(109,false),(115,false),(103,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Leaf sub-case H3 of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4`. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,false),(100,false),(88,false),(130,false),(136,false),(148,false),(154,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Leaf sub-case H4 of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4`. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b) →
    c 110 = true → c 127 = false → c 111 = false → c 126 = true →
    c 112 = false → c 125 = true → c 113 = false → c 124 = false →
    c 94 = false → c 82 = false → c 85 = false →
    (∃ F ∈ ([
      [(106,false),(100,false),(88,false),(130,false),(136,false),(148,false),(154,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl
  · refine h1 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,false),(130,false),(136,true),(115,true)], by simp, ?_⟩
    intro q hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hq (106, false) (by simp)
    · exact hq (100, false) (by simp)
    · exact hq (88, false) (by simp)
    · exact hq (130, false) (by simp)
    · exact hq (136, true) (by simp)
    · exact hq (115, true) (by simp)
  · cases e148 : c 148 with
    | true =>
      cases e109 : c 109 with
      | true =>
        refine h2 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,false),(130,false),(136,false),(148,true),(109,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (106, false) (by simp)
        · exact hq (100, false) (by simp)
        · exact hq (88, false) (by simp)
        · exact hq (130, false) (by simp)
        · exact hq (136, false) (by simp)
        · exact e148
        · exact e109
      | false =>
        cases e115 : c 115 with
        | true =>
          refine h2 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,false),(130,false),(136,false),(148,true),(109,false),(115,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (106, false) (by simp)
          · exact hq (100, false) (by simp)
          · exact hq (88, false) (by simp)
          · exact hq (130, false) (by simp)
          · exact hq (136, false) (by simp)
          · exact e148
          · exact e109
          · exact e115
        | false =>
          cases e103 : c 103 with
          | true =>
            refine h2 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,false),(130,false),(136,false),(148,true),(109,false),(115,false),(103,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (106, false) (by simp)
            · exact hq (100, false) (by simp)
            · exact hq (88, false) (by simp)
            · exact hq (130, false) (by simp)
            · exact hq (136, false) (by simp)
            · exact e148
            · exact e109
            · exact e115
            · exact e103
          | false =>
            refine h1 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,false),(130,false),(136,false),(148,true),(109,false),(115,false),(103,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (106, false) (by simp)
            · exact hq (100, false) (by simp)
            · exact hq (88, false) (by simp)
            · exact hq (130, false) (by simp)
            · exact hq (136, false) (by simp)
            · exact e148
            · exact e109
            · exact e115
            · exact e103
    | false =>
      cases e154 : c 154 with
      | true =>
        refine h3 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,false),(130,false),(136,false),(148,false),(154,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (106, false) (by simp)
        · exact hq (100, false) (by simp)
        · exact hq (88, false) (by simp)
        · exact hq (130, false) (by simp)
        · exact hq (136, false) (by simp)
        · exact e148
        · exact e154
      | false =>
        refine h4 c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 ⟨[(106,false),(100,false),(88,false),(130,false),(136,false),(148,false),(154,false)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (106, false) (by simp)
        · exact hq (100, false) (by simp)
        · exact hq (88, false) (by simp)
        · exact hq (130, false) (by simp)
        · exact hq (136, false) (by simp)
        · exact e148
        · exact e154

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
