import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have w128 : c 128 = true := hq (128, true) (by decide)
  have w129 : c 129 = false := hq (129, false) (by decide)
  have w130 : c 130 = false := hq (130, false) (by decide)
  have w131 : c 131 = false := hq (131, false) (by decide)
  have w147 : c 147 = false := hq (147, false) (by decide)
  have w148 : c 148 = true := hq (148, true) (by decide)
  have w149 : c 149 = true := hq (149, true) (by decide)
  have w150 : c 150 = false := hq (150, false) (by decide)
  have w142 : c 142 = false := hq (142, false) (by decide)
  have w144 : c 144 = false := hq (144, false) (by decide)
  have w132 : c 132 = false := hq (132, false) (by decide)
  have w141 : c 141 = false := hq (141, false) (by decide)
  have w153 : c 153 = false := hq (153, false) (by decide)
  have w135 : c 135 = false := hq (135, false) (by decide)
  have w126 : c 126 = true := hq (126, true) (by decide)
  have w140 : c 140 = false := hq (140, false) (by decide)
  have w139 : c 139 = false := hq (139, false) (by decide)
  have w145 : c 145 = false := hq (145, false) (by decide)
  have w143 : c 143 = false := hq (143, false) (by decide)
  have w136 : c 136 = false := hq (136, false) (by decide)
  have w119 : c 119 = true := hq (119, true) (by decide)
  have w127 : c 127 = false := by
    cases hp : c 127 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 126 1 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact w126
      · exact hp
      · exact w128
  have w124 : c 124 = false := by
    cases hp : c 124 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 124 2 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact hp
      · exact w126
      · exact w128
  have w112 : c 112 = false := by
    cases hp : c 112 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 112 7 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact hp
      · exact w119
      · exact w126
  have w133 : c 133 = false := by
    cases hp : c 133 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 119 7 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact w119
      · exact w126
      · exact hp
  have w110 : c 110 = false := by
    cases hp : c 110 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 110 9 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact hp
      · exact w119
      · exact w128
  have w137 : c 137 = false := by
    cases hp : c 137 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 119 9 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact w119
      · exact w128
      · exact hp
  have w138 : c 138 = false := by
    cases hp : c 138 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 128 10 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact w128
      · exact hp
      · exact w148
  have w134 : c 134 = false := by
    cases hp : c 134 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 119 15 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact w119
      · exact hp
      · exact w149
  have w108 : c 108 = false := by
    cases hp : c 108 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 108 20 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact hp
      · exact w128
      · exact w148
  have w168 : c 168 = false := by
    cases hp : c 168 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 128 20 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact w128
      · exact w148
      · exact hp
  have w107 : c 107 = false := by
    cases hp : c 107 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 107 21 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact hp
      · exact w128
      · exact w149
  have w170 : c 170 = false := by
    cases hp : c 170 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 128 21 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact w128
      · exact w149
      · exact hp
  have w104 : c 104 = false := by
    cases hp : c 104 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 104 22 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact hp
      · exact w126
      · exact w148
  have w103 : c 103 = false := by
    cases hp : c 103 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 103 23 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact hp
      · exact w126
      · exact w149
  have w172 : c 172 = false := by
    cases hp : c 172 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 126 23 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact w126
      · exact w149
      · exact hp
  have w90 : c 90 = false := by
    cases hp : c 90 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 90 29 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact hp
      · exact w119
      · exact w148
  have w177 : c 177 = false := by
    cases hp : c 177 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 119 29 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact w119
      · exact w148
      · exact hp
  have w89 : c 89 = false := by
    cases hp : c 89 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 89 30 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact hp
      · exact w119
      · exact w149
  have w179 : c 179 = false := by
    cases hp : c 179 with
    | false => rfl
    | true =>
      exfalso
      apply ha true 119 30 (by decide) (by decide)
      intro t ht
      change t ≤ 2 at ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact w119
      · exact w149
      · exact hp
  apply ha false 129 1 (by decide) (by decide)
  intro t ht
  change t ≤ 16 at ht
  interval_cases t
  · exact w129
  · exact w130
  · exact w131
  · exact w132
  · exact w133
  · exact w134
  · exact w135
  · exact w136
  · exact w137
  · exact w138
  · exact w139
  · exact w140
  · exact w141
  · exact w142
  · exact w143
  · exact w144
  · exact w145
