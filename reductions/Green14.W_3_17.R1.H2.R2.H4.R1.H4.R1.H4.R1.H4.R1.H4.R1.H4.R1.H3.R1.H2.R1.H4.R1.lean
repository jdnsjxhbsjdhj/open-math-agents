import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split by the reflection `x ↦ 278 - x`, which keeps the red cells 128 and 150 and the blue cell 139.
Pair k is `(139 - k, 139 + k)`. At the innermost pair that is not blue on both sides, the pair is red on both sides, or
unequal; in the second case a reflection makes `139 - k` red. Pairs 1 to 8 cannot all be blue. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1

/-- An avoiding colouring cannot extend a listed one: pair 5 unequal, or the innermost red pair is one of 2 to 8. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true)],
      [(128, true), (137, true), (138, false), (139, false), (140, false), (141, true), (150, true)],
      [(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, true), (150, true)],
      [(128, true), (135, true), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, true), (150, true)],
      [(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, true), (150, true)],
      [(128, true), (133, true), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, true), (150, true)],
      [(128, true), (132, true), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, true), (150, true)],
      [(128, true), (131, true), (132, false), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, false), (147, true), (150, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- An avoiding colouring cannot extend a listed one: pair 1 unequal: 138 blue, 140 red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (138, false), (139, false), (140, true), (150, true), (278, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- An avoiding colouring cannot extend a listed one: pair 2, 6, 7 or 8 is the innermost unequal pair. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (137, true), (138, false), (139, false), (140, false), (141, false), (150, true)],
      [(128, true), (133, true), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (150, true)],
      [(128, true), (132, true), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, false), (150, true)],
      [(128, true), (131, true), (132, false), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, false), (147, false), (150, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- An avoiding colouring cannot extend a listed one: pair 3 or 4 is the innermost unequal pair. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (150, true)],
      [(128, true), (135, true), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (150, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

private lemma mirror_avoid {c : ℕ → Bool}
    (h : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) :
    ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (278 - (a + t * d)) = b := by
  intro b a d hd ha hc
  let L : ℕ := if b then 2 else 16
  change a + L * d < 279 at ha
  change ∀ t : ℕ, t ≤ L → c (278 - (a + t * d)) = b at hc
  let a' : ℕ := 278 - (a + L * d)
  have ha' : a' + (a + L * d) = 278 := by dsimp [a']; omega
  apply h b a' d hd (by change a' + L * d < 279; omega)
  intro t ht
  change t ≤ L at ht
  have hmul : (L - t) * d + t * d = L * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  rw [show a' + t * d = 278 - (a + (L - t) * d) by omega]
  exact hc (L - t) (by omega)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 c hc ha _ _
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have w128 : c 128 = true := hq (128, true) (by decide)
  have w138 : c 138 = false := hq (138, false) (by decide)
  have w139 : c 139 = false := hq (139, false) (by decide)
  have w150 : c 150 = true := hq (150, true) (by decide)
  have w278 : c 278 = false := hq (278, false) (by decide)
  cases w140 : c 140 with
  | true =>
    exact h2 c ⟨[(128, true), (138, false), (139, false), (140, true), (150, true), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w138, w139, w140, w150, w278, and_self]⟩ ha
  | false =>
    let e : ℕ → Bool := fun x => c (278 - x)
    have he := mirror_avoid ha
    have m128 : e 128 = true := w150
    have m150 : e 150 = true := w128
    have m139 : e 139 = false := w139
    have m138 : e 138 = false := w140
    have m140 : e 140 = false := w138
    cases w137 : c 137 with
    | true =>
      cases w141 : c 141 with
      | true => exact h1 c ⟨[(128, true), (137, true), (138, false), (139, false), (140, false), (141, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w137, w138, w139, w140, w141, w150, and_self]⟩ ha
      | false => exact h3 c ⟨[(128, true), (137, true), (138, false), (139, false), (140, false), (141, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w137, w138, w139, w140, w141, w150, and_self]⟩ ha
    | false =>
      cases w141 : c 141 with
      | true =>
        have m137 : e 137 = true := w141
        have m141 : e 141 = false := w137
        exact h3 e ⟨[(128, true), (137, true), (138, false), (139, false), (140, false), (141, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, m128, m137, m138, m139, m140, m141, m150, and_self]⟩ he
      | false =>
        have m137 : e 137 = false := w141
        have m141 : e 141 = false := w137
        cases w136 : c 136 with
        | true =>
          cases w142 : c 142 with
          | true => exact h1 c ⟨[(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w136, w137, w138, w139, w140, w141, w142, w150, and_self]⟩ ha
          | false => exact h4 c ⟨[(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w136, w137, w138, w139, w140, w141, w142, w150, and_self]⟩ ha
        | false =>
          cases w142 : c 142 with
          | true =>
            have m136 : e 136 = true := w142
            have m142 : e 142 = false := w136
            exact h4 e ⟨[(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, m128, m136, m137, m138, m139, m140, m141, m142, m150, and_self]⟩ he
          | false =>
            have m136 : e 136 = false := w142
            have m142 : e 142 = false := w136
            cases w135 : c 135 with
            | true =>
              cases w143 : c 143 with
              | true => exact h1 c ⟨[(128, true), (135, true), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w135, w136, w137, w138, w139, w140, w141, w142, w143, w150, and_self]⟩ ha
              | false => exact h4 c ⟨[(128, true), (135, true), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w135, w136, w137, w138, w139, w140, w141, w142, w143, w150, and_self]⟩ ha
            | false =>
              cases w143 : c 143 with
              | true =>
                have m135 : e 135 = true := w143
                have m143 : e 143 = false := w135
                exact h4 e ⟨[(128, true), (135, true), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, m128, m135, m136, m137, m138, m139, m140, m141, m142, m143, m150, and_self]⟩ he
              | false =>
                have m135 : e 135 = false := w143
                have m143 : e 143 = false := w135
                cases w134 : c 134 with
                | true =>
                  cases w144 : c 144 with
                  | true => exact h1 c ⟨[(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w150, and_self]⟩ ha
                  | false => exact h1 c ⟨[(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w150, and_self]⟩ ha
                | false =>
                  cases w144 : c 144 with
                  | true =>
                    have m134 : e 134 = true := w144
                    have m144 : e 144 = false := w134
                    exact h1 e ⟨[(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, m128, m134, m135, m136, m137, m138, m139, m140, m141, m142, m143, m144, m150, and_self]⟩ he
                  | false =>
                    have m134 : e 134 = false := w144
                    have m144 : e 144 = false := w134
                    cases w133 : c 133 with
                    | true =>
                      cases w145 : c 145 with
                      | true => exact h1 c ⟨[(128, true), (133, true), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w133, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w145, w150, and_self]⟩ ha
                      | false => exact h3 c ⟨[(128, true), (133, true), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w133, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w145, w150, and_self]⟩ ha
                    | false =>
                      cases w145 : c 145 with
                      | true =>
                        have m133 : e 133 = true := w145
                        have m145 : e 145 = false := w133
                        exact h3 e ⟨[(128, true), (133, true), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, m128, m133, m134, m135, m136, m137, m138, m139, m140, m141, m142, m143, m144, m145, m150, and_self]⟩ he
                      | false =>
                        have m133 : e 133 = false := w145
                        have m145 : e 145 = false := w133
                        cases w132 : c 132 with
                        | true =>
                          cases w146 : c 146 with
                          | true => exact h1 c ⟨[(128, true), (132, true), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w132, w133, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w145, w146, w150, and_self]⟩ ha
                          | false => exact h3 c ⟨[(128, true), (132, true), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w132, w133, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w145, w146, w150, and_self]⟩ ha
                        | false =>
                          cases w146 : c 146 with
                          | true =>
                            have m132 : e 132 = true := w146
                            have m146 : e 146 = false := w132
                            exact h3 e ⟨[(128, true), (132, true), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, m128, m132, m133, m134, m135, m136, m137, m138, m139, m140, m141, m142, m143, m144, m145, m146, m150, and_self]⟩ he
                          | false =>
                            have m132 : e 132 = false := w146
                            have m146 : e 146 = false := w132
                            cases w131 : c 131 with
                            | true =>
                              cases w147 : c 147 with
                              | true => exact h1 c ⟨[(128, true), (131, true), (132, false), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, false), (147, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w131, w132, w133, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w145, w146, w147, w150, and_self]⟩ ha
                              | false => exact h3 c ⟨[(128, true), (131, true), (132, false), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, false), (147, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w131, w132, w133, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w145, w146, w147, w150, and_self]⟩ ha
                            | false =>
                              cases w147 : c 147 with
                              | true =>
                                have m131 : e 131 = true := w147
                                have m147 : e 147 = false := w131
                                exact h3 e ⟨[(128, true), (131, true), (132, false), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, false), (147, false), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, m128, m131, m132, m133, m134, m135, m136, m137, m138, m139, m140, m141, m142, m143, m144, m145, m146, m147, m150, and_self]⟩ he
                              | false =>
                                have m131 : e 131 = false := w147
                                have m147 : e 147 = false := w131
                                apply ha false 131 1 (by decide) (by decide)
                                intro t ht
                                have ht' : t ≤ 16 := ht
                                interval_cases t <;> assumption

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
