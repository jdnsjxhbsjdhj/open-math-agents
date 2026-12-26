import OMAReductions.R_oeis_a230515_R1_H1_R1

namespace OMA.P_oeis_a230515_R1_H1_R1_H1

private def isKnownTerm : ℕ → Bool
  | 2 => true
  | 3 => true
  | 5 => true
  | 6 => true
  | 9 => true
  | 11 => true
  | 15 => true
  | 20 => true
  | 38 => true
  | 39 => true
  | 45 => true
  | 48 => true
  | 50 => true
  | 54 => true
  | 59 => true
  | 93 => true
  | 126 => true
  | 131 => true
  | 144 => true
  | 149 => true
  | 153 => true
  | 174 => true
  | 176 => true
  | 218 => true
  | 231 => true
  | 236 => true
  | 240 => true
  | 246 => true
  | 248 => true
  | 263 => true
  | 285 => true
  | 306 => true
  | 309 => true
  | _ => false

private theorem isKnownTerm_sound {t : ℕ} (h : isKnownTerm t = true) :
    OMA.S_oeis_a230515.IsTerm t := by
  unfold isKnownTerm at h
  split at h <;> first | contradiction | norm_num [OMA.S_oeis_a230515.IsTerm]

private def checkList : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | target, (x, y, z) :: rest =>
    (x + y + z == target) && isKnownTerm x && isKnownTerm y && isKnownTerm z &&
      checkList (target + 2) rest

private theorem checkList_spec :
    ∀ (l : List (ℕ × ℕ × ℕ)) (target k : ℕ),
      checkList target l = true → k < l.length →
      ∃ x y z : ℕ, x + y + z = target + 2 * k ∧
        OMA.S_oeis_a230515.IsTerm x ∧
        OMA.S_oeis_a230515.IsTerm y ∧
        OMA.S_oeis_a230515.IsTerm z
  | [], _, _, _, hk => by simp at hk
  | (x, y, z) :: rest, target, 0, h, _ => by
    simp only [checkList, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hsum, hx⟩, hy⟩, hz⟩, _⟩
    exact ⟨x, y, z, by omega, isKnownTerm_sound hx, isKnownTerm_sound hy, isKnownTerm_sound hz⟩
  | (x, y, z) :: rest, target, k + 1, h, hk => by
    simp only [checkList, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    obtain ⟨a, b, c, hsum, ha, hb, hc⟩ := checkList_spec rest (target + 2) k h.2 hk
    exact ⟨a, b, c, by omega, ha, hb, hc⟩

private def triples0 : List (ℕ × ℕ × ℕ) := [(2, 3, 11), (2, 5, 11), (2, 3, 15), (2, 5, 15), (2, 2, 20), (2, 9, 15), (2, 6, 20), (5, 5, 20), (2, 15, 15), (3, 11, 20), (5, 11, 20), (3, 15, 20), (5, 15, 20), (2, 2, 38), (2, 3, 39), (2, 5, 39), (3, 6, 39), (2, 3, 45), (2, 2, 48), (2, 2, 50), (2, 6, 48), (2, 2, 54), (2, 20, 38), (2, 6, 54), (2, 3, 59), (2, 5, 59), (3, 6, 59), (2, 9, 59), (2, 11, 59), (5, 15, 54), (2, 15, 59), (2, 38, 38), (2, 39, 39), (3, 20, 59), (5, 20, 59), (2, 39, 45), (2, 38, 48), (2, 38, 50), (2, 45, 45), (2, 38, 54)]
private def triples1 : List (ℕ × ℕ × ℕ) := [(3, 39, 54), (2, 3, 93), (2, 5, 93), (2, 50, 50), (2, 9, 93), (2, 11, 93), (6, 9, 93), (2, 15, 93), (3, 50, 59), (5, 50, 59), (3, 20, 93), (5, 20, 93), (2, 59, 59), (9, 20, 93), (6, 59, 59), (38, 38, 50), (15, 20, 93), (2, 2, 126), (3, 3, 126), (2, 6, 126), (2, 3, 131), (2, 5, 131), (2, 45, 93), (2, 9, 131), (2, 11, 131), (3, 50, 93), (2, 2, 144), (3, 3, 144), (2, 6, 144), (2, 3, 149), (2, 5, 149), (2, 3, 153), (2, 5, 153), (2, 11, 149), (2, 9, 153), (2, 11, 153), (3, 39, 126), (2, 15, 153), (2, 39, 131), (3, 45, 126)]
private def triples2 : List (ℕ × ℕ × ℕ) := [(2, 48, 126), (2, 2, 174), (2, 2, 176), (2, 6, 174), (2, 6, 176), (3, 9, 174), (2, 93, 93), (2, 39, 149), (2, 59, 131), (2, 39, 153), (2, 20, 174), (2, 20, 176), (2, 45, 153), (3, 50, 149), (3, 48, 153), (3, 50, 153), (5, 50, 153), (2, 59, 149), (5, 54, 153), (2, 38, 174), (2, 38, 176), (3, 39, 176), (5, 39, 176), (2, 2, 218), (2, 48, 174), (2, 6, 218), (2, 50, 176), (2, 54, 174), (2, 54, 176), (5, 11, 218), (2, 3, 231), (2, 5, 231), (2, 2, 236), (2, 9, 231), (2, 2, 240), (3, 3, 240), (2, 6, 240), (2, 2, 246), (2, 2, 248), (2, 6, 246)]
private def triples3 : List (ℕ × ℕ × ℕ) := [(2, 6, 248), (2, 20, 236), (3, 9, 248), (2, 20, 240), (2, 131, 131), (3, 15, 248), (2, 3, 263), (2, 5, 263), (2, 39, 231), (2, 9, 263), (2, 11, 263), (2, 45, 231), (2, 15, 263), (2, 131, 149), (3, 45, 236), (2, 38, 246), (2, 38, 248), (2, 3, 285), (2, 5, 285), (3, 6, 285), (2, 9, 285), (2, 11, 285), (2, 50, 248), (2, 15, 285), (2, 39, 263), (5, 38, 263), (2, 153, 153), (2, 2, 306), (3, 3, 306), (2, 3, 309), (2, 5, 309)]

private theorem ok0 : checkList 16 triples0 = true ∧ triples0.length = 40 := by decide
private theorem ok1 : checkList 96 triples1 = true ∧ triples1.length = 40 := by decide
private theorem ok2 : checkList 176 triples2 = true ∧ triples2.length = 40 := by decide
private theorem ok3 : checkList 256 triples3 = true ∧ triples3.length = 31 := by decide

private theorem main : OMA.R_oeis_a230515_R1_H1_R1.H1 := by
  intro n hlo hhi heven
  obtain ⟨m, rfl⟩ := heven
  by_cases h1 : m - 8 < 40
  · obtain ⟨x, y, z, hsum, hx, hy, hz⟩ :=
      checkList_spec triples0 16 (m - 8) ok0.1 (by rw [ok0.2]; exact h1)
    exact ⟨x, y, z, by omega, hx, hy, hz⟩
  · by_cases h2 : m - 8 < 80
    · obtain ⟨x, y, z, hsum, hx, hy, hz⟩ :=
        checkList_spec triples1 96 (m - 48) ok1.1 (by rw [ok1.2]; omega)
      exact ⟨x, y, z, by omega, hx, hy, hz⟩
    · by_cases h3 : m - 8 < 120
      · obtain ⟨x, y, z, hsum, hx, hy, hz⟩ :=
          checkList_spec triples2 176 (m - 88) ok2.1 (by rw [ok2.2]; omega)
        exact ⟨x, y, z, by omega, hx, hy, hz⟩
      · obtain ⟨x, y, z, hsum, hx, hy, hz⟩ :=
          checkList_spec triples3 256 (m - 128) ok3.1 (by rw [ok3.2]; omega)
        exact ⟨x, y, z, by omega, hx, hy, hz⟩

end OMA.P_oeis_a230515_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a230515_R1_H1_R1.H1 :=
  OMA.P_oeis_a230515_R1_H1_R1_H1.main
