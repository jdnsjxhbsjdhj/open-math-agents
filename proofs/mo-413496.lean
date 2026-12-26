import OMAStatements.S_mo_413496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_413496.main := by
  intro a b hb hab p1 p2 p3 p4
  constructor
  · rintro ⟨k, m1, m2, m3, m4, hk, h1, h2, i1, i2, i3, i4⟩
    have h3 : k * b < k * a := Nat.mul_lt_mul_of_pos_left hab hk
    have h4 : 0 < k * b := Nat.mul_pos hk hb
    constructor
    · by_cases h : m1 = 0
      · exact Or.inr (i2 (by omega))
      · exact Or.inl (i1 h)
    · by_cases h : m3 = 0
      · exact Or.inr (i4 (by omega))
      · exact Or.inl (i3 h)
  · rintro ⟨h | h, h' | h'⟩
    · exact ⟨1, a, 0, b, 0, by omega, by omega, by omega, fun _ => h, by simp, fun _ => h', by simp⟩
    · exact ⟨1, a - b, 0, 0, b, by omega, by omega, by omega, fun _ => h, by simp, by simp, fun _ => h'⟩
    · exact ⟨1, 0, a, b, 0, by omega, by omega, by omega, by simp, fun _ => h, fun _ => h', by simp⟩
    · exact ⟨1, 0, a - b, 0, b, by omega, by omega, by omega, by simp, fun _ => h, by simp, fun _ => h'⟩
