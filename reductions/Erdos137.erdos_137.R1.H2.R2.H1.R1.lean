import OMAReductions.R_Erdos137_erdos_137_R1_H2_R2

namespace OMA.R_Erdos137_erdos_137_R1_H2_R2_H1_R1

/-- Search along a Pell orbit for a square times a cube up to powers of two
one below the scaled square. For each scale the least nontrivial Pell
solution fixes the orbit before the index is chosen. -/
def H1 : Prop :=
  ∃ f d t : ℕ, IsLeast {s : ℕ | 1 < s ∧ ∃ v : ℕ,
      s ^ 2 = 1 + 8 * (2 ^ f * d ^ 3) * v ^ 2} t ∧
    ∃ u : ℕ, t ^ 2 = 1 + 8 * (2 ^ f * d ^ 3) * u ^ 2 ∧
    ∃ y : ℕ → ℕ, y 0 = 0 ∧ y 1 = 1 ∧
    (∀ k : ℕ, y (k + 2) = 2 * t * y (k + 1) - y k) ∧
    ∃ n e a b : ℕ, 0 < a ∧ 0 < b ∧
      (2 ^ f * d ^ 3) * (u * y n) ^ 2 = 1 + 2 ^ e * a ^ 2 * b ^ 3

/-- Cassini identity for the normalized sequence. This follows by induction
using monotonicity to remove the truncated subtraction in the recurrence. -/
def H2 : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ y : ℕ → ℕ, y 0 = 0 → y 1 = 1 →
    (∀ k : ℕ, y (k + 2) = 2 * t * y (k + 1) - y k) → ∀ n : ℕ,
    y (n + 1) ^ 2 + y n ^ 2 = 2 * t * y (n + 1) * y n + 1

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_R1_H2_R2.H1 := by
  rintro ⟨f, d, t, least, u, ht, y, hy0, hy1, recY, n, e, a, b, ha, hb, hit⟩ cassini
  have htpos : 1 ≤ t := Nat.le_of_lt least.1.1
  have hc := cassini t htpos y hy0 hy1 recY n
  let m := 2 ^ e * a ^ 2 * b ^ 3
  change (2 ^ f * d ^ 3) * (u * y n) ^ 2 = 1 + m at hit
  have hm : m + 1 = 2 ^ f * (u * y n) ^ 2 * d ^ 3 := by
    calc
      m + 1 = 1 + m := Nat.add_comm _ _
      _ = _ := by rw [← hit]; ring
  refine ⟨m, by unfold m; positivity, ?_, ⟨e, a, b, rfl⟩, ⟨f, u * y n, d, hm⟩⟩
  have hsum : y (n + 1) ^ 2 + (t * y n) ^ 2 =
      2 * y (n + 1) * (t * y n) + (8 * m + 9) := by
    rw [mul_pow, ht]
    linear_combination hc + 8 * hit
  rcases le_total (t * y n) (y (n + 1)) with h | h
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    refine ⟨r, ?_⟩
    rw [hr] at hsum
    linear_combination -hsum
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    refine ⟨r, ?_⟩
    rw [hr] at hsum
    linear_combination -hsum

end OMA.R_Erdos137_erdos_137_R1_H2_R2_H1_R1
