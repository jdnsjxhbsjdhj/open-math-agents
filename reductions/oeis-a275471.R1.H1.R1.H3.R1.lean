import OMAReductions.R_oeis_a275471_R1_H1_R1

/-! For odd n = 4^a (8b + 7) + 1 with a ≥ 3 and n ≠ 449, exponent k = 2 reduces the goal
directly to representing n - 16 = 4^a (8b + 7) - 15 by the ternary quadratic form
z^2 + 32 (u^2 + v^2), via the same-parity coordinates (|u - v|, u + v).
Splitting at a = 3 isolates the unique excluded value b = 0 (n = 449, n - 16 = 433):
H1 covers a = 3, b ≥ 1 (reindexed as 512b + 945 ≡ 177 mod 256), and H2 covers a ≥ 4
(4^a (8b + 7) - 15 ≡ 241 mod 256, with no excluded values). -/

namespace OMA.R_oeis_a275471_R1_H1_R1_H3_R1

open OMA.S_oeis_a275471

/-- The a = 3, b ≥ 1 slice (reindexed via b ↦ b + 1): n - 16 = 512b + 945 is
represented by z^2 + 32 (u^2 + v^2). The value b_orig = 0 (n = 449) is excluded. -/
def H1 : Prop := ∀ b : ℕ, ∃ u v z : ℕ,
  512 * b + 945 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)

/-- The exception-free a ≥ 4 slice: n - 16 = 4^a (8b + 7) - 15 is represented by
z^2 + 32 (u^2 + v^2), written without natural subtraction. -/
def H2 : Prop := ∀ a b : ℕ, 4 ≤ a → ∃ u v z : ℕ,
  4 ^ a * (8 * b + 7) = z ^ 2 + 32 * (u ^ 2 + v ^ 2) + 15

/-- Ordered same-parity coordinates |u - v| and u + v satisfy
4^2 (1 + |u - v|^2 + (u + v)^2) + z^2 = 16 + z^2 + 32 (u^2 + v^2). -/
theorem of_norm_two {n z : ℕ} (u v : ℕ)
    (h : n = z ^ 2 + 32 * (u ^ 2 + v ^ 2) + 16) :
    ∃ x y : ℕ, P n 2 x y z := by
  wlog huv : u ≤ v generalizing u v
  · apply this v u (by simpa only [add_comm (v ^ 2) (u ^ 2)] using h) (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  exact ⟨d, u + (u + d), by omega, by omega, by rw [h]; ring⟩

theorem main : H1 → H2 → OMA.R_oeis_a275471_R1_H1_R1.H3 := by
  intro h1 h2 a b ha hne
  by_cases ha3 : a = 3
  · subst ha3
    rcases b with _ | b'
    · exfalso
      norm_num at hne
    · obtain ⟨u, v, z, he⟩ := h1 b'
      obtain ⟨x, y, hp⟩ := of_norm_two (n := 4 ^ 3 * (8 * (b' + 1) + 7) + 1) (z := z) u v
        (by linarith)
      exact ⟨2, x, y, z, hp⟩
  · have ha4 : 4 ≤ a := by omega
    obtain ⟨u, v, z, he⟩ := h2 a b ha4
    obtain ⟨x, y, hp⟩ := of_norm_two (n := 4 ^ a * (8 * b + 7) + 1) (z := z) u v
      (by linarith)
    exact ⟨2, x, y, z, hp⟩

end OMA.R_oeis_a275471_R1_H1_R1_H3_R1
