import OMAReductions.R_oeis_a230121_R3_H1_R1_H4_R2

-- Credit: @jacobtop-tcg

/-!
Put `z = n - x - y` and `t = z + D`. Then
`x(x+1) + y(y+1) + z(z+1) - t(t+1)` equals `m s² (Q + e b - e (2n+3+D))`
for `(x, y) = (X - 1, Y)`, and `m s² (Q - e (2n+3+D+b))` for
`(x, y) = (X, Y - 1)`. Use the first pair in the first case (and in the
second case when `b = 0`), and the second pair when `b ≥ 1`. The order
conditions follow from `2 ≤ X` and `X + 2Y ≤ n + 1`.
-/

namespace OMA.Sol_oeis_a230121_R3_H1_R1_H4_R2_H3

theorem two_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)

theorem tri_of (x y z t : ℕ) (E : x * (x + 1) + y * (y + 1) + z * (z + 1) = t * (t + 1)) :
    x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  have := two_tri x
  have := two_tri y
  have := two_tri z
  have := two_tri t
  omega

/-- The witness `(X - 1, Y)`. -/
theorem first (n b e m a s : ℕ) (h2 : 2 ≤ m * a * s)
    (hle : m * a * s + 2 * (m * a * s + b * (e * m * s * s)) ≤ n + 1)
    (hc : (2 * m * a * a + e * (2 * (b + 2) * (m * a * s) + (b * b + 2 * b) * (e * m * s * s)) : ℤ)
      + e * b = e * (2 * n + 3 + e * m * s * s)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  obtain ⟨x, hx⟩ : ∃ x, x + 1 = m * a * s := ⟨_, Nat.sub_add_cancel (by omega)⟩
  obtain ⟨z, hz⟩ : ∃ z, x + (m * a * s + b * (e * m * s * s)) + z = n :=
    ⟨n - x - (m * a * s + b * (e * m * s * s)), by omega⟩
  refine ⟨x, m * a * s + b * (e * m * s * s), z, z + e * m * s * s,
    by omega, by omega, by omega, hz, ?_⟩
  apply tri_of
  have hx' : (x : ℤ) = m * a * s - 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hx
    push_cast at this
    linarith
  have hz' : (z : ℤ) = n - x - (m * a * s + b * (e * m * s * s)) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hz
    push_cast at this
    linarith
  zify
  rw [hz', hx']
  linear_combination ((m : ℤ) * s * s) * hc

/-- The witness `(X, Y - 1)`. -/
theorem second (n b e m a s : ℕ) (he : 1 ≤ e) (hb : 1 ≤ b) (hs : 0 < s) (h2 : 2 ≤ m * a * s)
    (hle : m * a * s + 2 * (m * a * s + b * (e * m * s * s)) ≤ n + 1)
    (hc : (2 * m * a * a + e * (2 * (b + 2) * (m * a * s) + (b * b + 2 * b) * (e * m * s * s)) : ℤ)
      = e * (2 * n + 3 + e * m * s * s + b)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  have hD : 1 ≤ b * (e * m * s * s) := by
    have hm : m ≠ 0 := by
      rintro rfl
      simp at h2
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨y, hy⟩ : ∃ y, y + 1 = m * a * s + b * (e * m * s * s) :=
    ⟨_, Nat.sub_add_cancel (by omega)⟩
  obtain ⟨z, hz⟩ : ∃ z, m * a * s + y + z = n := ⟨n - m * a * s - y, by omega⟩
  refine ⟨m * a * s, y, z, z + e * m * s * s, by omega, by omega, by omega, hz, ?_⟩
  apply tri_of
  have hy' : (y : ℤ) = m * a * s + b * (e * m * s * s) - 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hy
    push_cast at this
    linarith
  have hz' : (z : ℤ) = n - m * a * s - y := by
    have := congrArg (Nat.cast : ℕ → ℤ) hz
    push_cast at this
    linarith
  zify
  rw [hz', hy']
  linear_combination ((m : ℤ) * s * s) * hc

end OMA.Sol_oeis_a230121_R3_H1_R1_H4_R2_H3

open OMA.Sol_oeis_a230121_R3_H1_R1_H4_R2_H3 in
theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1_H4_R2.H3 := by
  intro n b e m a s he hs
  dsimp only
  intro h2 hle hcase
  rcases hcase with hc | hc
  · have hc' := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at hc'
    exact first n b e m a s h2 hle hc'
  · have hc' := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at hc'
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      apply first n 0 e m a s h2 hle
      push_cast at hc' ⊢
      linarith
    · exact second n b e m a s (by omega) hb hs h2 hle hc'
