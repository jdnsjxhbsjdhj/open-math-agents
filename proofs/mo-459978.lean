import OMAStatements.S_mo_459978
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_459978.main := by
  intro V _ F hF hl hu h
  obtain ⟨l, hl⟩ := hl
  obtain ⟨u, hu⟩ := hu
  have down : ∀ n : ℕ, F (-1) ≤ F (-1 - (n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      have h1 := ih hy
      have e : (-1 - (n : ℤ)) = -((n : ℤ) + 1) := by ring
      rw [e] at h1
      obtain ⟨x, _, hx⟩ := (h ((n : ℤ) + 1) (by omega)).2 y h1
      rw [sub_zero] at hx
      have e2 : (-1 - ((n + 1 : ℕ) : ℤ)) = -((n : ℤ) + 1) - 1 := by push_cast; ring
      rw [e2]
      exact hx
  have up : ∀ n : ℕ, F (n : ℤ) ≤ F 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      have h1 := (h ((n + 1 : ℕ) : ℤ) (by omega)).1 x hx (zero_mem _)
      have e : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by push_cast; ring
      rw [e] at h1
      exact ih h1
  constructor
  · rw [eq_bot_iff, ← hl]
    exact (down l.natAbs).trans (hF (by omega))
  · rw [eq_top_iff, ← hu]
    exact (hF (by omega : u ≤ (u.natAbs : ℤ))).trans (up u.natAbs)
