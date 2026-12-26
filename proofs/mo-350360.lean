import OMAStatements.S_mo_350360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350360.main := by
  constructor
  · intro A _ gr m hm hmul hvan d x hd hx
    have hpow : ∀ r : ℕ, 1 ≤ r → x ^ r ∈ gr (r * d) := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simpa using hx
        | succ k =>
          rw [pow_succ, show (k + 2) * d = (k + 1) * d + d by ring]
          exact hmul _ _ _ _ (ih (by omega)) hx
    have hmem : x ^ m ∈ gr (m * d) := hpow m hm
    have hge : m ≤ m * d := Nat.le_mul_of_pos_right m (by omega)
    rw [hvan (m * d) hge, AddSubgroup.mem_bot] at hmem
    exact hmem
  · intro g hg
    omega
