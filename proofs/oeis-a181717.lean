import OMAStatements.S_oeis_a181717
import Mathlib

-- Credit: @Aryan-Poonacha
-- Ralf Stephan's sequence and Giovanni Resta's conjecture, OEIS A181717 (2010).
-- Shorter proof by @czm111111 using lexicographic descent on parity and distance.
namespace FibonacciCollatz

open OMA.S_oeis_a181717

def u (s : ℕ × ℕ) (n : ℕ) := (orbit s n).1

lemma rec (s : ℕ × ℕ) (n : ℕ) : u s (n+2) = next (u s n) (u s (n+1)) := rfl

/-- At equal parities the distance halves. An odd-even pair lowers the first
coordinate, so the only possible exit for a nonconstant orbit is even-odd. -/
private lemma reach (s : ℕ × ℕ) (hne : ∀ n, u s n ≠ u s (n+1)) (t : ℕ) :
    ∃ n ≥ t, u s n % 2 = 0 ∧ u s (n+1) % 2 = 1 := by
  by_cases h : u s t % 2 = 0 ∧ u s (t+1) % 2 = 1
  · exact ⟨t, le_rfl, h⟩
  obtain ⟨n, hn, hp⟩ := reach s hne (t+1)
  exact ⟨n, by omega, hp⟩
termination_by (u s t % 2, Nat.dist (u s t) (u s (t+1)))
decreasing_by
  by_cases e : u s (t+1) % 2 = u s t % 2
  · rw [e]
    apply Prod.Lex.right
    have := hne t
    rw [rec s t, next, if_pos (by omega)]
    unfold Nat.dist
    omega
  · apply Prod.Lex.left
    omega

def b (x : ℕ) := 5*x+1

/-- One step preserves divisibility, gaining a factor of three for an odd sum. -/
private lemma advance {k x y : ℕ} (hx : 3^k ∣ b x) (hy : 3^k ∣ b y) :
    3^k ∣ b (next x y) ∧ ((x+y)%2 ≠ 0 → 3^(k+1) ∣ b (next x y)) := by
  by_cases h : (x+y)%2 = 0
  · refine ⟨((by decide : Nat.Coprime 3 2).pow_left k).dvd_of_dvd_mul_left ?_, by simp [h]⟩
    rw [show 2*b (next x y) = b x + b y by simp [b, next, h]; omega]
    exact dvd_add hx hy
  · rw [show b (next x y) = 3*(b x+b y) by simp [b, next, h]; omega, pow_succ']
    exact ⟨dvd_mul_of_dvd_right (dvd_add hx hy) _, fun _ => Nat.mul_dvd_mul_left 3 (dvd_add hx hy)⟩

/-- Every orbit with distinct initial values converges 3-adically to −1/5. -/
theorem centered_limit (s : ℕ × ℕ) (hs : s.1 ≠ s.2) (k : ℕ) :
    ∃ t, ∀ n, t ≤ n → 3^k ∣ 5*u s n+1 := by
  have distinct (n : ℕ) : u s n ≠ u s (n+1) := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      change u s (n+1) ≠ u s (n+2)
      rw [rec, next]
      split <;> omega
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨j, hj, he, ho⟩ := reach s distinct t
    have hz : u s (j+2) % 2 = 0 := by
      rw [rec, next, if_neg (by omega)]
      omega
    have pair (n : ℕ) (hn : j+2 ≤ n) :
        3^(k+1) ∣ b (u s n) ∧ 3^(k+1) ∣ b (u s (n+1)) := by
      induction n, hn using Nat.le_induction with
      | base =>
        exact ⟨(advance (ht j hj) (ht (j+1) (by omega))).2 (by omega),
          (advance (ht (j+1) (by omega)) (ht (j+2) (by omega))).2 (by omega)⟩
      | succ n _ ih => exact ⟨ih.2, (advance ih.1 ih.2).1⟩
    exact ⟨j+2, fun n hn => (pair n hn).1⟩

theorem stabilization (s : ℕ × ℕ) (k : ℕ) :
    ∃ t r, ∀ n, t ≤ n → u s n % 3^k = r := by
  by_cases he : s.1 = s.2
  · have fix (n : ℕ) : orbit s n = s := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [orbit, ih]
        exact Prod.ext he.symm (by simp [step, next, he, ← two_mul])
    exact ⟨0, s.1 % 3^k, fun n _ => by rw [u, fix]⟩
  obtain ⟨t, ht⟩ := centered_limit s he k
  refine ⟨t, u s t % 3^k, fun n hn => ?_⟩
  apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 5).pow_left k)
  exact Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr (ht n hn)).trans
    (Nat.modEq_zero_iff_dvd.mpr (ht t le_rfl)).symm)

end FibonacciCollatz

theorem OMA.solution : type_of% @OMA.S_oeis_a181717.main := by
  intro k _
  obtain ⟨t, r, ht⟩ := FibonacciCollatz.stabilization (0,1) k
  refine ⟨t, r, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ i => exact ht i (by omega)
