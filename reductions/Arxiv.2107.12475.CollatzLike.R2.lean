import FormalConjectures.Arxiv.«2107.12475».CollatzLike

/-!
# A two-frequency obstruction to omitting the ternary digit two

Author: Ethan
Credit: @Ethant35

The hypotheses are one-sided bounds for two real exponential sums. They say
nothing about digit sets. The frequency in H2 is twice the one in H1. The
number of terms is chosen below the asymptotic ternary length of the power,
with a floor of twelve to absorb the boundary term of the telescope.

Missing the digit puts every phase in the upper semicircle. The tripling map
then gives a joint lower bound for the two sums, via a nonnegative cubic.
Both bounds remain open. They are sufficient conditions, with no converse
assumed.
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R2
open Finset Real

def H1 : Prop :=
  ∀ n : ℕ, 8 < n → Even n →
    let L := max 12 (3 * n / 5)
    5 * (∑ j ∈ range L, sin (2 * π * ((2 ^ n : ℕ) : ℝ) / 3 ^ (j + 1))) ≤
      2 * (L : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 8 < n → Even n →
    let L := max 12 (3 * n / 5)
    5 * (∑ j ∈ range L, cos (2 * (2 * π * ((2 ^ n : ℕ) : ℝ) / 3 ^ (j + 1)))) ≤
      2 * (L : ℝ)

lemma small_value (xs : List ℕ) (h : ∀ d ∈ xs, d ≤ 1) :
    2 * Nat.ofDigits 3 xs < 3 ^ xs.length := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

lemma small_residue (m j : ℕ) (h : 2 ∉ Nat.digits 3 m) :
    2 * (m % 3 ^ j) < 3 ^ j := by
  rw [Nat.self_mod_pow_eq_ofDigits_take j m (by decide : 2 ≤ 3)]
  apply lt_of_lt_of_le (small_value _ ?_)
  · apply Nat.pow_le_pow_right (by decide)
    simp
  · intro d hd
    have hm := List.mem_of_mem_take hd
    have hlt := Nat.digits_lt_base (by decide : 1 < 3) hm
    have hne : d ≠ 2 := by
      intro eq
      exact h (eq ▸ hm)
    omega

lemma even_exponent (n : ℕ) (h : 2 ∉ Nat.digits 3 (2 ^ n)) : Even n := by
  by_contra hn
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
  have odd_mod (l : ℕ) : 2 ^ (2 * l + 1) % 3 = 2 := by
    induction l with
    | zero => decide
    | succ l ih =>
      rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  have hr := small_residue _ 1 h
  rw [pow_one, odd_mod] at hr
  omega

lemma upper_semicircle (m j : ℕ) (h : 2 ∉ Nat.digits 3 m) :
    0 ≤ sin (2 * π * (m : ℝ) / 3 ^ j) := by
  let r := m % 3 ^ j
  have hr : 2 * (r : ℝ) ≤ (3 : ℝ) ^ j := by
    exact_mod_cast (small_residue m j h).le
  have hm : (m : ℝ) = (r : ℝ) + (3 : ℝ) ^ j * ((m / 3 ^ j : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div m (3 ^ j)).symm
  have angle : 2 * π * (m : ℝ) / 3 ^ j =
      2 * π * (r : ℝ) / 3 ^ j + ((m / 3 ^ j : ℕ) : ℝ) * (2 * π) := by
    rw [hm]
    field_simp
  rw [angle, sin_add_nat_mul_two_pi]
  apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hr pi_pos.le]

/-- The difference between the two sides is exactly
    four times sin x times the square of (3 sin x - 2). -/
lemma phase_bound (x : ℝ) (hx : 0 ≤ sin x) :
    24 ≤ 34 * sin x + 24 * cos (2 * x) + 9 * (sin x - sin (3 * x)) := by
  rw [sin_three_mul, cos_two_mul']
  linarith [sin_sq_add_cos_sq x, mul_nonneg hx (sq_nonneg (3 * sin x - 2))]

lemma joint_bound (m L : ℕ) (h : 2 ∉ Nat.digits 3 m) :
    24 * (L : ℝ) ≤
      34 * (∑ j ∈ range L, sin (2 * π * (m : ℝ) / 3 ^ (j + 1))) +
      24 * (∑ j ∈ range L, cos (2 * (2 * π * (m : ℝ) / 3 ^ (j + 1)))) +
      9 * sin (2 * π * (m : ℝ) / 3 ^ L) := by
  induction L with
  | zero =>
    simp only [Nat.cast_zero, range_zero, sum_empty, mul_zero, zero_add]
    exact mul_nonneg (by norm_num) (upper_semicircle m 0 h)
  | succ L ih =>
    rw [Nat.cast_succ, sum_range_succ, sum_range_succ]
    have hi := phase_bound _ (upper_semicircle m (L + 1) h)
    rw [show 3 * (2 * π * (m : ℝ) / 3 ^ (L + 1)) =
        2 * π * (m : ℝ) / 3 ^ L by rw [pow_succ]; field_simp] at hi
    linarith

theorem main : H1 → H2 → type_of% @Arxiv.«2107.12475».CollatzLike := by
  intro hs hc n hn
  by_contra h
  have he := even_exponent n h
  let L := max 12 (3 * n / 5)
  have hl : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_max_left 12 (3 * n / 5))
  have h1 := hs n hn he
  have h2 := hc n hn he
  have hb := joint_bound _ L h
  have ht := sin_le_one (2 * π * ((2 ^ n : ℕ) : ℝ) / 3 ^ L)
  dsimp only at h1 h2
  linarith

end OMA.R_Arxiv_2107_12475_CollatzLike_R2
