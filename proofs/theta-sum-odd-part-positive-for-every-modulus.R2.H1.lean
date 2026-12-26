import OMAReductions.R_theta_sum_odd_part_positive_for_every_modulus_R2
import Mathlib

/-!
# A short row is nonnegative

For `0 < a` and `0 < n` put `u(m) = ⌊(m n - 1) / a⌋`, with natural subtraction, so that
`u(0) = 0`.
The `j` in `[1, n)` with `⌊a j / n⌋ = m` are those in `(u(m), u(m + 1)]`, so

    row(a) = ∑_{0<j<n} (-1)^⌊a j / n⌋ = ∑_{m<a} (-1)^m (u(m + 1) - u(m))     (`shortRowFiber`).

For `m ≥ 1` the gap `u(m + 1) - u(m)` is `⌊n / a⌋` or `⌊n / a⌋ + 1`. Pairing the gaps `2i + 1`
and `2i + 2` gives, by induction on `k` (`shortRowAlt`),

    ∑_{m<2k+1} (-1)^m (u(m + 1) - u(m)) ≥ u(1) - k = ⌊(n - 1) / a⌋ - k.

For odd `a = 2c + 1` take `k = c`: `⌊(n - 1) / a⌋ ≥ c` when `a² < 2n`. The coprimality of `a`
and `n` is not used.
-/

section
open Finset

lemma shortRowFiber {n a : ℕ} (ha : 0 < a) (hn : 0 < n) :
    ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n)
      = ∑ m ∈ range a, (-1 : ℤ) ^ m * ((((m + 1) * n - 1) / a - (m * n - 1) / a : ℕ) : ℤ) := by
  rw [← sum_fiberwise_of_maps_to' (g := (a * · / n)) (t := range a) (fun j hj => mem_range.2 <|
    (Nat.div_lt_iff_lt_mul hn).2 <| Nat.mul_lt_mul_of_pos_left (mem_Ico.1 hj).2 ha) ((-1 : ℤ) ^ ·)]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_const, nsmul_eq_mul, mul_comm, ← Nat.card_Ioc]
  congr 3
  ext j
  have := @Nat.mul_le_mul (m + 1) n a j (mem_range.1 hm)
  have := Nat.mul_pos_iff_of_pos_left (b := j) ha
  have : (m + 1) * n = m * n + n := by ring
  simp only [mem_filter, mem_Ico, mem_Ioc, Nat.div_eq_iff hn, Nat.div_lt_iff_lt_mul ha,
    Nat.le_div_iff_mul_le ha, mul_comm j]
  omega

lemma shortRowAlt {n a : ℕ} (hn : 0 < n) (k : ℕ) :
    (((n - 1) / a : ℕ) : ℤ) - k
      ≤ ∑ m ∈ range (2 * k + 1), (-1 : ℤ) ^ m * ((((m + 1) * n - 1) / a - (m * n - 1) / a : ℕ) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ∀ m, (m + 1 + 1) * n - 1 = (m + 1) * n - 1 + n := fun m => by
      rw [add_one_mul (m + 1), add_one_mul m]
      omega
    have := Nat.add_div_le_div_add_div_add_one ((2 * k + 1) * n - 1) n a
    have := @Nat.div_add_div_le_add_div ((2 * k + 1) * n - 1 + n) n a
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      e (2 * k + 1), e (2 * k), pow_succ, pow_succ, pow_succ, pow_mul, neg_one_sq, one_pow]
    omega

end

theorem OMA.solution : OMA.R_theta_sum_odd_part_positive_for_every_modulus_R2.H1 := by
  rintro n a hn ⟨c, rfl⟩ - h
  rw [shortRowFiber (by omega) (by omega)]
  refine le_trans ?_ (shortRowAlt (by omega) c)
  have : c ≤ (n - 1) / (2 * c + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).2 (Nat.le_sub_one_of_lt (by nlinarith))
  omega
