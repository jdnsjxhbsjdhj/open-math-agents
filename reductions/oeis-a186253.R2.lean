import OMAStatements.S_oeis_a186253

/-!
# A186253, reduction R2: large history-free phases with a prime start, plus a finite check

Write `M = 116333090205283866261581985352073721705987641170514588652`, so that `M + 1` is the
186th zero index of A186253 (`v M = 0`).

* `H1` (open): every history-free countdown phase that starts at a prime value `z > M`
  (index `z + 1`, value `z`, then `f (y + 1) = f y - gcd (f y) (z + 1 + y)` while positive)
  reaches its first zero at a prime index `z + 1 + x`. This is the A260940-type statement
  restricted to prime starts above `M`.
* `H2` (finite): `v M = 0`, and every zero `v k = 0` with `k ≤ M` has `k + 1` prime.

Proof idea. Below `M` use `H2`. A zero `k > M` closes the phase that starts right after the last
zero `j < k`; then `j ≥ M`, the start value `j + 1` is prime by strong induction, and the phase is
exactly a history-free walk from `z = j + 1`, so `H1` gives that `k + 1` is prime.
-/

namespace OMA.R_oeis_a186253_R2

open OMA.S_oeis_a186253

/-- Every history-free phase with a prime start value `z > M` ends at a prime index. -/
def H1 : Prop :=
  ∀ z : ℕ, 116333090205283866261581985352073721705987641170514588653 ≤ z → z.Prime →
    ∀ (f : ℕ → ℕ) (x : ℕ), f 0 = z →
      (∀ y, y < x → f (y + 1) = f y - Nat.gcd (f y) (z + 1 + y)) →
      (∀ y, y < x → 0 < f y) → f x = 0 → (z + 1 + x).Prime

/-- The first 186 zeros: `v M = 0`, and every zero index up to `M + 1` is prime. -/
def H2 : Prop :=
  v 116333090205283866261581985352073721705987641170514588652 = 0 ∧
    ∀ k : ℕ, k ≤ 116333090205283866261581985352073721705987641170514588652 →
      v k = 0 → (k + 1).Prime

theorem after_zero (k : ℕ) (h : v k = 0) : v (k + 1) = k + 1 := by
  rw [v, h, Nat.gcd_zero_left, Int.natAbs_natCast_sub_natCast_of_le (Nat.zero_le _),
    Nat.sub_zero]

theorem after_positive (k : ℕ) (h : 0 < v k) :
    v (k + 1) = v k - Nat.gcd (v k) (k + 1) :=
  Int.natAbs_natCast_sub_natCast_of_ge (Nat.gcd_le_left _ h)

/-- If the zeros up to a zero index `M` are prime and every history-free phase with a prime
start above `M` ends at a prime, then every zero is prime. -/
theorem of_end_prime (M : ℕ)
    (hend : ∀ z : ℕ, M < z → z.Prime → ∀ (f : ℕ → ℕ) (x : ℕ), f 0 = z →
      (∀ y, y < x → f (y + 1) = f y - Nat.gcd (f y) (z + 1 + y)) →
      (∀ y, y < x → 0 < f y) → f x = 0 → (z + 1 + x).Prime)
    (hM : v M = 0) (hsmall : ∀ k : ℕ, k ≤ M → v k = 0 → (k + 1).Prime) :
    ∀ k : ℕ, v k = 0 → (k + 1).Prime := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hkM : k ≤ M
    · exact hsmall k hkM hk
    · -- the last zero `j` before `k`
      have hjP : v (Nat.findGreatest (fun j => v j = 0) (k - 1)) = 0 :=
        Nat.findGreatest_spec (P := fun j => v j = 0) (m := M) (by omega) hM
      have hjle : Nat.findGreatest (fun j => v j = 0) (k - 1) ≤ k - 1 := Nat.findGreatest_le _
      have hjM : M ≤ Nat.findGreatest (fun j => v j = 0) (k - 1) :=
        Nat.le_findGreatest (P := fun j => v j = 0) (by omega) hM
      have hmax : ∀ i, Nat.findGreatest (fun j => v j = 0) (k - 1) < i → i ≤ k - 1 → v i ≠ 0 :=
        fun i h1 h2 => Nat.findGreatest_is_greatest (P := fun j => v j = 0) h1 h2
      generalize Nat.findGreatest (fun j => v j = 0) (k - 1) = j at hjP hjle hjM hmax
      have hjprime : (j + 1).Prime := ih j (by omega) hjP
      have hpos : ∀ y, y < k - (j + 1) → 0 < v (j + 1 + y) :=
        fun y hy => Nat.pos_of_ne_zero (hmax _ (by omega) (by omega))
      have key := hend (j + 1) (by omega) hjprime (fun y => v (j + 1 + y)) (k - (j + 1))
        (by simpa using after_zero j hjP)
        (fun y hy => by
          show v (j + 1 + (y + 1)) = v (j + 1 + y) - Nat.gcd (v (j + 1 + y)) (j + 1 + 1 + y)
          rw [show j + 1 + (y + 1) = (j + 1 + y) + 1 by omega, after_positive _ (hpos y hy),
            show j + 1 + y + 1 = j + 1 + 1 + y by omega])
        hpos
        (by
          show v (j + 1 + (k - (j + 1))) = 0
          rwa [show j + 1 + (k - (j + 1)) = k by omega])
      rwa [show j + 1 + 1 + (k - (j + 1)) = k + 1 by omega] at key

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186253.main := by
  intro h1 h2
  exact of_end_prime 116333090205283866261581985352073721705987641170514588652
    (fun z hz hzp => h1 z (by omega) hzp) h2.1 h2.2

end OMA.R_oeis_a186253_R2
