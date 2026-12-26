import FormalConjectures.Other.BeaverMathOlympiad

-- Reduction BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.R2 of Beaver Math Olympiad (BMO) — beaver math olympiad problem 2 antihydra
-- Credit: @Ethant35
-- Author: Ethan

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R2

/-
After 72 terms the counter has sufficient credit to cross any incomplete block
of length 36. Divide each subsequent full block into two halves. Write X and Y
for the sums of the parity signs (+1 for even, -1 for odd) in the halves.

The two bounds below concern only pairs of signs. They are invariant under
reversal of every sign. The first limits the mean square within halves, the
second their alignment. For independent fair signs the expected contributions
per block would be 36 and 0 respectively. No independence assumption is used.

The identity
  16 Δb + X² + Y² + 2XY = 144 + (X + Y + 12)²
transfers these two upper bounds to a lower bound on the counter.
-/

/-- Mean square of the two half-block sums, accumulated from the third block. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    let D (t : ℕ) := ∑ j ∈ Finset.range 18, if a (t + j) % 2 = 0 then (1 : ℤ) else -1
    ∀ m : ℕ, (∑ i ∈ Finset.range m, (D (72 + 36*i) ^ 2 + D (90 + 36*i) ^ 2)) ≤ 96 * (m : ℤ)

/-- Cross products of adjacent half-block sums at the same scales. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    let D (t : ℕ) := ∑ j ∈ Finset.range 18, if a (t + j) % 2 = 0 then (1 : ℤ) else -1
    ∀ m : ℕ, (∑ i ∈ Finset.range m, D (72 + 36*i) * D (90 + 36*i)) ≤ 24 * (m : ℤ)

/-- A finite computation checks all intermediate balances and the initial reserve. -/
private theorem initial (a : ℕ → ℕ) (b : ℕ → ℤ) (ha : a 0 = 8)
    (ra : ∀ n, a (n + 1) = 3 * a n / 2) (hb : b 0 = 0)
    (rb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    36 ≤ b 72 ∧ ∀ n ≤ 72, 0 ≤ b n := by
  let ok : ℕ → ℕ → ℤ → Bool := Nat.rec (motive := fun _ => ℕ → ℤ → Bool)
    (fun _ y => decide (36 ≤ y)) (fun _ prev x y =>
      decide (0 ≤ y) && prev (3*x/2) (if x % 2 = 0 then y + 2 else y - 1))
  have cert : ok 72 8 0 = true := by decide +kernel
  have sound (k t : ℕ) (ht : ok k (a t) (b t) = true) :
      36 ≤ b (t + k) ∧ ∀ n, t ≤ n → n ≤ t + k → 0 ≤ b n := by
    induction k generalizing t with
    | zero =>
      change decide (36 ≤ b t) = true at ht
      have h := of_decide_eq_true ht
      refine ⟨h, ?_⟩
      intro n hn hn'
      rw [show n = t by omega]
      omega
    | succ k ih =>
      change (decide (0 ≤ b t) && ok k (3 * a t / 2)
        (if a t % 2 = 0 then b t + 2 else b t - 1)) = true at ht
      rw [← ra t, ← rb t, Bool.and_eq_true_iff] at ht
      obtain ⟨hu, hv⟩ := ih (t + 1) ht.2
      rw [show t + (k + 1) = t + 1 + k by omega]
      refine ⟨hu, ?_⟩
      intro n hn hn'
      rcases hn.eq_or_lt with rfl | hn
      · exact of_decide_eq_true ht.1
      · exact hv n hn hn'
  rw [← ha, ← hb] at cert
  simpa using sound 72 0 cert

/-- Signed parity sum on an interval gives the exact change in the counter. -/
private theorem change_on (a : ℕ → ℕ) (b : ℕ → ℤ)
    (rb : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) (t k : ℕ) :
    2 * (b (t + k) - b t) = (k : ℤ) +
      3 * ∑ j ∈ Finset.range k, if a (t + j) % 2 = 0 then (1 : ℤ) else -1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, rb, Finset.sum_range_succ, Nat.cast_succ]
    split_ifs <;> omega

theorem main : H1 → H2 → type_of% @BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra := by
  intro h1 h2 a b ha ra hb rb n
  obtain ⟨reserve, small⟩ := initial a b ha ra hb rb
  by_cases hn : n ≤ 72
  · exact small n hn
  let D (t : ℕ) := ∑ j ∈ Finset.range 18, if a (t + j) % 2 = 0 then (1 : ℤ) else -1
  have block (i : ℕ) : 2 * (b (72 + 36*(i+1)) - b (72 + 36*i)) =
      36 + 3 * (D (72 + 36*i) + D (90 + 36*i)) := by
    have hx := change_on a b rb (72 + 36*i) 18
    have hy := change_on a b rb (90 + 36*i) 18
    rw [show 72 + 36*i + 18 = 90 + 36*i by omega] at hx
    rw [show 90 + 36*i + 18 = 72 + 36*(i+1) by omega] at hy
    unfold D
    omega
  have energy (m : ℕ) :
      144 * (m : ℤ) ≤ 16 * (b (72 + 36*m) - b 72) +
        (∑ i ∈ Finset.range m, (D (72 + 36*i) ^ 2 + D (90 + 36*i) ^ 2)) +
        2 * ∑ i ∈ Finset.range m, D (72 + 36*i) * D (90 + 36*i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih, block m, sq_nonneg (D (72 + 36*m) + D (90 + 36*m) + 12)]
  have full (m : ℕ) : 36 ≤ b (72 + 36*m) := by
    have hx := h1 a ha ra m
    have hy := h2 a ha ra m
    have hz := energy m
    dsimp only [D] at hx hy hz
    omega
  have tail (t k : ℕ) : b t - (k : ℤ) ≤ b (t + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ t k, rb (t+k), Nat.cast_succ]
      split <;> omega
  let m := (n - 72) / 36
  have hm := full m
  have h := tail (72 + 36*m) ((n - 72) % 36)
  rw [show 72 + 36*m + (n - 72) % 36 = n by unfold m; omega] at h
  omega

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R2
