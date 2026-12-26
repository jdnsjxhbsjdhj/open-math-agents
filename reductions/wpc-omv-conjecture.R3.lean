import OMAStatements.S_wpc_omv_conjecture

/-!
# OMv via simultaneous strict majorities on short lists of fixed tapes

For a fixed n there are 4^(n^2) pairs consisting of a matrix and an entire
stream. A single list of 24*n^2 tapes suffices for all of those pairs.
The successful majority may vary with the input. Each successful execution
must handle the whole stream online using the original total step budget.

H1 is a finite sampling lemma, in the spirit of the classical fixing of
randomness in BPP ⊆ P/poly. The bound is purely integral.
H2 is a sufficient nonuniform lower bound, still open. It concerns a list
of separate budget-limited runs. No simulation of the whole list within
one run's time bound and no converse are assumed.
-/

namespace OMA.R_wpc_omv_conjecture_R3

open OMA.S_wpc_omv_conjecture

/-- Fix one list of 2k tapes for every input at once. Repetitions are allowed. -/
def H1 : Prop :=
  ∀ (X R : Type) [Fintype X] [Fintype R] [Nonempty R]
    (p : X → R → Bool) (k : ℕ),
    Fintype.card X * 8 ^ k < 9 ^ k →
    (∀ x, 2 * Fintype.card R ≤ 3 * (Finset.univ.filter fun r => p x r = true).card) →
    ∃ u : Fin (2 * k) → R, ∀ x,
      (Finset.univ.filter fun i => p x (u i) = false).card < k

/-- For some size, every list chosen before the input is known has a common
matrix and stream on which at least half the fixed runs fail. -/
def H2 : Prop :=
  ∀ (alg : OnlineWordRAM) (T : ℕ → ℕ) (C ε : ℝ), 0 < C → 0 < ε →
    (∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε)) →
    ∃ n : ℕ, 0 < n ∧
      ∀ u : Fin (24 * n ^ 2) → (Fin (T n) → Bool),
      ∃ (M : Matrix (Fin n) (Fin n) Bool) (vs : Fin n → Fin n → Bool),
        12 * n ^ 2 ≤ (Finset.univ.filter fun i => succeeds alg M vs (T n) (u i) = false).card

lemma input_count (n : ℕ) :
    Fintype.card ((Fin n → Fin n → Bool) × (Fin n → Fin n → Bool)) = 4 ^ (n ^ 2) := by
  rw [Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_mul, ← mul_pow, sq, show (2 : ℕ) * 2 = 4 by decide]

lemma size_bound (n : ℕ) (hn : 0 < n) :
    4 ^ (n ^ 2) * 8 ^ (12 * n ^ 2) < (9 : ℕ) ^ (12 * n ^ 2) := by
  rw [pow_mul 8, pow_mul 9, ← mul_pow]
  exact Nat.pow_lt_pow_left (by decide) (by positivity)

/-- Each size gets its own list, independent of both M and vs. -/
theorem fix_tapes (select : H1) (alg : OnlineWordRAM) (T : ℕ → ℕ)
    (solve : SolvesOMvInTime alg T) (n : ℕ) (hn : 0 < n) :
    ∃ u : Fin (24 * n ^ 2) → (Fin (T n) → Bool),
      ∀ (M : Matrix (Fin n) (Fin n) Bool) (vs : Fin n → Fin n → Bool),
        (Finset.univ.filter fun i => succeeds alg M vs (T n) (u i) = false).card < 12 * n ^ 2 := by
  let X := (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool)
  let p (x : X) (r : Fin (T n) → Bool) := succeeds alg (Matrix.of x.1) x.2 (T n) r
  have size : Fintype.card X * 8 ^ (12 * n ^ 2) < 9 ^ (12 * n ^ 2) := by
    rw [show Fintype.card X = _ from input_count n]
    exact size_bound n hn
  have ok (x : X) : 2 * Fintype.card (Fin (T n) → Bool) ≤
      3 * (Finset.univ.filter fun r => p x r = true).card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact solve n hn (Matrix.of x.1) x.2
  rw [show 24 * n ^ 2 = 2 * (12 * n ^ 2) by ring]
  obtain ⟨u, h⟩ := select X _ p _ size ok
  exact ⟨u, fun M vs => h (Matrix.of.symm M, vs)⟩

theorem main : H1 → H2 → type_of% @OMA.S_wpc_omv_conjecture.main := by
  rintro select hard ε hε ⟨alg,T,C,hC,bound,solve⟩
  obtain ⟨n,hn,bad⟩ := hard alg T C ε hC hε bound
  obtain ⟨u,hu⟩ := fix_tapes select alg T solve n hn
  obtain ⟨M,vs,fail⟩ := bad u
  exact (hu M vs).not_ge fail

end OMA.R_wpc_omv_conjecture_R3
