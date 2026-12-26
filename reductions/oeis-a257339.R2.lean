import OMAStatements.S_oeis_a257339
import Mathlib

-- Reduction oeis-a257339.R2 of A257339 (greedy coprime clockwise spiral is a permutation).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The seam here is different from R1's, which splits the surjectivity by the shape of the value
-- (two or more prime factors versus prime powers). This one splits by what actually blocks a
-- value: a number is placed as soon as it is ELIGIBLE at some cell, so the open content is that
-- every value becomes locally admissible infinitely often. The step from "admissible infinitely
-- often" to "actually placed" is proved below, not assumed: at such a cell the greedy choice is
-- at most v, hence below v if v is never used, and the values are pairwise distinct, so
-- infinitely many chances would give infinitely many distinct values below v.

namespace OMA.R_oeis_a257339_R2

open OMA.S_oeis_a257339

private lemma placement (a : ℕ → ℕ) (hg : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (v : ℕ) (hv : 0 < v)
    (hadm : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)) :
    ∃ n : ℕ, a n = v := by
  by_contra hno
  push_neg at hno
  -- every step is a chance to place v
  have key : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ a n < v ∧ ∀ j < n, a j ≠ a n := by
    intro N
    obtain ⟨n, hn, hcop⟩ := hadm (N + 1)
    have hn0 : 0 < n := by omega
    have hmem : v ∈ {w : ℕ | Eligible a n w} := ⟨hv, fun j _ => hno j, hcop⟩
    have hle : a n ≤ v := (hg n hn0).2 hmem
    have hne : a n ≠ v := hno n
    have hself := (hg n hn0).1
    exact ⟨n, by omega, hn0, by omega, fun j hj => hself.2.1 j hj⟩
  choose f hf1 hf2 hf3 hf4 using key
  let g : ℕ → ℕ := fun k => Nat.rec (f 0) (fun _ prev => f (prev + 1)) k
  have hgv : ∀ k, a (g k) < v := by
    intro k
    cases k with
    | zero => exact hf3 0
    | succ k => exact hf3 (g k + 1)
  have hgd : ∀ k, ∀ j < g k, a j ≠ a (g k) := by
    intro k
    cases k with
    | zero => exact hf4 0
    | succ k => exact hf4 (g k + 1)
  have hstep : ∀ k, g k < g (k + 1) := by
    intro k
    have h := hf1 (g k + 1)
    show g k < f (g k + 1)
    omega
  have hmono : ∀ k l, k < l → g k < g l := by
    intro k l hkl
    induction l with
    | zero => omega
    | succ l ih =>
        rcases Nat.lt_or_ge k l with h | h
        · exact lt_trans (ih h) (hstep l)
        · have : k = l := by omega
          subst this
          exact hstep k
  have hinj : Function.Injective (fun k => (⟨a (g k), hgv k⟩ : Fin v)) := by
    intro k l hkl
    by_contra hne
    have hval : a (g k) = a (g l) := congrArg Fin.val hkl
    rcases Nat.lt_or_ge k l with h | h
    · exact hgd l (g k) (hmono k l h) hval
    · have hlk : l < k := by omega
      exact hgd k (g l) (hmono l k hlk) hval.symm
  obtain ⟨k, l, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k => (⟨a (g k), hgv k⟩ : Fin v))
  exact hne (hinj heq)

/-- **The greedy spiral exists.** Some sequence starts at `1` and always takes the least
eligible value.

At every cell the eligible set is nonempty: any prime larger than all the values placed so far
is unused and, being prime and larger than each of them, coprime to all of them - so it is
eligible, and well-ordering of the naturals then supplies a least element. Nothing about the
spiral's geometry is needed, only that each cell has finitely many earlier neighbours. This step
is known - it is proved inside the existing reduction R1 - and is listed here because the
surjectivity argument needs a witness sequence to talk about. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)

/-- **Even values become locally admissible infinitely often.** For every greedy spiral and
every even `v > 0`, there are arbitrarily late cells all of whose already-filled neighbours are
coprime to `v`.

This is the binding half. A cell on the clockwise spiral has between three and five neighbours
already filled when it is reached - its predecessor, plus the cells of the inner ring it runs
alongside - so `v` is admissible there exactly when none of those few values shares a factor
with `v`. For even `v` the obstruction is the prime `2`, and multiples of `2` are the densest
class in the sequence, since the greedy rule places small numbers early and half of them are
even; so the question is whether the spiral can be permanently walled off from `v` by a belt of
even neighbours. Heuristically it cannot: the chance that all four or so filled neighbours avoid
every prime factor of `v` is bounded below by a constant depending only on `v`, and there are
infinitely many cells. Making that rigorous needs control of how the even values distribute
along the spiral, which is the real difficulty. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ v : ℕ, 0 < v → Even v → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)

/-- **Odd values become locally admissible infinitely often.** The same statement for odd `v`.

Separating the parities is not cosmetic. For odd `v` every prime factor is at least `3`, so the
values that could block it have density at most `1/3` rather than `1/2`, and the product over
the prime factors of `v` of `(1 - 1/p)` raised to the number of filled neighbours is
correspondingly larger; odd prime powers `p^e` are the extreme case, where a single prime `p`
does all the blocking and the admissibility probability per cell is about `(1 - 1/p)^4`, close
to one for large `p`. So this half should fall to a cruder argument than the even one, which is
exactly why it is worth having as its own step rather than merged with it. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ v : ℕ, 0 < v → Odd v → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a257339.main := by
  intro h1 h2 h3
  obtain ⟨a, ha0, hg⟩ := h1
  refine ⟨a, ha0, hg, fun v hv => ?_⟩
  rcases Nat.even_or_odd v with he | ho
  · exact placement a hg v hv (h2 a ha0 hg v hv he)
  · exact placement a hg v hv (h3 a ha0 hg v hv ho)

end OMA.R_oeis_a257339_R2
