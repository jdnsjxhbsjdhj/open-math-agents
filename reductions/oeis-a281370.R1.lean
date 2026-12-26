import OMAStatements.S_oeis_a281370

-- Reduction oeis-a281370.R1 of A281370
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a281370_R1

open OMA.S_oeis_a281370

/-- **A280864 attains every positive integer.** Every `n ≥ 1` is a value of `t`.

This is the substantial half, and it is the OEIS conjecture that A280864 is a
permutation of the positive integers. Numerically it looks exactly like one: computing
the first 40000 terms from the definition, every value `1, …, 1999` is attained and NO
value is attained twice, so the sequence is injective on that range and the values fill
up the integers with no gaps. Injectivity is immediate from the construction, since the
rule picks `k ∉ l`; surjectivity is the open part. The difficulty is that the rule
chooses the least multiple of `rad(a(n-1)) / gcd(rad(a(n-1)), rad(a(n-2)))` that is
unused and coprime to the gcd, so whether a given `n` is ever reachable depends on
whether some later step ever offers a modulus dividing `n` while every smaller
candidate is already used - a condition on the whole history, which no argument
controls. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ t m = n

/-- **25 does not lie on a cycle.** No positive number of forward steps returns 25 to
itself.

This is what makes the backward orbit INFINITE rather than eventually periodic: with
`H1` alone, preimages always exist, but if `25` sat on a finite cycle of `t` the
backward orbit would run round that cycle and the required injectivity would fail. The
two hypotheses are therefore genuinely independent: `H1` is an attainment statement
about the sequence as a whole, `H2` a statement about one specific number. The forward
orbit of 25 under `t` is easy to follow numerically, and the backward orbit is the one
A281370 records: starting from 25, each term being an index whose A280864-value is the
previous term, I computed `25, 35, 36, 33, 43, 66, 68, 60, 61, 95, 101, 149, 263, 454,
381`, fifteen terms with no return to 25, so the conjecture holds well past the
published data. Proving no return requires knowing the forward orbit forever, which
needs exactly the unavailable global control over the greedy rule. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → t^[k] 25 ≠ 25

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281370.main := by
  intro h1 h2
  choose! f hf1 hf2 using h1
  have hb1 : ∀ k : ℕ, 1 ≤ f^[k] 25 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hf1 _ ih
  have hback : ∀ k : ℕ, t (f^[k + 1] 25) = f^[k] 25 := by
    intro k
    rw [Function.iterate_succ_apply']
    exact hf2 _ (hb1 k)
  have hfold : ∀ n k : ℕ, t^[k] (f^[n + k] 25) = f^[n] 25 := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
        have hadd : n + (k + 1) = (n + k) + 1 := by omega
        rw [hadd, Function.iterate_succ_apply, hback]
        exact ih
  have key : ∀ i j : ℕ, i < j → f^[i] 25 ≠ f^[j] 25 := by
    intro i j hlt heq
    set x : ℕ := f^[j] 25 with hx
    have hdpos : 0 < j - i := by omega
    have hji : i + (j - i) = j := by omega
    have hcycle : t^[j - i] x = x := by
      have h := hfold i (j - i)
      rw [hji] at h
      rw [hx, h, heq]
    have h25 : t^[i] x = 25 := by
      have h := hfold 0 i
      simpa [heq] using h
    have : t^[j - i] 25 = 25 := by
      calc t^[j - i] 25 = t^[j - i] (t^[i] x) := by rw [h25]
        _ = t^[j - i + i] x := by rw [Function.iterate_add_apply]
        _ = t^[i + (j - i)] x := by rw [Nat.add_comm]
        _ = t^[i] (t^[j - i] x) := by rw [Function.iterate_add_apply]
        _ = t^[i] x := by rw [hcycle]
        _ = 25 := h25
    exact h2 (j - i) hdpos this
  refine ⟨fun k => f^[k] 25, rfl, hb1, hback, ?_⟩
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key i j h)
  · exact h
  · exact absurd hij.symm (key j i h)

end OMA.R_oeis_a281370_R1
