import OMAStatements.S_mo_514729

-- Reduction mo-514729.R3 of A recursive overlap construction of finite Bernoulli‐sum laws and an entropy-concavity conjecture
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Comparison with the binomial law. For `a k = k + 2` every offset is `1`, so `mass` is the
law of `Bin(n+1, p)` (up to reflection), the case `a_n = n + 1` of the source.

* `H1`: the entropy of this binomial case is concave (the case the source calls fairly easy;
  the classical binomial case of the Shepp–Olkin conjecture).
* `H2`: for every admissible `a`, the entropy minus the binomial entropy with the same number
  of bits is concave. With `K` the number of ones and `S` the weighted sum, this is the
  concavity of `H(S) - H(K) = E[h_K] - H(K | S)`, where `h_k` is the entropy of the sum of a
  uniform `k`-subset of the weights. It holds numerically on every tested list of weights
  (lists of length up to 30 with collisions, `p` from `0.001` to `0.5`).
-/

namespace OMA.R_mo_514729_R3

open OMA.S_mo_514729

/-- The binomial case `a k = k + 2` is concave. -/
def H1 : Prop :=
  ∀ n : ℕ, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (entropy (fun k => k + 2) n)

/-- The entropy exceeds the binomial entropy with the same number of bits by a concave function. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 → ∀ n : ℕ,
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun p => entropy a n p - entropy (fun k => k + 2) n p)

theorem main : H1 → H2 → type_of% @OMA.S_mo_514729.main := by
  intro h1 h2 a ha h0 n
  have h := (h2 a ha h0 n).add (h1 n)
  have e : entropy a n =
      (fun p => entropy a n p - entropy (fun k => k + 2) n p) + entropy (fun k => k + 2) n := by
    funext p
    simp
  rw [e]
  exact h

end OMA.R_mo_514729_R3
