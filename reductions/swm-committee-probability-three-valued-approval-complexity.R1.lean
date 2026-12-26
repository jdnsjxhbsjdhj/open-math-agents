import OMAStatements.S_swm_committee_probability_three_valued_approval_complexity

-- Reduction swm-committee-probability-three-valued-approval-complexity.R1 of Polynomial-time solvability of maximizing welfare-optimal committee probability under three-valued approval
-- Credit: @nlhoahiep
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A structural reduction of ExistsSWM-Prob under Three-Valued Approval

Write `S_c(t) = Pr[AS(c) ≥ t]` and `L_c(t) = Pr[AS(c) ≤ t]`, and rank the
candidates at a threshold `t` by the odds `S_c(t) / L_c(t)` (compared by cross-multiplication, so `∞`
is allowed). Ties are broken lexicographically by the odds at `t + 1, t + 2, …, n`, then by index.
`cand t` is the set of the `k` best candidates in this order.

* `H1` (the open, structural part): some optimal committee is one of the `n + 1` committees
  `cand 0, …, cand n`. Equivalently, `Answer x` holds iff one of them reaches `r / q`.
  This is a conjecture. It was checked exhaustively for all instances with `n = 2, m ≤ 7`,
  `n = 3, m ≤ 7`, `n = 4, m ≤ 4`, `n = 5, m ≤ 5` (all multisets of candidate types `(a_c, b_c)`
  and all `k`), and on random instances up to `n = 11, m = 12`. It fails for arbitrary independent
  score distributions, so the binomial (log-concave) shape of the scores matters.
* `H2` (Theorem 5 of Aziz–Guo–Kagita–Rastegari–Suzuki, arXiv:2503.00885): the probability that
  a committee is SWM equals the explicit sum `formula`, using the independence of the scores
  `AS(c) = a_c + Bin(b_c, 1/2)`.
* `H3` (implementation): deciding `∃ t ≤ n, r / q ≤ formula (cand t)` is in polynomial time.
  This needs only rational arithmetic with `O(n·m)`-bit numbers: binomial coefficients, `O(n·m²)`
  comparisons and `n + 1` evaluations of `formula`.

Together they give the positive answer `main`.
-/

namespace OMA.R_swm_committee_probability_three_valued_approval_complexity_R1

open OMA.S_swm_committee_probability_three_valued_approval_complexity
open scoped Classical

/-- The structural conjecture. `pmf c j = Pr[AS(c) = j]` with `AS(c) = a_c + Bin(b_c, 1/2)`,
`S c t = Pr[AS(c) ≥ t]`, `L c t = Pr[AS(c) ≤ t]`; `cmp u d c > 0` says that `d` has larger odds
`S(u) / L(u)` than `c`; `beats t d c` says `d` comes before `c` when the odds at `t, t+1, …, n` are
compared lexicographically, then the indices; `cand t` is the set of the `k` first candidates.
On every valid input, some committee of size `k` reaches `r / q` iff one of `cand 0, …, cand n` does. -/
def H1 : Prop :=
  ∀ x : Input, 1 ≤ x.n → 1 ≤ x.m → 1 ≤ x.k → x.k ≤ x.m → x.r ≤ x.q → 1 ≤ x.q →
    let pmf : Fin x.m → ℕ → ℚ := fun c j =>
      let a := (Finset.univ.filter fun i => x.p i c = 2).card
      let b := (Finset.univ.filter fun i => x.p i c = 1).card
      if a ≤ j then (b.choose (j - a) : ℚ) / 2 ^ b else 0
    let S : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.Icc t x.n, pmf c j
    let L : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.range (t + 1), pmf c j
    let cmp : ℕ → Fin x.m → Fin x.m → ℚ := fun u d c => S d u * L c u - S c u * L d u
    let beats : ℕ → Fin x.m → Fin x.m → Prop := fun t d c =>
      (∃ u, t ≤ u ∧ u ≤ x.n ∧ (∀ v, t ≤ v → v < u → cmp v d c = 0) ∧ 0 < cmp u d c) ∨
        ((∀ v, t ≤ v → v ≤ x.n → cmp v d c = 0) ∧ d < c)
    let cand : ℕ → Finset (Fin x.m) := fun t =>
      Finset.univ.filter fun c => (Finset.univ.filter fun d => beats t d c).card < x.k
    (Answer x ↔ ∃ t ≤ x.n, (x.r : ℚ) / (x.q : ℚ) ≤ probSWM x (cand t))

/-- Theorem 5 of the source: the probability that `W` is SWM is
`Σ_t (∏_{c ∈ W} S_c(t) - ∏_{c ∈ W} S_c(t+1)) · ∏_{c ∉ W} L_c(t)` (and `1` for `W = ∅`). -/
def H2 : Prop :=
  ∀ (x : Input) (W : Finset (Fin x.m)),
    let pmf : Fin x.m → ℕ → ℚ := fun c j =>
      let a := (Finset.univ.filter fun i => x.p i c = 2).card
      let b := (Finset.univ.filter fun i => x.p i c = 1).card
      if a ≤ j then (b.choose (j - a) : ℚ) / 2 ^ b else 0
    let S : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.Icc t x.n, pmf c j
    let L : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.range (t + 1), pmf c j
    let formula : Finset (Fin x.m) → ℚ := fun W =>
      if W = ∅ then 1 else
        ∑ t ∈ Finset.range (x.n + 1),
          ((∏ c ∈ W, S c t) - ∏ c ∈ W, S c (t + 1)) * ∏ c ∈ Wᶜ, L c t
    probSWM x W = formula W

/-- The decision procedure "some `cand t` reaches `r / q`, by Theorem 5" runs in polynomial time. -/
def H3 : Prop :=
  PolyTime fun x : Input =>
    decide (
    let pmf : Fin x.m → ℕ → ℚ := fun c j =>
      let a := (Finset.univ.filter fun i => x.p i c = 2).card
      let b := (Finset.univ.filter fun i => x.p i c = 1).card
      if a ≤ j then (b.choose (j - a) : ℚ) / 2 ^ b else 0
    let S : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.Icc t x.n, pmf c j
    let L : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.range (t + 1), pmf c j
    let cmp : ℕ → Fin x.m → Fin x.m → ℚ := fun u d c => S d u * L c u - S c u * L d u
    let beats : ℕ → Fin x.m → Fin x.m → Prop := fun t d c =>
      (∃ u, t ≤ u ∧ u ≤ x.n ∧ (∀ v, t ≤ v → v < u → cmp v d c = 0) ∧ 0 < cmp u d c) ∨
        ((∀ v, t ≤ v → v ≤ x.n → cmp v d c = 0) ∧ d < c)
    let cand : ℕ → Finset (Fin x.m) := fun t =>
      Finset.univ.filter fun c => (Finset.univ.filter fun d => beats t d c).card < x.k
    let formula : Finset (Fin x.m) → ℚ := fun W =>
      if W = ∅ then 1 else
        ∑ t ∈ Finset.range (x.n + 1),
          ((∏ c ∈ W, S c t) - ∏ c ∈ W, S c (t + 1)) * ∏ c ∈ Wᶜ, L c t
    ∃ t ≤ x.n, (x.r : ℚ) / (x.q : ℚ) ≤ formula (cand t))

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_swm_committee_probability_three_valued_approval_complexity.main := by
  intro h1 h2 h3
  refine ⟨_, h3, fun x hn hm hk hkm hr hq => ?_⟩
  rw [decide_eq_true_iff]
  refine Iff.trans ?_ (h1 x hn hm hk hkm hr hq).symm
  refine exists_congr fun t => and_congr_right fun _ => ?_
  exact iff_of_eq (congrArg (fun y => (x.r : ℚ) / (x.q : ℚ) ≤ y) (h2 x _)).symm

end OMA.R_swm_committee_probability_three_valued_approval_complexity_R1
