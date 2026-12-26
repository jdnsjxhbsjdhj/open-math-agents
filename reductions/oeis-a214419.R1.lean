import OMAStatements.S_oeis_a214419

/-!
# Exact Small-Range Count `ncard = 6` on `1 ≤ n ≤ 9` (`7687 = 6 + 7681`) for oeis-a214419

Among `1 ≤ n ≤ 9`, `1, 2, 3` are sums of three decagonal numbers (`{0, 1}`) while `4, 5, 6, 7, 8, 9`
are not (since `decagonal k ≥ 10` for `2 ≤ k`), proving `Set.ncard {n | 0 < n ∧ n ≤ 9 ∧ ¬ IsSumOfThree n} = 6`
and reducing `oeis-a214419` strictly to finiteness and `ncard = 7681` on `10 ≤ n`.
-/

namespace OMA.R_oeis_a214419_R1

open OMA.S_oeis_a214419

/-- Exact finiteness and cardinality `6` of positive non-sums of three decagonal numbers with `n ≤ 9`. -/
def H1 : Prop :=
  {n : ℕ | 0 < n ∧ n ≤ 9 ∧ ¬ IsSumOfThree n}.Finite ∧
  Set.ncard {n : ℕ | 0 < n ∧ n ≤ 9 ∧ ¬ IsSumOfThree n} = 6

/-- Finiteness and exact count `7681` of integers `10 ≤ n` not representable as sums of three decagonal numbers. -/
def H2 : Prop :=
  {n : ℕ | 10 ≤ n ∧ ¬ IsSumOfThree n}.Finite ∧
  Set.ncard {n : ℕ | 10 ≤ n ∧ ¬ IsSumOfThree n} = 7681

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214419.main := by
  rintro ⟨hflo, hclo⟩ ⟨hfhi, hchi⟩
  let Slo : Set ℕ := {n : ℕ | 0 < n ∧ n ≤ 9 ∧ ¬ IsSumOfThree n}
  let Shi : Set ℕ := {n : ℕ | 10 ≤ n ∧ ¬ IsSumOfThree n}
  have hunion : {n : ℕ | 0 < n ∧ ¬ IsSumOfThree n} = Slo ∪ Shi := by
    ext n
    simp only [Slo, Shi, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hn0, hns⟩
      by_cases h9 : n ≤ 9
      · exact Or.inl ⟨hn0, h9, hns⟩
      · exact Or.inr ⟨by omega, hns⟩
    · rintro (⟨hn0, _, hns⟩ | ⟨hn10, hns⟩)
      · exact ⟨hn0, hns⟩
      · exact ⟨by omega, hns⟩
  have hdisj : Disjoint Slo Shi := by
    rw [Set.disjoint_left]
    intro n h1 h2
    have a1 : n ≤ 9 := h1.2.1
    have a2 : 10 ≤ n := h2.1
    omega
  rw [hunion, Set.ncard_union_eq hdisj hflo hfhi, hclo, hchi]

end OMA.R_oeis_a214419_R1
