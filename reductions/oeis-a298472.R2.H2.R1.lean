import OMAReductions.R_oeis_a298472_R2

namespace OMA.R_oeis_a298472_R2_H2_R1

/-- Unconditional elimination of same-row pairs `n = m` and quadratic-versus-higher upward pairs `k = 2 ∧ n ≤ m` across all normalized nontrivial binomial neighbors `C(n, k) = C(m, l) + 1`. -/
def H1 : Prop :=
  ∀ n k m l : ℕ, 2 ≤ k → 2 * k ≤ n → 2 ≤ l → 2 * l ≤ m →
    (n = m ∨ (k = 2 ∧ n ≤ m)) →
    n.choose k = m.choose l + 1 →
    n.choose k ∈ ({21, 36, 56, 253, 496, 561, 1771, 2926, 3655, 5985,
      26335, 2895621, 2919736, 6471003, 21474181, 48792381, 346700278, 402073903, 1260501229261,
      12864662659597529} : Set ℕ)

/-- Remaining distinct-row pairs `n ≠ m` with `¬ (k = 2 ∧ n ≤ m)`. -/
def H2 : Prop :=
  ∀ n k m l : ℕ, 2 ≤ k → 2 * k ≤ n → 2 ≤ l → 2 * l ≤ m →
    ¬ (n = m ∨ (k = 2 ∧ n ≤ m)) →
    n.choose k = m.choose l + 1 →
    let D := max (max (n - m) (m - n)) (max (max (k - l) (l - k)) (max ((n - k) - (m - l)) ((m - l) - (n - k))))
    max n m ≤ 4 * (2 * D + 1) ^ 2 + 4 → n.choose k ∈ ({21, 36, 56, 253, 496, 561, 1771, 2926, 3655, 5985,
      26335, 2895621, 2919736, 6471003, 21474181, 48792381, 346700278, 402073903, 1260501229261,
      12864662659597529} : Set ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a298472_R2.H2 := by
  intro h1 h2 n k m l hk hn hl hm heq
  dsimp only []
  intro hbound
  by_cases hcase : n = m ∨ (k = 2 ∧ n ≤ m)
  · exact h1 n k m l hk hn hl hm hcase heq
  · exact h2 n k m l hk hn hl hm hcase heq hbound

end OMA.R_oeis_a298472_R2_H2_R1
