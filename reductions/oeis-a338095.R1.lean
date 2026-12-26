import OMAStatements.S_oeis_a338095

-- Reduction oeis-a338095.R1 of A338095.
-- Credit: @ToshikiShimizu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 は有限範囲 n ≤ 10000 (各 n に組 (x, y, z, w) と kを与えれば計算で確認できる)、H2 は n > 10000 の未解決の残り。
-- Python での全数探索で、0 ≤ n ≤ 10000 のすべての n に表し方がある。

namespace OMA.R_oeis_a338095_R1

open OMA.S_oeis_a338095

/-- 有限範囲: `n ≤ 10000` での主張。 -/
def H1 : Prop := ∀ n : ℕ, n ≤ 10000 → 0 < a n

/-- 残りの範囲: `n > 10000` での主張。 -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338095.main := by
  intro h1 h2 n
  by_cases h : n ≤ 10000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a338095_R1
