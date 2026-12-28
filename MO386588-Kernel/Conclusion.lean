import Bounds
import Join

namespace MO386588

theorem table {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 100) : Exact n (value n) :=
  tableOf t0 lo hi

theorem firstFour : Exact 42 4 ∧ ∀ m, 2 ≤ m → m < 42 → Possible m 3 :=
  firstFourOf t0

theorem exact43 : Exact 43 3 := table (n := 43) (by decide) (by decide)
theorem exact47 : Exact 47 3 := table (n := 47) (by decide) (by decide)
theorem exact100 : Exact 100 4 := table (n := 100) (by decide) (by decide)
end MO386588
