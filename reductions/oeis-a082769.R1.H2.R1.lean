import OMAReductions.R_oeis_a082769_R1

namespace OMA.R_oeis_a082769_R1_H2_R1

open OMA.S_oeis_a082769

/-- Every two-digit decimal extension `100 * m + r` (`r < 100`) begins with `m` in base 10. -/
def H1 : Prop :=
  ∀ m r : ℕ, r < 100 → BeginsWith (100 * m + r) m

/-- Strengthened tail `m ≥ 1000` in `A082768` additionally excluding all `k = 2` extensions `100 * m + r` (`r < 100`). -/
def H2 : Prop :=
  ∀ m : ℕ, 1000 ≤ m → InA082768 m →
    ¬ (m.Prime ∧ IsPalindrome m) →
    (∀ d : ℕ, d < 10 → ¬ ((10 * m + d).Prime ∧ IsPalindrome (10 * m + d))) →
    (∀ r : ℕ, r < 100 → ¬ ((100 * m + r).Prime ∧ IsPalindrome (100 * m + r))) →
    ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ BeginsWith p m

theorem main : H1 → H2 → OMA.R_oeis_a082769_R1.H2 := by
  intro h1 h2 m hge hm h0 h1ext
  by_cases h2ext : ∀ r : ℕ, r < 100 → ¬ ((100 * m + r).Prime ∧ IsPalindrome (100 * m + r))
  · exact h2 m hge hm h0 h1ext h2ext
  · obtain ⟨r, hr⟩ := Classical.not_forall.mp h2ext
    obtain ⟨hrlt, hnot⟩ := Classical.not_imp.mp hr
    have hpr : (100 * m + r).Prime ∧ IsPalindrome (100 * m + r) := Classical.not_not.mp hnot
    exact ⟨100 * m + r, hpr.1, hpr.2, h1 m r hrlt⟩

end OMA.R_oeis_a082769_R1_H2_R1
