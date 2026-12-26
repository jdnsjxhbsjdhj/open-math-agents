import OMAStatements.S_finance_berry_two_armed_bandit

-- Reduction finance-berry-two-armed-bandit.R1 of Berry's conjecture for the finite-horizon two-armed Bernoulli bandit
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Idea (cf. Zhang-Wu, Mathematics 11(3):733 (2023), Lemma 1): the advantage of pulling arm 1 first is monotone
-- in the parameters (up in a and d, down in b and c), so moving the mean of arm 1 down to the mean of arm 2 at
-- fixed a + b only lowers it; the conjecture thus follows from its equal-mean case H1 and the monotonicity H2.

namespace OMA.R_finance_berry_two_armed_bandit_R1

open OMA.S_finance_berry_two_armed_bandit

/-- The equal-mean case of Berry's conjecture: same prior mean, arm 1 not better informed. -/
def H1 : Prop :=
  ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    a / (a + b) = c / (c + d) → pullSecond N a b c d ≤ pullFirst N a b c d

/-- Monotonicity of the advantage `pullFirst - pullSecond`: increasing in `a` and `d`, decreasing in
`b` and `c` (all parameters positive). -/
def H2 : Prop :=
  ∀ (N : ℕ) (a b c d a' b' c' d' : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < b' → 0 < c' →
    a ≤ a' → b' ≤ b → c' ≤ c → d ≤ d' →
    pullFirst N a b c d - pullSecond N a b c d ≤ pullFirst N a' b' c' d' - pullSecond N a' b' c' d'

theorem main : H1 → H2 → type_of% @OMA.S_finance_berry_two_armed_bandit.main := by
  intro h1 h2 N a b c d ha hb hc hd hinfo hmean
  have hab : 0 < a + b := by linarith
  have hcd : 0 < c + d := by linarith
  have hq : c / (c + d) + d / (c + d) = 1 := by field_simp
  have ha1 : 0 < c / (c + d) * (a + b) := by positivity
  have hb1 : 0 < d / (c + d) * (a + b) := by positivity
  have hle : c / (c + d) * (a + b) ≤ a := by
    have := mul_le_mul_of_nonneg_right hmean hab.le
    rwa [div_mul_cancel₀ _ hab.ne'] at this
  have hsum : c / (c + d) * (a + b) + d / (c + d) * (a + b) = a + b := by
    rw [← add_mul, hq, one_mul]
  have hbl : b ≤ d / (c + d) * (a + b) := by linarith
  have key := h2 N (c / (c + d) * (a + b)) (d / (c + d) * (a + b)) c d a b c d ha1 hb1 hc hd hb hc
    hle hbl le_rfl le_rfl
  have base := h1 N (c / (c + d) * (a + b)) (d / (c + d) * (a + b)) c d ha1 hb1 hc hd
    (by rw [hsum]; exact hinfo)
    (by rw [hsum, mul_div_assoc, div_self hab.ne', mul_one])
  linarith

end OMA.R_finance_berry_two_armed_bandit_R1
