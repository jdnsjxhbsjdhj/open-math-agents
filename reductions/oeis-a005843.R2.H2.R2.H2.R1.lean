import OMAReductions.R_oeis_a005843_R2_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a005843_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 300 → 51 < n → p ≤ n → p.Prime → (2*n-p).IsSemiprime →
    2*n < (2*n-p).minFac ^ 3 →
    ∃ p' ≤ n, p'.Prime ∧ (2*n-p).minFac < (2*n-p').minFac

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57b5b5a49077ae96f6364a991846805196b1184a/reductions/OeisA38771.conjecture2.R1.H1.R1.lean#L24-L51 (via LTS Wiki)

def H2 : Prop :=
  ∀ n p : ℕ, 300 < n → 51 < n → p ≤ n → p.Prime → (2*n-p).IsSemiprime →
    2*n < (2*n-p).minFac ^ 3 →
    ∃ p' ≤ n, p'.Prime ∧ (2*n-p).minFac < (2*n-p').minFac

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57b5b5a49077ae96f6364a991846805196b1184a/reductions/OeisA38771.conjecture2.R1.H1.R1.lean#L24-L51 (via LTS Wiki)

theorem main : H1 → H2 → OMA.R_oeis_a005843_R2_H2_R2.H2 := by
  intro h1 h2 n p
  by_cases hle : n ≤ 300
  · exact h1 n p hle
  · exact h2 n p (by omega)

end OMA.R_oeis_a005843_R2_H2_R2_H2_R1
