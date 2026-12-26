import OMAReductions.R_oeis_a227760_R1_H2_R1_H2_R1

-- Credit: @wholien
open ArithmeticFunction

set_option maxRecDepth 5000 in
private theorem checkRange : ∀ n ≤ 300, 0 < n →
    sigma 1 (sigma 1 n) = sigma 1 n + n → n.Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a227760_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi composite _ eq
  exact composite (checkRange n hi lo eq)
