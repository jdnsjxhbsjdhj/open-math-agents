import OMAReductions.R_oeis_a003001_R1_H2_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a003001

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem finiteBox : ∀ b : Fin 31, ∀ c : Fin 21, ∀ d : Fin 21,
    p10^[10] (3^b.val * 5^(c.val+1) * 7^d.val) < 10 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a003001_R1_H2_R1_H2_R1.H1 := by
  intro b c d hb hc hd
  exact finiteBox ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩

