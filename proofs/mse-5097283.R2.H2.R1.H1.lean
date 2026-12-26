import OMAReductions.R_mse_5097283_R2_H2_R1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
private theorem checked : ∀ i : Fin 25, ∀ j : Fin 40,
    let n := 10001 + 40*i.val + j.val
    3 ^ n ≤ (2 ^ n - (3 ^ (n+1) % 2 ^ n)) * 2 ^ n := by decide +kernel

theorem OMA.solution : OMA.R_mse_5097283_R2_H2_R1.H1 := by
  intro n hl hu
  have ht := checked ⟨(n-10001)/40, by omega⟩ ⟨(n-10001)%40, by omega⟩
  dsimp only at ht
  rw [show 10001 + 40*((n-10001)/40) + (n-10001)%40 = n by omega] at ht
  exact ht
