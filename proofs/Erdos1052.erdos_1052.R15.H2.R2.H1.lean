import OMAReductions.R_Erdos1052_erdos_1052_R15_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R15_H2_R2.H1 := by
  intro p e h
  have liftOdd (x k : ℕ) (hk : Odd k) : 1 + x ∣ 1 + x ^ k := by
    simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow 1 x
  rcases not_and_or.mp h with h | h
  · have he : Odd e := Nat.odd_iff.mpr (by omega)
    have hd : 3 ∣ 1 + p ∨ 5 ∣ 1 + p := by omega
    exact hd.imp (fun d => d.trans (liftOdd p e he)) (fun d => d.trans (liftOdd p e he))
  · right
    have he : Odd (e / 2) := Nat.odd_iff.mpr (by omega)
    rw [show e = 2 * (e / 2) by omega, pow_mul]
    refine dvd_trans ?_ (liftOdd (p ^ 2) (e / 2) he)
    have hp : p % 5 = 2 ∨ p % 5 = 3 := by omega
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    rcases hp with hp | hp <;> rw [hp] <;> decide
