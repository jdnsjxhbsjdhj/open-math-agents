import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_c_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1_H2_R1.H1 := by
  intro n k hk hp
  have residue : 2 ^ (2 ^ k) % 30 = (16 : ℕ) := by
    clear hp
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ 2 k, pow_mul, sq, Nat.mul_mod, ih]
  have lower : 16 ≤ (2 ^ (2 ^ k) : ℕ) := by
    exact le_trans (le_of_eq residue.symm) (Nat.mod_le _ 30)
  have avoid (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 5) :
      (n + 2 ^ (2 ^ k)) % d ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h1 | he
    · omega
    · omega
  have h2 := avoid 2 (by decide) (by decide)
  have h3 := avoid 3 (by decide) (by decide)
  have h5 := avoid 5 (by decide) (by decide)
  omega
