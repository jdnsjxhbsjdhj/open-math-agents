import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H1_R1

-- Credit: @TurtlesMaster1

namespace OMA.Sol_emw_H1

private def witList : List (ℕ × ℕ) :=
  [(3, 1), (3, 0), (5, 1), (39, 7), (3, 0), (7, 1), (5, 0), (3, 0), (59, 7), (9, 1), (3, 0), (5, 0), (477, 47), (3, 0), (7, 0), (2175, 193), (3, 0), (11, 0), (41571, 3383), (3, 0), (13, 1), (5, 0), (3, 0), (2999, 217), (127539, 9041), (3, 0), (5, 0), (15, 1), (3, 0), (2489, 161), (13, 0), (3, 0), (373, 23), (340551, 20687), (3, 0), (7, 0), (5, 0)]

private abbrev CheckK (k : ℕ) : Prop :=
  let d := 8 * k + 7
  let w := witList.getD k (0, 0)
  (w.2 = 0 ∧ 2 ≤ w.1 ∧ w.1 < d ∧ d % w.1 = 0) ∨
  (w.1 * w.1 = 2 + d * (w.2 * w.2) ∧ w.2 % d ≠ 0)

set_option maxRecDepth 4000 in
private lemma check_all : ∀ k < 37, CheckK k := by decide

end OMA.Sol_emw_H1

open OMA.Sol_emw_H1 in
theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro d hle hd hmod8 _ _ hall
  exfalso
  have hk : d / 8 < 37 := by omega
  have hd_eq : 8 * (d / 8) + 7 = d := by omega
  have hchk := check_all (d / 8) hk
  rcases hw : witList.getD (d / 8) (0, 0) with ⟨a, b⟩
  unfold CheckK at hchk
  rw [hw, hd_eq] at hchk
  dsimp only at hchk
  rcases hchk with ⟨_, ha2, halt, hdiv⟩ | ⟨heq, hndiv⟩
  · have hdvd : a ∣ d := Nat.dvd_of_mod_eq_zero hdiv
    rcases hd.eq_one_or_self_of_dvd a hdvd with h1 | hself <;> omega
  · have hpell : a ^ 2 = 2 + d * b ^ 2 := by nlinarith
    have hdvd : d ∣ b := hall a b hpell
    exact hndiv (Nat.mod_eq_zero_of_dvd hdvd)
