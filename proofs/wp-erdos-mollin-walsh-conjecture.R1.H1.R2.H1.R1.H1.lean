import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1
import Mathlib

/-!
Certifies `OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1.H1`:
For every squarefree `d ≤ 300` with `d ≡ 7 (mod 8)`, we exhibit the fundamental Pell solution
`(X, Y)` to `X^2 = 1 + d * Y^2` with `0 < Y` and `¬ d ∣ Y`. Since `d ∤ Y`, no multiple `d * z`
belongs to `Y.divisors`, making the final implication vacuously true.
-/

open OMA.S_wp_erdos_mollin_walsh_conjecture

private def pellTable : List (ℕ × ℕ × ℕ) :=
  [(7, 8, 3), (15, 4, 1), (23, 24, 5), (31, 1520, 273), (39, 25, 4), (47, 48, 7),
   (55, 89, 12), (71, 3480, 413), (79, 80, 9), (87, 28, 3), (95, 39, 4),
   (103, 227528, 22419), (111, 295, 28), (119, 120, 11), (127, 4730624, 419775),
   (143, 12, 1), (151, 1728148040, 140634693), (159, 1324, 105), (167, 168, 13),
   (183, 487, 36), (191, 8994000, 650783), (199, 16266196520, 1153080099),
   (215, 44, 3), (223, 224, 15), (231, 76, 5), (239, 6195120, 400729),
   (247, 85292, 5427), (255, 16, 1), (263, 139128, 8579),
   (271, 115974983600, 7044978537), (287, 288, 17), (295, 2024999, 117900)]

private lemma table_valid :
    pellTable.all (fun t =>
      decide (0 < t.2.2 ∧ t.2.1 ^ 2 = 1 + t.1 * t.2.2 ^ 2 ∧ t.2.2 % t.1 ≠ 0)) = true := by
  decide +kernel

private lemma table_covers :
    (List.range 301).all (fun d =>
      decide (d % 8 = 7 → (∀ p ∈ List.range 18, 2 ≤ p → ¬ p * p ∣ d) →
        pellTable.any (fun t => decide (t.1 = d)))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1.H1 := by
  intro d hle hsf hmod _ _
  have hmem_range : d ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hcov := of_decide_eq_true (List.all_eq_true.mp table_covers d hmem_range)
  have hnosq : ∀ p ∈ List.range 18, 2 ≤ p → ¬ p * p ∣ d := by
    intro p _ hp2 hdv
    have hu : IsUnit p := hsf p hdv
    rw [Nat.isUnit_iff] at hu
    omega
  have hany := hcov hmod hnosq
  obtain ⟨t, ht_mem, ht_eq⟩ := List.any_eq_true.mp hany
  have htd : t.1 = d := of_decide_eq_true ht_eq
  have hval := of_decide_eq_true (List.all_eq_true.mp table_valid t ht_mem)
  rw [htd] at hval
  refine ⟨t.2.1, t.2.2, hval.1, hval.2.1, ?_⟩
  intro s z _ hdz _ _
  have hdvd : d * z ∣ t.2.2 := Nat.dvd_of_mem_divisors hdz
  have hdy : d ∣ t.2.2 := dvd_trans (dvd_mul_right d z) hdvd
  exact hval.2.2 (Nat.mod_eq_zero_of_dvd hdy)
