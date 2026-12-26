import OMAReductions.R_oeis_a154940_R2_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154940.R2.H2.R1.H2.R1 at n = 754 (cases in [606, 754]). -/

namespace OMA.R_oeis_a154940_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a154940

private lemma luc_0 : lucas 0 = 2 := by decide
private lemma luc_1 : lucas 1 = 1 := by decide
private lemma luc_2 : lucas 2 = 3 := by decide
private lemma luc_3 : lucas 3 = 4 := by decide
private lemma luc_5 : lucas 5 = 11 := by decide
private lemma luc_6 : lucas 6 = 18 := by decide
private lemma luc_9 : lucas 9 = 76 := by decide
private lemma cat_0 : catalan 0 = 1 := catalan_zero
private lemma cat_2 : catalan 2 = 2 := by rw [catalan_eq_centralBinom_div]; decide
private lemma cat_3 : catalan 3 = 5 := by rw [catalan_eq_centralBinom_div]; decide
private lemma cat_4 : catalan 4 = 14 := by rw [catalan_eq_centralBinom_div]; decide
private lemma cat_5 : catalan 5 = 42 := by rw [catalan_eq_centralBinom_div]; decide
private lemma cat_6 : catalan 6 = 132 := by rw [catalan_eq_centralBinom_div]; decide
private lemma cat_7 : catalan 7 = 429 := by rw [catalan_eq_centralBinom_div]; decide
private lemma pow2_0 : ∃ k : ℕ, 0 + 1 = 2 ^ k := ⟨0, by norm_num⟩
private lemma not_pow2_2 : ¬ ∃ k : ℕ, 2 + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  have hlt : k < 3 := by
    by_contra hge
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> norm_num at hk
private lemma pow2_3 : ∃ k : ℕ, 3 + 1 = 2 ^ k := ⟨2, by norm_num⟩
private lemma not_pow2_4 : ¬ ∃ k : ℕ, 4 + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  have hlt : k < 4 := by
    by_contra hge
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> norm_num at hk
private lemma not_pow2_5 : ¬ ∃ k : ℕ, 5 + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  have hlt : k < 4 := by
    by_contra hge
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> norm_num at hk
private lemma not_pow2_6 : ¬ ∃ k : ℕ, 6 + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  have hlt : k < 4 := by
    by_contra hge
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> norm_num at hk
private lemma pow2_7 : ∃ k : ℕ, 7 + 1 = 2 ^ k := ⟨3, by norm_num⟩

private theorem case_606 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (606 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_608 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (608 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_610 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (610 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_612 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (612 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_614 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (614 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_616 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (616 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_618 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (618 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_620 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (620 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_622 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (622 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_624 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (624 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_626 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (626 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_628 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (628 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_630 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (630 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_632 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (632 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_634 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (634 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_636 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (636 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_638 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (638 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_640 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (640 - (lucas s + catalan t)).Prime :=
  ⟨3, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_3, cat_3]; norm_num⟩
private theorem case_642 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (642 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_644 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (644 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_646 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (646 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_648 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (648 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_650 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (650 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_652 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (652 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_654 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (654 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_656 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (656 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_658 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (658 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_660 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (660 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_662 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (662 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_664 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (664 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_666 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (666 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_668 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (668 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_670 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (670 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_672 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (672 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_674 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (674 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_676 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (676 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_678 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (678 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_680 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (680 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_682 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (682 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_684 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (684 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_686 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (686 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_688 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (688 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_690 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (690 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_692 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (692 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_694 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (694 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_696 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (696 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_698 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (698 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_700 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (700 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_702 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (702 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_704 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (704 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_706 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (706 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_708 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (708 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_710 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (710 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_712 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (712 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_714 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (714 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_716 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (716 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_718 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (718 - (lucas s + catalan t)).Prime :=
  ⟨2, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_2, cat_4]; norm_num⟩
private theorem case_720 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (720 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_722 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (722 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_724 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (724 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_726 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (726 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_728 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (728 - (lucas s + catalan t)).Prime :=
  ⟨2, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_2, cat_5]; norm_num⟩
private theorem case_730 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (730 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_732 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (732 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_734 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (734 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_736 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (736 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_738 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (738 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_740 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (740 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_742 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (742 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_744 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (744 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_746 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (746 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_748 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (748 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_750 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (750 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_752 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (752 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_754 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (754 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩

private theorem block_606_630 (n : ℕ) (hlo : 606 ≤ n) (hhi : n ≤ 630) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_606
  · exfalso; exact absurd hpar (by decide)
  · exact case_608
  · exfalso; exact absurd hpar (by decide)
  · exact case_610
  · exfalso; exact absurd hpar (by decide)
  · exact case_612
  · exfalso; exact absurd hpar (by decide)
  · exact case_614
  · exfalso; exact absurd hpar (by decide)
  · exact case_616
  · exfalso; exact absurd hpar (by decide)
  · exact case_618
  · exfalso; exact absurd hpar (by decide)
  · exact case_620
  · exfalso; exact absurd hpar (by decide)
  · exact case_622
  · exfalso; exact absurd hpar (by decide)
  · exact case_624
  · exfalso; exact absurd hpar (by decide)
  · exact case_626
  · exfalso; exact absurd hpar (by decide)
  · exact case_628
  · exfalso; exact absurd hpar (by decide)
  · exact case_630
private theorem block_631_655 (n : ℕ) (hlo : 631 ≤ n) (hhi : n ≤ 655) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_632
  · exfalso; exact absurd hpar (by decide)
  · exact case_634
  · exfalso; exact absurd hpar (by decide)
  · exact case_636
  · exfalso; exact absurd hpar (by decide)
  · exact case_638
  · exfalso; exact absurd hpar (by decide)
  · exact case_640
  · exfalso; exact absurd hpar (by decide)
  · exact case_642
  · exfalso; exact absurd hpar (by decide)
  · exact case_644
  · exfalso; exact absurd hpar (by decide)
  · exact case_646
  · exfalso; exact absurd hpar (by decide)
  · exact case_648
  · exfalso; exact absurd hpar (by decide)
  · exact case_650
  · exfalso; exact absurd hpar (by decide)
  · exact case_652
  · exfalso; exact absurd hpar (by decide)
  · exact case_654
  · exfalso; exact absurd hpar (by decide)
private theorem block_656_680 (n : ℕ) (hlo : 656 ≤ n) (hhi : n ≤ 680) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_656
  · exfalso; exact absurd hpar (by decide)
  · exact case_658
  · exfalso; exact absurd hpar (by decide)
  · exact case_660
  · exfalso; exact absurd hpar (by decide)
  · exact case_662
  · exfalso; exact absurd hpar (by decide)
  · exact case_664
  · exfalso; exact absurd hpar (by decide)
  · exact case_666
  · exfalso; exact absurd hpar (by decide)
  · exact case_668
  · exfalso; exact absurd hpar (by decide)
  · exact case_670
  · exfalso; exact absurd hpar (by decide)
  · exact case_672
  · exfalso; exact absurd hpar (by decide)
  · exact case_674
  · exfalso; exact absurd hpar (by decide)
  · exact case_676
  · exfalso; exact absurd hpar (by decide)
  · exact case_678
  · exfalso; exact absurd hpar (by decide)
  · exact case_680
private theorem block_681_705 (n : ℕ) (hlo : 681 ≤ n) (hhi : n ≤ 705) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_682
  · exfalso; exact absurd hpar (by decide)
  · exact case_684
  · exfalso; exact absurd hpar (by decide)
  · exact case_686
  · exfalso; exact absurd hpar (by decide)
  · exact case_688
  · exfalso; exact absurd hpar (by decide)
  · exact case_690
  · exfalso; exact absurd hpar (by decide)
  · exact case_692
  · exfalso; exact absurd hpar (by decide)
  · exact case_694
  · exfalso; exact absurd hpar (by decide)
  · exact case_696
  · exfalso; exact absurd hpar (by decide)
  · exact case_698
  · exfalso; exact absurd hpar (by decide)
  · exact case_700
  · exfalso; exact absurd hpar (by decide)
  · exact case_702
  · exfalso; exact absurd hpar (by decide)
  · exact case_704
  · exfalso; exact absurd hpar (by decide)
private theorem block_706_730 (n : ℕ) (hlo : 706 ≤ n) (hhi : n ≤ 730) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_706
  · exfalso; exact absurd hpar (by decide)
  · exact case_708
  · exfalso; exact absurd hpar (by decide)
  · exact case_710
  · exfalso; exact absurd hpar (by decide)
  · exact case_712
  · exfalso; exact absurd hpar (by decide)
  · exact case_714
  · exfalso; exact absurd hpar (by decide)
  · exact case_716
  · exfalso; exact absurd hpar (by decide)
  · exact case_718
  · exfalso; exact absurd hpar (by decide)
  · exact case_720
  · exfalso; exact absurd hpar (by decide)
  · exact case_722
  · exfalso; exact absurd hpar (by decide)
  · exact case_724
  · exfalso; exact absurd hpar (by decide)
  · exact case_726
  · exfalso; exact absurd hpar (by decide)
  · exact case_728
  · exfalso; exact absurd hpar (by decide)
  · exact case_730
private theorem block_731_754 (n : ℕ) (hlo : 731 ≤ n) (hhi : n ≤ 754) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_732
  · exfalso; exact absurd hpar (by decide)
  · exact case_734
  · exfalso; exact absurd hpar (by decide)
  · exact case_736
  · exfalso; exact absurd hpar (by decide)
  · exact case_738
  · exfalso; exact absurd hpar (by decide)
  · exact case_740
  · exfalso; exact absurd hpar (by decide)
  · exact case_742
  · exfalso; exact absurd hpar (by decide)
  · exact case_744
  · exfalso; exact absurd hpar (by decide)
  · exact case_746
  · exfalso; exact absurd hpar (by decide)
  · exact case_748
  · exfalso; exact absurd hpar (by decide)
  · exact case_750
  · exfalso; exact absurd hpar (by decide)
  · exact case_752
  · exfalso; exact absurd hpar (by decide)
  · exact case_754

def H1 : Prop := ∀ n : ℕ, 604 < n → n ≤ 754 → n % 2 = 0 → ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

def H2 : Prop := ∀ n : ℕ, 754 < n → n % 2 = 0 → ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi hpar
  have h1 : 606 ≤ n := by omega
  rcases Nat.lt_or_ge n 631 with h631 | h631
  · exact block_606_630 n h1 (Nat.lt_succ_iff.mp h631) hpar
  rcases Nat.lt_or_ge n 656 with h656 | h656
  · exact block_631_655 n h631 (Nat.lt_succ_iff.mp h656) hpar
  rcases Nat.lt_or_ge n 681 with h681 | h681
  · exact block_656_680 n h656 (Nat.lt_succ_iff.mp h681) hpar
  rcases Nat.lt_or_ge n 706 with h706 | h706
  · exact block_681_705 n h681 (Nat.lt_succ_iff.mp h706) hpar
  rcases Nat.lt_or_ge n 731 with h731 | h731
  · exact block_706_730 n h706 (Nat.lt_succ_iff.mp h731) hpar
  exact block_731_754 n h731 hhi hpar

theorem main : H1 → H2 → OMA.R_oeis_a154940_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo hpar
  by_cases hle : n ≤ 754
  · exact h1 n hlo hle hpar
  · exact h2 n (by omega) hpar

end OMA.R_oeis_a154940_R2_H2_R1_H2_R1_H2_R1
