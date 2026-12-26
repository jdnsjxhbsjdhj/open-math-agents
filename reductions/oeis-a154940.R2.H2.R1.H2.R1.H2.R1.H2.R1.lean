import OMAReductions.R_oeis_a154940_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154940.R2.H2.R1.H2.R1.H2.R1 at n = 904 (cases in [756, 904]). -/

namespace OMA.R_oeis_a154940_R2_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem case_756 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (756 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_758 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (758 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_760 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (760 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_762 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (762 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_764 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (764 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_766 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (766 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_768 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (768 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_770 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (770 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_772 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (772 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_774 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (774 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_776 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (776 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_778 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (778 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_780 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (780 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_782 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (782 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_784 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (784 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_786 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (786 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_788 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (788 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_790 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (790 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_792 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (792 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_794 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (794 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_796 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (796 - (lucas s + catalan t)).Prime :=
  ⟨2, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_2, cat_5]; norm_num⟩
private theorem case_798 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (798 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_800 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (800 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_802 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (802 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_804 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (804 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_806 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (806 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_808 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (808 - (lucas s + catalan t)).Prime :=
  ⟨2, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_2, cat_6]; norm_num⟩
private theorem case_810 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (810 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_812 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (812 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_814 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (814 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_816 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (816 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_818 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (818 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_820 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (820 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_822 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (822 - (lucas s + catalan t)).Prime :=
  ⟨3, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_3, cat_7]; norm_num⟩
private theorem case_824 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (824 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_826 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (826 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_828 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (828 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_830 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (830 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_832 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (832 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_834 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (834 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_836 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (836 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_838 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (838 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_840 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (840 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_842 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (842 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_844 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (844 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_846 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (846 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_848 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (848 - (lucas s + catalan t)).Prime :=
  ⟨3, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_3, cat_3]; norm_num⟩
private theorem case_850 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (850 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_852 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (852 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_854 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (854 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_856 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (856 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_858 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (858 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_860 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (860 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_862 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (862 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_864 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (864 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_866 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (866 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_868 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (868 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_870 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (870 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_872 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (872 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_874 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (874 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_876 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (876 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_878 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (878 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_880 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (880 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_882 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (882 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_884 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (884 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_886 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (886 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_888 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (888 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_890 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (890 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_892 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (892 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_894 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (894 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_896 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (896 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_898 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (898 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_900 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (900 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_902 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (902 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_904 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (904 - (lucas s + catalan t)).Prime :=
  ⟨2, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_2, cat_4]; norm_num⟩

private theorem block_756_780 (n : ℕ) (hlo : 756 ≤ n) (hhi : n ≤ 780) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_756
  · exfalso; exact absurd hpar (by decide)
  · exact case_758
  · exfalso; exact absurd hpar (by decide)
  · exact case_760
  · exfalso; exact absurd hpar (by decide)
  · exact case_762
  · exfalso; exact absurd hpar (by decide)
  · exact case_764
  · exfalso; exact absurd hpar (by decide)
  · exact case_766
  · exfalso; exact absurd hpar (by decide)
  · exact case_768
  · exfalso; exact absurd hpar (by decide)
  · exact case_770
  · exfalso; exact absurd hpar (by decide)
  · exact case_772
  · exfalso; exact absurd hpar (by decide)
  · exact case_774
  · exfalso; exact absurd hpar (by decide)
  · exact case_776
  · exfalso; exact absurd hpar (by decide)
  · exact case_778
  · exfalso; exact absurd hpar (by decide)
  · exact case_780
private theorem block_781_805 (n : ℕ) (hlo : 781 ≤ n) (hhi : n ≤ 805) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_782
  · exfalso; exact absurd hpar (by decide)
  · exact case_784
  · exfalso; exact absurd hpar (by decide)
  · exact case_786
  · exfalso; exact absurd hpar (by decide)
  · exact case_788
  · exfalso; exact absurd hpar (by decide)
  · exact case_790
  · exfalso; exact absurd hpar (by decide)
  · exact case_792
  · exfalso; exact absurd hpar (by decide)
  · exact case_794
  · exfalso; exact absurd hpar (by decide)
  · exact case_796
  · exfalso; exact absurd hpar (by decide)
  · exact case_798
  · exfalso; exact absurd hpar (by decide)
  · exact case_800
  · exfalso; exact absurd hpar (by decide)
  · exact case_802
  · exfalso; exact absurd hpar (by decide)
  · exact case_804
  · exfalso; exact absurd hpar (by decide)
private theorem block_806_830 (n : ℕ) (hlo : 806 ≤ n) (hhi : n ≤ 830) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_806
  · exfalso; exact absurd hpar (by decide)
  · exact case_808
  · exfalso; exact absurd hpar (by decide)
  · exact case_810
  · exfalso; exact absurd hpar (by decide)
  · exact case_812
  · exfalso; exact absurd hpar (by decide)
  · exact case_814
  · exfalso; exact absurd hpar (by decide)
  · exact case_816
  · exfalso; exact absurd hpar (by decide)
  · exact case_818
  · exfalso; exact absurd hpar (by decide)
  · exact case_820
  · exfalso; exact absurd hpar (by decide)
  · exact case_822
  · exfalso; exact absurd hpar (by decide)
  · exact case_824
  · exfalso; exact absurd hpar (by decide)
  · exact case_826
  · exfalso; exact absurd hpar (by decide)
  · exact case_828
  · exfalso; exact absurd hpar (by decide)
  · exact case_830
private theorem block_831_855 (n : ℕ) (hlo : 831 ≤ n) (hhi : n ≤ 855) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_832
  · exfalso; exact absurd hpar (by decide)
  · exact case_834
  · exfalso; exact absurd hpar (by decide)
  · exact case_836
  · exfalso; exact absurd hpar (by decide)
  · exact case_838
  · exfalso; exact absurd hpar (by decide)
  · exact case_840
  · exfalso; exact absurd hpar (by decide)
  · exact case_842
  · exfalso; exact absurd hpar (by decide)
  · exact case_844
  · exfalso; exact absurd hpar (by decide)
  · exact case_846
  · exfalso; exact absurd hpar (by decide)
  · exact case_848
  · exfalso; exact absurd hpar (by decide)
  · exact case_850
  · exfalso; exact absurd hpar (by decide)
  · exact case_852
  · exfalso; exact absurd hpar (by decide)
  · exact case_854
  · exfalso; exact absurd hpar (by decide)
private theorem block_856_880 (n : ℕ) (hlo : 856 ≤ n) (hhi : n ≤ 880) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_856
  · exfalso; exact absurd hpar (by decide)
  · exact case_858
  · exfalso; exact absurd hpar (by decide)
  · exact case_860
  · exfalso; exact absurd hpar (by decide)
  · exact case_862
  · exfalso; exact absurd hpar (by decide)
  · exact case_864
  · exfalso; exact absurd hpar (by decide)
  · exact case_866
  · exfalso; exact absurd hpar (by decide)
  · exact case_868
  · exfalso; exact absurd hpar (by decide)
  · exact case_870
  · exfalso; exact absurd hpar (by decide)
  · exact case_872
  · exfalso; exact absurd hpar (by decide)
  · exact case_874
  · exfalso; exact absurd hpar (by decide)
  · exact case_876
  · exfalso; exact absurd hpar (by decide)
  · exact case_878
  · exfalso; exact absurd hpar (by decide)
  · exact case_880
private theorem block_881_904 (n : ℕ) (hlo : 881 ≤ n) (hhi : n ≤ 904) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_882
  · exfalso; exact absurd hpar (by decide)
  · exact case_884
  · exfalso; exact absurd hpar (by decide)
  · exact case_886
  · exfalso; exact absurd hpar (by decide)
  · exact case_888
  · exfalso; exact absurd hpar (by decide)
  · exact case_890
  · exfalso; exact absurd hpar (by decide)
  · exact case_892
  · exfalso; exact absurd hpar (by decide)
  · exact case_894
  · exfalso; exact absurd hpar (by decide)
  · exact case_896
  · exfalso; exact absurd hpar (by decide)
  · exact case_898
  · exfalso; exact absurd hpar (by decide)
  · exact case_900
  · exfalso; exact absurd hpar (by decide)
  · exact case_902
  · exfalso; exact absurd hpar (by decide)
  · exact case_904

def H1 : Prop := ∀ n : ℕ, 754 < n → n ≤ 904 → n % 2 = 0 → ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

def H2 : Prop := ∀ n : ℕ, 904 < n → n % 2 = 0 → ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi hpar
  have h1 : 756 ≤ n := by omega
  rcases Nat.lt_or_ge n 781 with h781 | h781
  · exact block_756_780 n h1 (Nat.lt_succ_iff.mp h781) hpar
  rcases Nat.lt_or_ge n 806 with h806 | h806
  · exact block_781_805 n h781 (Nat.lt_succ_iff.mp h806) hpar
  rcases Nat.lt_or_ge n 831 with h831 | h831
  · exact block_806_830 n h806 (Nat.lt_succ_iff.mp h831) hpar
  rcases Nat.lt_or_ge n 856 with h856 | h856
  · exact block_831_855 n h831 (Nat.lt_succ_iff.mp h856) hpar
  rcases Nat.lt_or_ge n 881 with h881 | h881
  · exact block_856_880 n h856 (Nat.lt_succ_iff.mp h881) hpar
  exact block_881_904 n h881 hhi hpar

theorem main : H1 → H2 → OMA.R_oeis_a154940_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo hpar
  by_cases hle : n ≤ 904
  · exact h1 n hlo hle hpar
  · exact h2 n (by omega) hpar

end OMA.R_oeis_a154940_R2_H2_R1_H2_R1_H2_R1_H2_R1
