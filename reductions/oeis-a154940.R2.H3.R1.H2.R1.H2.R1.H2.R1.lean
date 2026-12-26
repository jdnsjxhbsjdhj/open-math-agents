import OMAReductions.R_oeis_a154940_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154940.R2.H3.R1.H2.R1.H2.R1 at n = 903 (cases in [755, 903]). -/

namespace OMA.R_oeis_a154940_R2_H3_R1_H2_R1_H2_R1_H2_R1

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

private theorem case_755 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (755 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_757 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (757 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_759 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (759 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_761 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (761 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_763 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (763 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_765 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (765 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_767 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (767 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_769 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (769 - (lucas s + catalan t)).Prime :=
  ⟨2, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_2, cat_3]; norm_num⟩
private theorem case_771 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (771 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_773 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (773 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_775 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (775 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_777 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (777 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_779 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (779 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_781 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (781 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_783 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (783 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_785 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (785 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_787 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (787 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_789 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (789 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_791 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (791 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_793 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (793 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_795 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (795 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_797 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (797 - (lucas s + catalan t)).Prime :=
  ⟨1, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_1, cat_7]; norm_num⟩
private theorem case_799 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (799 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_801 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (801 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_803 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (803 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_805 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (805 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_807 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (807 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_809 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (809 - (lucas s + catalan t)).Prime :=
  ⟨1, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_1, cat_7]; norm_num⟩
private theorem case_811 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (811 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_813 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (813 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_815 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (815 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_817 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (817 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_819 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (819 - (lucas s + catalan t)).Prime :=
  ⟨1, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_1, cat_7]; norm_num⟩
private theorem case_821 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (821 - (lucas s + catalan t)).Prime :=
  ⟨2, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_2, cat_7]; norm_num⟩
private theorem case_823 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (823 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_825 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (825 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_827 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (827 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_829 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (829 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_831 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (831 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_833 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (833 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_835 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (835 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_837 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (837 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_839 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (839 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_841 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (841 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_843 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (843 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_845 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (845 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_847 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (847 - (lucas s + catalan t)).Prime :=
  ⟨2, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_2, cat_3]; norm_num⟩
private theorem case_849 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (849 - (lucas s + catalan t)).Prime :=
  ⟨1, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_1, cat_7]; norm_num⟩
private theorem case_851 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (851 - (lucas s + catalan t)).Prime :=
  ⟨1, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_1, cat_7]; norm_num⟩
private theorem case_853 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (853 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_855 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (855 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_857 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (857 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_859 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (859 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_861 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (861 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_863 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (863 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_865 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (865 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_867 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (867 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_869 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (869 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_871 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (871 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_873 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (873 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_875 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (875 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_877 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (877 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_879 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (879 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_881 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (881 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_883 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (883 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_885 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (885 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_887 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (887 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_889 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (889 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_891 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (891 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_893 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (893 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_895 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (895 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_897 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (897 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_899 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (899 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_901 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (901 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_903 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (903 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩

private theorem block_755_779 (n : ℕ) (hlo : 755 ≤ n) (hhi : n ≤ 779) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_755
  · exfalso; exact absurd hpar (by decide)
  · exact case_757
  · exfalso; exact absurd hpar (by decide)
  · exact case_759
  · exfalso; exact absurd hpar (by decide)
  · exact case_761
  · exfalso; exact absurd hpar (by decide)
  · exact case_763
  · exfalso; exact absurd hpar (by decide)
  · exact case_765
  · exfalso; exact absurd hpar (by decide)
  · exact case_767
  · exfalso; exact absurd hpar (by decide)
  · exact case_769
  · exfalso; exact absurd hpar (by decide)
  · exact case_771
  · exfalso; exact absurd hpar (by decide)
  · exact case_773
  · exfalso; exact absurd hpar (by decide)
  · exact case_775
  · exfalso; exact absurd hpar (by decide)
  · exact case_777
  · exfalso; exact absurd hpar (by decide)
  · exact case_779
private theorem block_780_804 (n : ℕ) (hlo : 780 ≤ n) (hhi : n ≤ 804) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_781
  · exfalso; exact absurd hpar (by decide)
  · exact case_783
  · exfalso; exact absurd hpar (by decide)
  · exact case_785
  · exfalso; exact absurd hpar (by decide)
  · exact case_787
  · exfalso; exact absurd hpar (by decide)
  · exact case_789
  · exfalso; exact absurd hpar (by decide)
  · exact case_791
  · exfalso; exact absurd hpar (by decide)
  · exact case_793
  · exfalso; exact absurd hpar (by decide)
  · exact case_795
  · exfalso; exact absurd hpar (by decide)
  · exact case_797
  · exfalso; exact absurd hpar (by decide)
  · exact case_799
  · exfalso; exact absurd hpar (by decide)
  · exact case_801
  · exfalso; exact absurd hpar (by decide)
  · exact case_803
  · exfalso; exact absurd hpar (by decide)
private theorem block_805_829 (n : ℕ) (hlo : 805 ≤ n) (hhi : n ≤ 829) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_805
  · exfalso; exact absurd hpar (by decide)
  · exact case_807
  · exfalso; exact absurd hpar (by decide)
  · exact case_809
  · exfalso; exact absurd hpar (by decide)
  · exact case_811
  · exfalso; exact absurd hpar (by decide)
  · exact case_813
  · exfalso; exact absurd hpar (by decide)
  · exact case_815
  · exfalso; exact absurd hpar (by decide)
  · exact case_817
  · exfalso; exact absurd hpar (by decide)
  · exact case_819
  · exfalso; exact absurd hpar (by decide)
  · exact case_821
  · exfalso; exact absurd hpar (by decide)
  · exact case_823
  · exfalso; exact absurd hpar (by decide)
  · exact case_825
  · exfalso; exact absurd hpar (by decide)
  · exact case_827
  · exfalso; exact absurd hpar (by decide)
  · exact case_829
private theorem block_830_854 (n : ℕ) (hlo : 830 ≤ n) (hhi : n ≤ 854) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_831
  · exfalso; exact absurd hpar (by decide)
  · exact case_833
  · exfalso; exact absurd hpar (by decide)
  · exact case_835
  · exfalso; exact absurd hpar (by decide)
  · exact case_837
  · exfalso; exact absurd hpar (by decide)
  · exact case_839
  · exfalso; exact absurd hpar (by decide)
  · exact case_841
  · exfalso; exact absurd hpar (by decide)
  · exact case_843
  · exfalso; exact absurd hpar (by decide)
  · exact case_845
  · exfalso; exact absurd hpar (by decide)
  · exact case_847
  · exfalso; exact absurd hpar (by decide)
  · exact case_849
  · exfalso; exact absurd hpar (by decide)
  · exact case_851
  · exfalso; exact absurd hpar (by decide)
  · exact case_853
  · exfalso; exact absurd hpar (by decide)
private theorem block_855_879 (n : ℕ) (hlo : 855 ≤ n) (hhi : n ≤ 879) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_855
  · exfalso; exact absurd hpar (by decide)
  · exact case_857
  · exfalso; exact absurd hpar (by decide)
  · exact case_859
  · exfalso; exact absurd hpar (by decide)
  · exact case_861
  · exfalso; exact absurd hpar (by decide)
  · exact case_863
  · exfalso; exact absurd hpar (by decide)
  · exact case_865
  · exfalso; exact absurd hpar (by decide)
  · exact case_867
  · exfalso; exact absurd hpar (by decide)
  · exact case_869
  · exfalso; exact absurd hpar (by decide)
  · exact case_871
  · exfalso; exact absurd hpar (by decide)
  · exact case_873
  · exfalso; exact absurd hpar (by decide)
  · exact case_875
  · exfalso; exact absurd hpar (by decide)
  · exact case_877
  · exfalso; exact absurd hpar (by decide)
  · exact case_879
private theorem block_880_903 (n : ℕ) (hlo : 880 ≤ n) (hhi : n ≤ 903) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_881
  · exfalso; exact absurd hpar (by decide)
  · exact case_883
  · exfalso; exact absurd hpar (by decide)
  · exact case_885
  · exfalso; exact absurd hpar (by decide)
  · exact case_887
  · exfalso; exact absurd hpar (by decide)
  · exact case_889
  · exfalso; exact absurd hpar (by decide)
  · exact case_891
  · exfalso; exact absurd hpar (by decide)
  · exact case_893
  · exfalso; exact absurd hpar (by decide)
  · exact case_895
  · exfalso; exact absurd hpar (by decide)
  · exact case_897
  · exfalso; exact absurd hpar (by decide)
  · exact case_899
  · exfalso; exact absurd hpar (by decide)
  · exact case_901
  · exfalso; exact absurd hpar (by decide)
  · exact case_903

def H1 : Prop := ∀ n : ℕ, 753 < n → n ≤ 903 → n % 2 = 1 → ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

def H2 : Prop := ∀ n : ℕ, 903 < n → n % 2 = 1 → ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi hpar
  have h1 : 755 ≤ n := by omega
  rcases Nat.lt_or_ge n 780 with h780 | h780
  · exact block_755_779 n h1 (Nat.lt_succ_iff.mp h780) hpar
  rcases Nat.lt_or_ge n 805 with h805 | h805
  · exact block_780_804 n h780 (Nat.lt_succ_iff.mp h805) hpar
  rcases Nat.lt_or_ge n 830 with h830 | h830
  · exact block_805_829 n h805 (Nat.lt_succ_iff.mp h830) hpar
  rcases Nat.lt_or_ge n 855 with h855 | h855
  · exact block_830_854 n h830 (Nat.lt_succ_iff.mp h855) hpar
  rcases Nat.lt_or_ge n 880 with h880 | h880
  · exact block_855_879 n h855 (Nat.lt_succ_iff.mp h880) hpar
  exact block_880_903 n h880 hhi hpar

theorem main : H1 → H2 → OMA.R_oeis_a154940_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo hpar
  by_cases hle : n ≤ 903
  · exact h1 n hlo hle hpar
  · exact h2 n (by omega) hpar

end OMA.R_oeis_a154940_R2_H3_R1_H2_R1_H2_R1_H2_R1
