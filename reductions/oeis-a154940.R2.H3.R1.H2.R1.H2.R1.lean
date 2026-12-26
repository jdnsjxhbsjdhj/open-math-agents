import OMAReductions.R_oeis_a154940_R2_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154940.R2.H3.R1.H2.R1 at n = 753 (cases in [605, 753]). -/

namespace OMA.R_oeis_a154940_R2_H3_R1_H2_R1_H2_R1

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

private theorem case_605 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (605 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_607 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (607 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_609 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (609 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_611 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (611 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_613 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (613 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_615 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (615 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_617 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (617 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_619 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (619 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_621 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (621 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_623 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (623 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_625 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (625 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_627 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (627 - (lucas s + catalan t)).Prime :=
  ⟨1, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_1, cat_7]; norm_num⟩
private theorem case_629 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (629 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_631 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (631 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_633 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (633 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_635 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (635 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_637 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (637 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_639 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (639 - (lucas s + catalan t)).Prime :=
  ⟨2, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_2, cat_3]; norm_num⟩
private theorem case_641 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (641 - (lucas s + catalan t)).Prime :=
  ⟨1, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_1, cat_7]; norm_num⟩
private theorem case_643 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (643 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_645 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (645 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_647 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (647 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_649 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (649 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_651 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (651 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_653 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (653 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_655 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (655 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_657 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (657 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_659 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (659 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_661 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (661 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_663 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (663 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_665 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (665 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_667 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (667 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_669 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (669 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_671 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (671 - (lucas s + catalan t)).Prime :=
  ⟨1, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_1, cat_7]; norm_num⟩
private theorem case_673 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (673 - (lucas s + catalan t)).Prime :=
  ⟨2, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_2, cat_7]; norm_num⟩
private theorem case_675 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (675 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_677 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (677 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_679 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (679 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_681 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (681 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_683 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (683 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_685 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (685 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_687 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (687 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_689 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (689 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_691 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (691 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_693 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (693 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_695 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (695 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_697 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (697 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_699 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (699 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_701 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (701 - (lucas s + catalan t)).Prime :=
  ⟨1, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_1, cat_7]; norm_num⟩
private theorem case_703 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (703 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_705 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (705 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_707 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (707 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_709 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (709 - (lucas s + catalan t)).Prime :=
  ⟨2, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_2, cat_3]; norm_num⟩
private theorem case_711 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (711 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_713 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (713 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_715 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (715 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_717 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (717 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_719 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (719 - (lucas s + catalan t)).Prime :=
  ⟨3, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 3) h, fun h => absurd h not_pow2_4⟩, by rw [luc_3, cat_4]; norm_num⟩
private theorem case_721 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (721 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_723 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (723 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_725 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (725 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_727 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (727 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_729 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (729 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_731 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (731 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_733 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (733 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_735 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (735 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_737 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (737 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_739 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (739 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_741 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (741 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_743 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (743 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_745 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (745 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_747 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (747 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_749 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (749 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_751 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (751 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_753 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (753 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩

private theorem block_605_629 (n : ℕ) (hlo : 605 ≤ n) (hhi : n ≤ 629) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_605
  · exfalso; exact absurd hpar (by decide)
  · exact case_607
  · exfalso; exact absurd hpar (by decide)
  · exact case_609
  · exfalso; exact absurd hpar (by decide)
  · exact case_611
  · exfalso; exact absurd hpar (by decide)
  · exact case_613
  · exfalso; exact absurd hpar (by decide)
  · exact case_615
  · exfalso; exact absurd hpar (by decide)
  · exact case_617
  · exfalso; exact absurd hpar (by decide)
  · exact case_619
  · exfalso; exact absurd hpar (by decide)
  · exact case_621
  · exfalso; exact absurd hpar (by decide)
  · exact case_623
  · exfalso; exact absurd hpar (by decide)
  · exact case_625
  · exfalso; exact absurd hpar (by decide)
  · exact case_627
  · exfalso; exact absurd hpar (by decide)
  · exact case_629
private theorem block_630_654 (n : ℕ) (hlo : 630 ≤ n) (hhi : n ≤ 654) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_631
  · exfalso; exact absurd hpar (by decide)
  · exact case_633
  · exfalso; exact absurd hpar (by decide)
  · exact case_635
  · exfalso; exact absurd hpar (by decide)
  · exact case_637
  · exfalso; exact absurd hpar (by decide)
  · exact case_639
  · exfalso; exact absurd hpar (by decide)
  · exact case_641
  · exfalso; exact absurd hpar (by decide)
  · exact case_643
  · exfalso; exact absurd hpar (by decide)
  · exact case_645
  · exfalso; exact absurd hpar (by decide)
  · exact case_647
  · exfalso; exact absurd hpar (by decide)
  · exact case_649
  · exfalso; exact absurd hpar (by decide)
  · exact case_651
  · exfalso; exact absurd hpar (by decide)
  · exact case_653
  · exfalso; exact absurd hpar (by decide)
private theorem block_655_679 (n : ℕ) (hlo : 655 ≤ n) (hhi : n ≤ 679) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_655
  · exfalso; exact absurd hpar (by decide)
  · exact case_657
  · exfalso; exact absurd hpar (by decide)
  · exact case_659
  · exfalso; exact absurd hpar (by decide)
  · exact case_661
  · exfalso; exact absurd hpar (by decide)
  · exact case_663
  · exfalso; exact absurd hpar (by decide)
  · exact case_665
  · exfalso; exact absurd hpar (by decide)
  · exact case_667
  · exfalso; exact absurd hpar (by decide)
  · exact case_669
  · exfalso; exact absurd hpar (by decide)
  · exact case_671
  · exfalso; exact absurd hpar (by decide)
  · exact case_673
  · exfalso; exact absurd hpar (by decide)
  · exact case_675
  · exfalso; exact absurd hpar (by decide)
  · exact case_677
  · exfalso; exact absurd hpar (by decide)
  · exact case_679
private theorem block_680_704 (n : ℕ) (hlo : 680 ≤ n) (hhi : n ≤ 704) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_681
  · exfalso; exact absurd hpar (by decide)
  · exact case_683
  · exfalso; exact absurd hpar (by decide)
  · exact case_685
  · exfalso; exact absurd hpar (by decide)
  · exact case_687
  · exfalso; exact absurd hpar (by decide)
  · exact case_689
  · exfalso; exact absurd hpar (by decide)
  · exact case_691
  · exfalso; exact absurd hpar (by decide)
  · exact case_693
  · exfalso; exact absurd hpar (by decide)
  · exact case_695
  · exfalso; exact absurd hpar (by decide)
  · exact case_697
  · exfalso; exact absurd hpar (by decide)
  · exact case_699
  · exfalso; exact absurd hpar (by decide)
  · exact case_701
  · exfalso; exact absurd hpar (by decide)
  · exact case_703
  · exfalso; exact absurd hpar (by decide)
private theorem block_705_729 (n : ℕ) (hlo : 705 ≤ n) (hhi : n ≤ 729) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_705
  · exfalso; exact absurd hpar (by decide)
  · exact case_707
  · exfalso; exact absurd hpar (by decide)
  · exact case_709
  · exfalso; exact absurd hpar (by decide)
  · exact case_711
  · exfalso; exact absurd hpar (by decide)
  · exact case_713
  · exfalso; exact absurd hpar (by decide)
  · exact case_715
  · exfalso; exact absurd hpar (by decide)
  · exact case_717
  · exfalso; exact absurd hpar (by decide)
  · exact case_719
  · exfalso; exact absurd hpar (by decide)
  · exact case_721
  · exfalso; exact absurd hpar (by decide)
  · exact case_723
  · exfalso; exact absurd hpar (by decide)
  · exact case_725
  · exfalso; exact absurd hpar (by decide)
  · exact case_727
  · exfalso; exact absurd hpar (by decide)
  · exact case_729
private theorem block_730_753 (n : ℕ) (hlo : 730 ≤ n) (hhi : n ≤ 753) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_731
  · exfalso; exact absurd hpar (by decide)
  · exact case_733
  · exfalso; exact absurd hpar (by decide)
  · exact case_735
  · exfalso; exact absurd hpar (by decide)
  · exact case_737
  · exfalso; exact absurd hpar (by decide)
  · exact case_739
  · exfalso; exact absurd hpar (by decide)
  · exact case_741
  · exfalso; exact absurd hpar (by decide)
  · exact case_743
  · exfalso; exact absurd hpar (by decide)
  · exact case_745
  · exfalso; exact absurd hpar (by decide)
  · exact case_747
  · exfalso; exact absurd hpar (by decide)
  · exact case_749
  · exfalso; exact absurd hpar (by decide)
  · exact case_751
  · exfalso; exact absurd hpar (by decide)
  · exact case_753

def H1 : Prop := ∀ n : ℕ, 603 < n → n ≤ 753 → n % 2 = 1 → ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

def H2 : Prop := ∀ n : ℕ, 753 < n → n % 2 = 1 → ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi hpar
  have h1 : 605 ≤ n := by omega
  rcases Nat.lt_or_ge n 630 with h630 | h630
  · exact block_605_629 n h1 (Nat.lt_succ_iff.mp h630) hpar
  rcases Nat.lt_or_ge n 655 with h655 | h655
  · exact block_630_654 n h630 (Nat.lt_succ_iff.mp h655) hpar
  rcases Nat.lt_or_ge n 680 with h680 | h680
  · exact block_655_679 n h655 (Nat.lt_succ_iff.mp h680) hpar
  rcases Nat.lt_or_ge n 705 with h705 | h705
  · exact block_680_704 n h680 (Nat.lt_succ_iff.mp h705) hpar
  rcases Nat.lt_or_ge n 730 with h730 | h730
  · exact block_705_729 n h705 (Nat.lt_succ_iff.mp h730) hpar
  exact block_730_753 n h730 hhi hpar

theorem main : H1 → H2 → OMA.R_oeis_a154940_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo hpar
  by_cases hle : n ≤ 753
  · exact h1 n hlo hle hpar
  · exact h2 n (by omega) hpar

end OMA.R_oeis_a154940_R2_H3_R1_H2_R1_H2_R1
