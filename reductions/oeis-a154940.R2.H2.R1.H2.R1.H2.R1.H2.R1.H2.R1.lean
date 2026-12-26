import OMAReductions.R_oeis_a154940_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154940.R2.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1054 (cases in [906, 1054]). -/

namespace OMA.R_oeis_a154940_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a154940

private lemma luc_0 : lucas 0 = 2 := by decide
private lemma luc_1 : lucas 1 = 1 := by decide
private lemma luc_2 : lucas 2 = 3 := by decide
private lemma luc_3 : lucas 3 = 4 := by decide
private lemma luc_4 : lucas 4 = 7 := by decide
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

private theorem case_906 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (906 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_908 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (908 - (lucas s + catalan t)).Prime :=
  ⟨2, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_2, cat_5]; norm_num⟩
private theorem case_910 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (910 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_912 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (912 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_914 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (914 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_916 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (916 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_918 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (918 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_920 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (920 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_922 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (922 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_924 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (924 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_926 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (926 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_928 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (928 - (lucas s + catalan t)).Prime :=
  ⟨2, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_2, cat_4]; norm_num⟩
private theorem case_930 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (930 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_932 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (932 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_934 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (934 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_936 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (936 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_938 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (938 - (lucas s + catalan t)).Prime :=
  ⟨3, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_3, cat_3]; norm_num⟩
private theorem case_940 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (940 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_942 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (942 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_944 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (944 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_946 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (946 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_948 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (948 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_950 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (950 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_952 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (952 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_954 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (954 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_956 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (956 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_958 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (958 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_960 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (960 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_962 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (962 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_964 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (964 - (lucas s + catalan t)).Prime :=
  ⟨2, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_2, cat_4]; norm_num⟩
private theorem case_966 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (966 - (lucas s + catalan t)).Prime :=
  ⟨4, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_4, cat_6]; norm_num⟩
private theorem case_968 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (968 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_970 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (970 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_972 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (972 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_974 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (974 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_976 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (976 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_978 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (978 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_980 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (980 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_982 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (982 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_984 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (984 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_986 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (986 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_988 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (988 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_990 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (990 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_992 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (992 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_994 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (994 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_996 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (996 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_998 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (998 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_1000 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1000 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_1002 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1002 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_1004 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1004 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_1006 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1006 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_1008 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1008 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_1010 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1010 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_1012 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1012 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_1014 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1014 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_1016 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1016 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_1018 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1018 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_1020 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1020 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_1022 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1022 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_1024 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1024 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_1026 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1026 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_1028 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1028 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_1030 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1030 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_1032 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1032 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_1034 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1034 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_1036 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1036 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_1038 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1038 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_1040 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1040 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_1042 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1042 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_1044 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1044 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_1046 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1046 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_1048 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1048 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_1050 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1050 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_1052 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1052 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_1054 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (1054 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩

private theorem block_906_930 (n : ℕ) (hlo : 906 ≤ n) (hhi : n ≤ 930) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_906
  · exfalso; exact absurd hpar (by decide)
  · exact case_908
  · exfalso; exact absurd hpar (by decide)
  · exact case_910
  · exfalso; exact absurd hpar (by decide)
  · exact case_912
  · exfalso; exact absurd hpar (by decide)
  · exact case_914
  · exfalso; exact absurd hpar (by decide)
  · exact case_916
  · exfalso; exact absurd hpar (by decide)
  · exact case_918
  · exfalso; exact absurd hpar (by decide)
  · exact case_920
  · exfalso; exact absurd hpar (by decide)
  · exact case_922
  · exfalso; exact absurd hpar (by decide)
  · exact case_924
  · exfalso; exact absurd hpar (by decide)
  · exact case_926
  · exfalso; exact absurd hpar (by decide)
  · exact case_928
  · exfalso; exact absurd hpar (by decide)
  · exact case_930
private theorem block_931_955 (n : ℕ) (hlo : 931 ≤ n) (hhi : n ≤ 955) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_932
  · exfalso; exact absurd hpar (by decide)
  · exact case_934
  · exfalso; exact absurd hpar (by decide)
  · exact case_936
  · exfalso; exact absurd hpar (by decide)
  · exact case_938
  · exfalso; exact absurd hpar (by decide)
  · exact case_940
  · exfalso; exact absurd hpar (by decide)
  · exact case_942
  · exfalso; exact absurd hpar (by decide)
  · exact case_944
  · exfalso; exact absurd hpar (by decide)
  · exact case_946
  · exfalso; exact absurd hpar (by decide)
  · exact case_948
  · exfalso; exact absurd hpar (by decide)
  · exact case_950
  · exfalso; exact absurd hpar (by decide)
  · exact case_952
  · exfalso; exact absurd hpar (by decide)
  · exact case_954
  · exfalso; exact absurd hpar (by decide)
private theorem block_956_980 (n : ℕ) (hlo : 956 ≤ n) (hhi : n ≤ 980) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_956
  · exfalso; exact absurd hpar (by decide)
  · exact case_958
  · exfalso; exact absurd hpar (by decide)
  · exact case_960
  · exfalso; exact absurd hpar (by decide)
  · exact case_962
  · exfalso; exact absurd hpar (by decide)
  · exact case_964
  · exfalso; exact absurd hpar (by decide)
  · exact case_966
  · exfalso; exact absurd hpar (by decide)
  · exact case_968
  · exfalso; exact absurd hpar (by decide)
  · exact case_970
  · exfalso; exact absurd hpar (by decide)
  · exact case_972
  · exfalso; exact absurd hpar (by decide)
  · exact case_974
  · exfalso; exact absurd hpar (by decide)
  · exact case_976
  · exfalso; exact absurd hpar (by decide)
  · exact case_978
  · exfalso; exact absurd hpar (by decide)
  · exact case_980
private theorem block_981_1005 (n : ℕ) (hlo : 981 ≤ n) (hhi : n ≤ 1005) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_982
  · exfalso; exact absurd hpar (by decide)
  · exact case_984
  · exfalso; exact absurd hpar (by decide)
  · exact case_986
  · exfalso; exact absurd hpar (by decide)
  · exact case_988
  · exfalso; exact absurd hpar (by decide)
  · exact case_990
  · exfalso; exact absurd hpar (by decide)
  · exact case_992
  · exfalso; exact absurd hpar (by decide)
  · exact case_994
  · exfalso; exact absurd hpar (by decide)
  · exact case_996
  · exfalso; exact absurd hpar (by decide)
  · exact case_998
  · exfalso; exact absurd hpar (by decide)
  · exact case_1000
  · exfalso; exact absurd hpar (by decide)
  · exact case_1002
  · exfalso; exact absurd hpar (by decide)
  · exact case_1004
  · exfalso; exact absurd hpar (by decide)
private theorem block_1006_1030 (n : ℕ) (hlo : 1006 ≤ n) (hhi : n ≤ 1030) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_1006
  · exfalso; exact absurd hpar (by decide)
  · exact case_1008
  · exfalso; exact absurd hpar (by decide)
  · exact case_1010
  · exfalso; exact absurd hpar (by decide)
  · exact case_1012
  · exfalso; exact absurd hpar (by decide)
  · exact case_1014
  · exfalso; exact absurd hpar (by decide)
  · exact case_1016
  · exfalso; exact absurd hpar (by decide)
  · exact case_1018
  · exfalso; exact absurd hpar (by decide)
  · exact case_1020
  · exfalso; exact absurd hpar (by decide)
  · exact case_1022
  · exfalso; exact absurd hpar (by decide)
  · exact case_1024
  · exfalso; exact absurd hpar (by decide)
  · exact case_1026
  · exfalso; exact absurd hpar (by decide)
  · exact case_1028
  · exfalso; exact absurd hpar (by decide)
  · exact case_1030
private theorem block_1031_1054 (n : ℕ) (hlo : 1031 ≤ n) (hhi : n ≤ 1054) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_1032
  · exfalso; exact absurd hpar (by decide)
  · exact case_1034
  · exfalso; exact absurd hpar (by decide)
  · exact case_1036
  · exfalso; exact absurd hpar (by decide)
  · exact case_1038
  · exfalso; exact absurd hpar (by decide)
  · exact case_1040
  · exfalso; exact absurd hpar (by decide)
  · exact case_1042
  · exfalso; exact absurd hpar (by decide)
  · exact case_1044
  · exfalso; exact absurd hpar (by decide)
  · exact case_1046
  · exfalso; exact absurd hpar (by decide)
  · exact case_1048
  · exfalso; exact absurd hpar (by decide)
  · exact case_1050
  · exfalso; exact absurd hpar (by decide)
  · exact case_1052
  · exfalso; exact absurd hpar (by decide)
  · exact case_1054

def H1 : Prop := ∀ n : ℕ, 904 < n → n ≤ 1054 → n % 2 = 0 → ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

def H2 : Prop := ∀ n : ℕ, 1054 < n → n % 2 = 0 → ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi hpar
  have h1 : 906 ≤ n := by omega
  rcases Nat.lt_or_ge n 931 with h931 | h931
  · exact block_906_930 n h1 (Nat.lt_succ_iff.mp h931) hpar
  rcases Nat.lt_or_ge n 956 with h956 | h956
  · exact block_931_955 n h931 (Nat.lt_succ_iff.mp h956) hpar
  rcases Nat.lt_or_ge n 981 with h981 | h981
  · exact block_956_980 n h956 (Nat.lt_succ_iff.mp h981) hpar
  rcases Nat.lt_or_ge n 1006 with h1006 | h1006
  · exact block_981_1005 n h981 (Nat.lt_succ_iff.mp h1006) hpar
  rcases Nat.lt_or_ge n 1031 with h1031 | h1031
  · exact block_1006_1030 n h1006 (Nat.lt_succ_iff.mp h1031) hpar
  exact block_1031_1054 n h1031 hhi hpar

theorem main : H1 → H2 → OMA.R_oeis_a154940_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo hpar
  by_cases hle : n ≤ 1054
  · exact h1 n hlo hle hpar
  · exact h2 n (by omega) hpar

end OMA.R_oeis_a154940_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
