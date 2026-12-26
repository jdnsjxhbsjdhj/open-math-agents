import OMAReductions.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a249113.R1.H2.R1.H2.R1.H2.R1 at n = 770 (cases in [621, 770]). -/

namespace OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_621 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (621 + k₁ * (k₁ + 1) / 2).Prime ∧ (621 + k₂ * (k₂ + 1) / 2).Prime ∧ (621 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (622 + k₁ * (k₁ + 1) / 2).Prime ∧ (622 + k₂ * (k₂ + 1) / 2).Prime ∧ (622 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 10, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (623 + k₁ * (k₁ + 1) / 2).Prime ∧ (623 + k₂ * (k₂ + 1) / 2).Prime ∧ (623 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (624 + k₁ * (k₁ + 1) / 2).Prime ∧ (624 + k₂ * (k₂ + 1) / 2).Prime ∧ (624 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 37, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (625 + k₁ * (k₁ + 1) / 2).Prime ∧ (625 + k₂ * (k₂ + 1) / 2).Prime ∧ (625 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (626 + k₁ * (k₁ + 1) / 2).Prime ∧ (626 + k₂ * (k₂ + 1) / 2).Prime ∧ (626 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (627 + k₁ * (k₁ + 1) / 2).Prime ∧ (627 + k₂ * (k₂ + 1) / 2).Prime ∧ (627 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨28, 31, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (628 + k₁ * (k₁ + 1) / 2).Prime ∧ (628 + k₂ * (k₂ + 1) / 2).Prime ∧ (628 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (629 + k₁ * (k₁ + 1) / 2).Prime ∧ (629 + k₂ * (k₂ + 1) / 2).Prime ∧ (629 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨20, 24, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (630 + k₁ * (k₁ + 1) / 2).Prime ∧ (630 + k₂ * (k₂ + 1) / 2).Prime ∧ (630 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (631 + k₁ * (k₁ + 1) / 2).Prime ∧ (631 + k₂ * (k₂ + 1) / 2).Prime ∧ (631 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (632 + k₁ * (k₁ + 1) / 2).Prime ∧ (632 + k₂ * (k₂ + 1) / 2).Prime ∧ (632 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (633 + k₁ * (k₁ + 1) / 2).Prime ∧ (633 + k₂ * (k₂ + 1) / 2).Prime ∧ (633 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (634 + k₁ * (k₁ + 1) / 2).Prime ∧ (634 + k₂ * (k₂ + 1) / 2).Prime ∧ (634 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨14, 17, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (635 + k₁ * (k₁ + 1) / 2).Prime ∧ (635 + k₂ * (k₂ + 1) / 2).Prime ∧ (635 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (636 + k₁ * (k₁ + 1) / 2).Prime ∧ (636 + k₂ * (k₂ + 1) / 2).Prime ∧ (636 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (637 + k₁ * (k₁ + 1) / 2).Prime ∧ (637 + k₂ * (k₂ + 1) / 2).Prime ∧ (637 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (638 + k₁ * (k₁ + 1) / 2).Prime ∧ (638 + k₂ * (k₂ + 1) / 2).Prime ∧ (638 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (639 + k₁ * (k₁ + 1) / 2).Prime ∧ (639 + k₂ * (k₂ + 1) / 2).Prime ∧ (639 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 40, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (640 + k₁ * (k₁ + 1) / 2).Prime ∧ (640 + k₂ * (k₂ + 1) / 2).Prime ∧ (640 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (641 + k₁ * (k₁ + 1) / 2).Prime ∧ (641 + k₂ * (k₂ + 1) / 2).Prime ∧ (641 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (642 + k₁ * (k₁ + 1) / 2).Prime ∧ (642 + k₂ * (k₂ + 1) / 2).Prime ∧ (642 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (643 + k₁ * (k₁ + 1) / 2).Prime ∧ (643 + k₂ * (k₂ + 1) / 2).Prime ∧ (643 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 11, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (644 + k₁ * (k₁ + 1) / 2).Prime ∧ (644 + k₂ * (k₂ + 1) / 2).Prime ∧ (644 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (645 + k₁ * (k₁ + 1) / 2).Prime ∧ (645 + k₂ * (k₂ + 1) / 2).Prime ∧ (645 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 76, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (646 + k₁ * (k₁ + 1) / 2).Prime ∧ (646 + k₂ * (k₂ + 1) / 2).Prime ∧ (646 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (647 + k₁ * (k₁ + 1) / 2).Prime ∧ (647 + k₂ * (k₂ + 1) / 2).Prime ∧ (647 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (648 + k₁ * (k₁ + 1) / 2).Prime ∧ (648 + k₂ * (k₂ + 1) / 2).Prime ∧ (648 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 49, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (649 + k₁ * (k₁ + 1) / 2).Prime ∧ (649 + k₂ * (k₂ + 1) / 2).Prime ∧ (649 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (650 + k₁ * (k₁ + 1) / 2).Prime ∧ (650 + k₂ * (k₂ + 1) / 2).Prime ∧ (650 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 18, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (651 + k₁ * (k₁ + 1) / 2).Prime ∧ (651 + k₂ * (k₂ + 1) / 2).Prime ∧ (651 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (652 + k₁ * (k₁ + 1) / 2).Prime ∧ (652 + k₂ * (k₂ + 1) / 2).Prime ∧ (652 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (653 + k₁ * (k₁ + 1) / 2).Prime ∧ (653 + k₂ * (k₂ + 1) / 2).Prime ∧ (653 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (654 + k₁ * (k₁ + 1) / 2).Prime ∧ (654 + k₂ * (k₂ + 1) / 2).Prime ∧ (654 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (655 + k₁ * (k₁ + 1) / 2).Prime ∧ (655 + k₂ * (k₂ + 1) / 2).Prime ∧ (655 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (656 + k₁ * (k₁ + 1) / 2).Prime ∧ (656 + k₂ * (k₂ + 1) / 2).Prime ∧ (656 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (657 + k₁ * (k₁ + 1) / 2).Prime ∧ (657 + k₂ * (k₂ + 1) / 2).Prime ∧ (657 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨28, 31, 76, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (658 + k₁ * (k₁ + 1) / 2).Prime ∧ (658 + k₂ * (k₂ + 1) / 2).Prime ∧ (658 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (659 + k₁ * (k₁ + 1) / 2).Prime ∧ (659 + k₂ * (k₂ + 1) / 2).Prime ∧ (659 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨32, 35, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (660 + k₁ * (k₁ + 1) / 2).Prime ∧ (660 + k₂ * (k₂ + 1) / 2).Prime ∧ (660 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (661 + k₁ * (k₁ + 1) / 2).Prime ∧ (661 + k₂ * (k₂ + 1) / 2).Prime ∧ (661 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (662 + k₁ * (k₁ + 1) / 2).Prime ∧ (662 + k₂ * (k₂ + 1) / 2).Prime ∧ (662 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (663 + k₁ * (k₁ + 1) / 2).Prime ∧ (663 + k₂ * (k₂ + 1) / 2).Prime ∧ (663 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (664 + k₁ * (k₁ + 1) / 2).Prime ∧ (664 + k₂ * (k₂ + 1) / 2).Prime ∧ (664 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 10, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (665 + k₁ * (k₁ + 1) / 2).Prime ∧ (665 + k₂ * (k₂ + 1) / 2).Prime ∧ (665 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (666 + k₁ * (k₁ + 1) / 2).Prime ∧ (666 + k₂ * (k₂ + 1) / 2).Prime ∧ (666 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (667 + k₁ * (k₁ + 1) / 2).Prime ∧ (667 + k₂ * (k₂ + 1) / 2).Prime ∧ (667 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (668 + k₁ * (k₁ + 1) / 2).Prime ∧ (668 + k₂ * (k₂ + 1) / 2).Prime ∧ (668 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (669 + k₁ * (k₁ + 1) / 2).Prime ∧ (669 + k₂ * (k₂ + 1) / 2).Prime ∧ (669 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 40, 64, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (670 + k₁ * (k₁ + 1) / 2).Prime ∧ (670 + k₂ * (k₂ + 1) / 2).Prime ∧ (670 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (671 + k₁ * (k₁ + 1) / 2).Prime ∧ (671 + k₂ * (k₂ + 1) / 2).Prime ∧ (671 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 20, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (672 + k₁ * (k₁ + 1) / 2).Prime ∧ (672 + k₂ * (k₂ + 1) / 2).Prime ∧ (672 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (673 + k₁ * (k₁ + 1) / 2).Prime ∧ (673 + k₂ * (k₂ + 1) / 2).Prime ∧ (673 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (674 + k₁ * (k₁ + 1) / 2).Prime ∧ (674 + k₂ * (k₂ + 1) / 2).Prime ∧ (674 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (675 + k₁ * (k₁ + 1) / 2).Prime ∧ (675 + k₂ * (k₂ + 1) / 2).Prime ∧ (675 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 31, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (676 + k₁ * (k₁ + 1) / 2).Prime ∧ (676 + k₂ * (k₂ + 1) / 2).Prime ∧ (676 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (677 + k₁ * (k₁ + 1) / 2).Prime ∧ (677 + k₂ * (k₂ + 1) / 2).Prime ∧ (677 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (678 + k₁ * (k₁ + 1) / 2).Prime ∧ (678 + k₂ * (k₂ + 1) / 2).Prime ∧ (678 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (679 + k₁ * (k₁ + 1) / 2).Prime ∧ (679 + k₂ * (k₂ + 1) / 2).Prime ∧ (679 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 39, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (680 + k₁ * (k₁ + 1) / 2).Prime ∧ (680 + k₂ * (k₂ + 1) / 2).Prime ∧ (680 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (681 + k₁ * (k₁ + 1) / 2).Prime ∧ (681 + k₂ * (k₂ + 1) / 2).Prime ∧ (681 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (682 + k₁ * (k₁ + 1) / 2).Prime ∧ (682 + k₂ * (k₂ + 1) / 2).Prime ∧ (682 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 9, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (683 + k₁ * (k₁ + 1) / 2).Prime ∧ (683 + k₂ * (k₂ + 1) / 2).Prime ∧ (683 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (684 + k₁ * (k₁ + 1) / 2).Prime ∧ (684 + k₂ * (k₂ + 1) / 2).Prime ∧ (684 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (685 + k₁ * (k₁ + 1) / 2).Prime ∧ (685 + k₂ * (k₂ + 1) / 2).Prime ∧ (685 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (686 + k₁ * (k₁ + 1) / 2).Prime ∧ (686 + k₂ * (k₂ + 1) / 2).Prime ∧ (686 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (687 + k₁ * (k₁ + 1) / 2).Prime ∧ (687 + k₂ * (k₂ + 1) / 2).Prime ∧ (687 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (688 + k₁ * (k₁ + 1) / 2).Prime ∧ (688 + k₂ * (k₂ + 1) / 2).Prime ∧ (688 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (689 + k₁ * (k₁ + 1) / 2).Prime ∧ (689 + k₂ * (k₂ + 1) / 2).Prime ∧ (689 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 32, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (690 + k₁ * (k₁ + 1) / 2).Prime ∧ (690 + k₂ * (k₂ + 1) / 2).Prime ∧ (690 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 73, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (691 + k₁ * (k₁ + 1) / 2).Prime ∧ (691 + k₂ * (k₂ + 1) / 2).Prime ∧ (691 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (692 + k₁ * (k₁ + 1) / 2).Prime ∧ (692 + k₂ * (k₂ + 1) / 2).Prime ∧ (692 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨14, 18, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (693 + k₁ * (k₁ + 1) / 2).Prime ∧ (693 + k₂ * (k₂ + 1) / 2).Prime ∧ (693 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (694 + k₁ * (k₁ + 1) / 2).Prime ∧ (694 + k₂ * (k₂ + 1) / 2).Prime ∧ (694 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (695 + k₁ * (k₁ + 1) / 2).Prime ∧ (695 + k₂ * (k₂ + 1) / 2).Prime ∧ (695 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (696 + k₁ * (k₁ + 1) / 2).Prime ∧ (696 + k₂ * (k₂ + 1) / 2).Prime ∧ (696 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (697 + k₁ * (k₁ + 1) / 2).Prime ∧ (697 + k₂ * (k₂ + 1) / 2).Prime ∧ (697 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 19, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (698 + k₁ * (k₁ + 1) / 2).Prime ∧ (698 + k₂ * (k₂ + 1) / 2).Prime ∧ (698 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (699 + k₁ * (k₁ + 1) / 2).Prime ∧ (699 + k₂ * (k₂ + 1) / 2).Prime ∧ (699 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (700 + k₁ * (k₁ + 1) / 2).Prime ∧ (700 + k₂ * (k₂ + 1) / 2).Prime ∧ (700 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 17, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (701 + k₁ * (k₁ + 1) / 2).Prime ∧ (701 + k₂ * (k₂ + 1) / 2).Prime ∧ (701 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 20, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (702 + k₁ * (k₁ + 1) / 2).Prime ∧ (702 + k₂ * (k₂ + 1) / 2).Prime ∧ (702 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 34, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (703 + k₁ * (k₁ + 1) / 2).Prime ∧ (703 + k₂ * (k₂ + 1) / 2).Prime ∧ (703 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (704 + k₁ * (k₁ + 1) / 2).Prime ∧ (704 + k₂ * (k₂ + 1) / 2).Prime ∧ (704 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (705 + k₁ * (k₁ + 1) / 2).Prime ∧ (705 + k₂ * (k₂ + 1) / 2).Prime ∧ (705 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 31, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (706 + k₁ * (k₁ + 1) / 2).Prime ∧ (706 + k₂ * (k₂ + 1) / 2).Prime ∧ (706 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (707 + k₁ * (k₁ + 1) / 2).Prime ∧ (707 + k₂ * (k₂ + 1) / 2).Prime ∧ (707 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (708 + k₁ * (k₁ + 1) / 2).Prime ∧ (708 + k₂ * (k₂ + 1) / 2).Prime ∧ (708 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (709 + k₁ * (k₁ + 1) / 2).Prime ∧ (709 + k₂ * (k₂ + 1) / 2).Prime ∧ (709 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (710 + k₁ * (k₁ + 1) / 2).Prime ∧ (710 + k₂ * (k₂ + 1) / 2).Prime ∧ (710 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 18, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (711 + k₁ * (k₁ + 1) / 2).Prime ∧ (711 + k₂ * (k₂ + 1) / 2).Prime ∧ (711 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (712 + k₁ * (k₁ + 1) / 2).Prime ∧ (712 + k₂ * (k₂ + 1) / 2).Prime ∧ (712 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (713 + k₁ * (k₁ + 1) / 2).Prime ∧ (713 + k₂ * (k₂ + 1) / 2).Prime ∧ (713 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 24, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (714 + k₁ * (k₁ + 1) / 2).Prime ∧ (714 + k₂ * (k₂ + 1) / 2).Prime ∧ (714 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (715 + k₁ * (k₁ + 1) / 2).Prime ∧ (715 + k₂ * (k₂ + 1) / 2).Prime ∧ (715 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (716 + k₁ * (k₁ + 1) / 2).Prime ∧ (716 + k₂ * (k₂ + 1) / 2).Prime ∧ (716 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (717 + k₁ * (k₁ + 1) / 2).Prime ∧ (717 + k₂ * (k₂ + 1) / 2).Prime ∧ (717 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (718 + k₁ * (k₁ + 1) / 2).Prime ∧ (718 + k₂ * (k₂ + 1) / 2).Prime ∧ (718 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (719 + k₁ * (k₁ + 1) / 2).Prime ∧ (719 + k₂ * (k₂ + 1) / 2).Prime ∧ (719 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (720 + k₁ * (k₁ + 1) / 2).Prime ∧ (720 + k₂ * (k₂ + 1) / 2).Prime ∧ (720 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 37, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (721 + k₁ * (k₁ + 1) / 2).Prime ∧ (721 + k₂ * (k₂ + 1) / 2).Prime ∧ (721 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (722 + k₁ * (k₁ + 1) / 2).Prime ∧ (722 + k₂ * (k₂ + 1) / 2).Prime ∧ (722 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 14, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (723 + k₁ * (k₁ + 1) / 2).Prime ∧ (723 + k₂ * (k₂ + 1) / 2).Prime ∧ (723 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (724 + k₁ * (k₁ + 1) / 2).Prime ∧ (724 + k₂ * (k₂ + 1) / 2).Prime ∧ (724 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (725 + k₁ * (k₁ + 1) / 2).Prime ∧ (725 + k₂ * (k₂ + 1) / 2).Prime ∧ (725 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 27, 48, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (726 + k₁ * (k₁ + 1) / 2).Prime ∧ (726 + k₂ * (k₂ + 1) / 2).Prime ∧ (726 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (727 + k₁ * (k₁ + 1) / 2).Prime ∧ (727 + k₂ * (k₂ + 1) / 2).Prime ∧ (727 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 16, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (728 + k₁ * (k₁ + 1) / 2).Prime ∧ (728 + k₂ * (k₂ + 1) / 2).Prime ∧ (728 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (729 + k₁ * (k₁ + 1) / 2).Prime ∧ (729 + k₂ * (k₂ + 1) / 2).Prime ∧ (729 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (730 + k₁ * (k₁ + 1) / 2).Prime ∧ (730 + k₂ * (k₂ + 1) / 2).Prime ∧ (730 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (731 + k₁ * (k₁ + 1) / 2).Prime ∧ (731 + k₂ * (k₂ + 1) / 2).Prime ∧ (731 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (732 + k₁ * (k₁ + 1) / 2).Prime ∧ (732 + k₂ * (k₂ + 1) / 2).Prime ∧ (732 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (733 + k₁ * (k₁ + 1) / 2).Prime ∧ (733 + k₂ * (k₂ + 1) / 2).Prime ∧ (733 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (734 + k₁ * (k₁ + 1) / 2).Prime ∧ (734 + k₂ * (k₂ + 1) / 2).Prime ∧ (734 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨14, 17, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (735 + k₁ * (k₁ + 1) / 2).Prime ∧ (735 + k₂ * (k₂ + 1) / 2).Prime ∧ (735 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨31, 52, 88, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (736 + k₁ * (k₁ + 1) / 2).Prime ∧ (736 + k₂ * (k₂ + 1) / 2).Prime ∧ (736 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (737 + k₁ * (k₁ + 1) / 2).Prime ∧ (737 + k₂ * (k₂ + 1) / 2).Prime ∧ (737 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (738 + k₁ * (k₁ + 1) / 2).Prime ∧ (738 + k₂ * (k₂ + 1) / 2).Prime ∧ (738 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (739 + k₁ * (k₁ + 1) / 2).Prime ∧ (739 + k₂ * (k₂ + 1) / 2).Prime ∧ (739 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 19, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (740 + k₁ * (k₁ + 1) / 2).Prime ∧ (740 + k₂ * (k₂ + 1) / 2).Prime ∧ (740 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (741 + k₁ * (k₁ + 1) / 2).Prime ∧ (741 + k₂ * (k₂ + 1) / 2).Prime ∧ (741 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (742 + k₁ * (k₁ + 1) / 2).Prime ∧ (742 + k₂ * (k₂ + 1) / 2).Prime ∧ (742 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (743 + k₁ * (k₁ + 1) / 2).Prime ∧ (743 + k₂ * (k₂ + 1) / 2).Prime ∧ (743 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (744 + k₁ * (k₁ + 1) / 2).Prime ∧ (744 + k₂ * (k₂ + 1) / 2).Prime ∧ (744 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 25, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (745 + k₁ * (k₁ + 1) / 2).Prime ∧ (745 + k₂ * (k₂ + 1) / 2).Prime ∧ (745 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (746 + k₁ * (k₁ + 1) / 2).Prime ∧ (746 + k₂ * (k₂ + 1) / 2).Prime ∧ (746 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 21, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (747 + k₁ * (k₁ + 1) / 2).Prime ∧ (747 + k₂ * (k₂ + 1) / 2).Prime ∧ (747 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (748 + k₁ * (k₁ + 1) / 2).Prime ∧ (748 + k₂ * (k₂ + 1) / 2).Prime ∧ (748 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (749 + k₁ * (k₁ + 1) / 2).Prime ∧ (749 + k₂ * (k₂ + 1) / 2).Prime ∧ (749 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 24, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (750 + k₁ * (k₁ + 1) / 2).Prime ∧ (750 + k₂ * (k₂ + 1) / 2).Prime ∧ (750 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 37, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (751 + k₁ * (k₁ + 1) / 2).Prime ∧ (751 + k₂ * (k₂ + 1) / 2).Prime ∧ (751 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (752 + k₁ * (k₁ + 1) / 2).Prime ∧ (752 + k₂ * (k₂ + 1) / 2).Prime ∧ (752 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (753 + k₁ * (k₁ + 1) / 2).Prime ∧ (753 + k₂ * (k₂ + 1) / 2).Prime ∧ (753 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨31, 43, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (754 + k₁ * (k₁ + 1) / 2).Prime ∧ (754 + k₂ * (k₂ + 1) / 2).Prime ∧ (754 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (755 + k₁ * (k₁ + 1) / 2).Prime ∧ (755 + k₂ * (k₂ + 1) / 2).Prime ∧ (755 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (756 + k₁ * (k₁ + 1) / 2).Prime ∧ (756 + k₂ * (k₂ + 1) / 2).Prime ∧ (756 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (757 + k₁ * (k₁ + 1) / 2).Prime ∧ (757 + k₂ * (k₂ + 1) / 2).Prime ∧ (757 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 15, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (758 + k₁ * (k₁ + 1) / 2).Prime ∧ (758 + k₂ * (k₂ + 1) / 2).Prime ∧ (758 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (759 + k₁ * (k₁ + 1) / 2).Prime ∧ (759 + k₂ * (k₂ + 1) / 2).Prime ∧ (759 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (760 + k₁ * (k₁ + 1) / 2).Prime ∧ (760 + k₂ * (k₂ + 1) / 2).Prime ∧ (760 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 21, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (761 + k₁ * (k₁ + 1) / 2).Prime ∧ (761 + k₂ * (k₂ + 1) / 2).Prime ∧ (761 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (762 + k₁ * (k₁ + 1) / 2).Prime ∧ (762 + k₂ * (k₂ + 1) / 2).Prime ∧ (762 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 25, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (763 + k₁ * (k₁ + 1) / 2).Prime ∧ (763 + k₂ * (k₂ + 1) / 2).Prime ∧ (763 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (764 + k₁ * (k₁ + 1) / 2).Prime ∧ (764 + k₂ * (k₂ + 1) / 2).Prime ∧ (764 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 30, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (765 + k₁ * (k₁ + 1) / 2).Prime ∧ (765 + k₂ * (k₂ + 1) / 2).Prime ∧ (765 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨28, 52, 76, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (766 + k₁ * (k₁ + 1) / 2).Prime ∧ (766 + k₂ * (k₂ + 1) / 2).Prime ∧ (766 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (767 + k₁ * (k₁ + 1) / 2).Prime ∧ (767 + k₂ * (k₂ + 1) / 2).Prime ∧ (767 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (768 + k₁ * (k₁ + 1) / 2).Prime ∧ (768 + k₂ * (k₂ + 1) / 2).Prime ∧ (768 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (769 + k₁ * (k₁ + 1) / 2).Prime ∧ (769 + k₂ * (k₂ + 1) / 2).Prime ∧ (769 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 24, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (770 + k₁ * (k₁ + 1) / 2).Prime ∧ (770 + k₂ * (k₂ + 1) / 2).Prime ∧ (770 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 18, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_621_645 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 645) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
private theorem block_646_670 (n : ℕ) (hlo : 646 ≤ n) (hhi : n ≤ 670) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
private theorem block_671_695 (n : ℕ) (hlo : 671 ≤ n) (hhi : n ≤ 695) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
private theorem block_696_720 (n : ℕ) (hlo : 696 ≤ n) (hhi : n ≤ 720) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
private theorem block_721_745 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 745) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
private theorem block_746_770 (n : ℕ) (hlo : 746 ≤ n) (hhi : n ≤ 770) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770

private theorem of_range (n : ℕ) (hlo : 621 ≤ n) (hN : n ≤ 770) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  rcases Nat.lt_or_ge n 646 with h646 | h646
  · exact block_621_645 n hlo (Nat.lt_succ_iff.mp h646) h0
  rcases Nat.lt_or_ge n 671 with h671 | h671
  · exact block_646_670 n h646 (Nat.lt_succ_iff.mp h671) h0
  rcases Nat.lt_or_ge n 696 with h696 | h696
  · exact block_671_695 n h671 (Nat.lt_succ_iff.mp h696) h0
  rcases Nat.lt_or_ge n 721 with h721 | h721
  · exact block_696_720 n h696 (Nat.lt_succ_iff.mp h721) h0
  rcases Nat.lt_or_ge n 746 with h746 | h746
  · exact block_721_745 n h721 (Nat.lt_succ_iff.mp h746) h0
  exact block_746_770 n h746 hN h0

def H1 : Prop := ∀ n : ℕ, 620 < n → n ≤ 770 → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop := ∀ n : ℕ, 770 < n → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 621 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 770
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1
