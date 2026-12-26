import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA103151.conjecture.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1000750 (cases in [1000601, 1000750]). -/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1000601 : ∃ u v : ℕ, u + v + 1 = 1000601 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000600, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000602 : ∃ u v : ℕ, u + v + 1 = 1000602 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000600, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000603 : ∃ u v : ℕ, u + v + 1 = 1000603 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000600, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000604 : ∃ u v : ℕ, u + v + 1 = 1000604 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000600, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000605 : ∃ u v : ℕ, u + v + 1 = 1000605 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000600, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000606 : ∃ u v : ℕ, u + v + 1 = 1000606 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000596, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000607 : ∃ u v : ℕ, u + v + 1 = 1000607 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000600, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000608 : ∃ u v : ℕ, u + v + 1 = 1000608 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000609 : ∃ u v : ℕ, u + v + 1 = 1000609 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000610 : ∃ u v : ℕ, u + v + 1 = 1000610 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000611 : ∃ u v : ℕ, u + v + 1 = 1000611 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000610, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000612 : ∃ u v : ℕ, u + v + 1 = 1000612 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000610, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000613 : ∃ u v : ℕ, u + v + 1 = 1000613 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000610, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000614 : ∃ u v : ℕ, u + v + 1 = 1000614 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000610, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000615 : ∃ u v : ℕ, u + v + 1 = 1000615 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000610, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000616 : ∃ u v : ℕ, u + v + 1 = 1000616 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000617 : ∃ u v : ℕ, u + v + 1 = 1000617 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000610, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000618 : ∃ u v : ℕ, u + v + 1 = 1000618 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000610, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000619 : ∃ u v : ℕ, u + v + 1 = 1000619 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000610, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000620 : ∃ u v : ℕ, u + v + 1 = 1000620 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000610, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000621 : ∃ u v : ℕ, u + v + 1 = 1000621 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000622 : ∃ u v : ℕ, u + v + 1 = 1000622 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000623 : ∃ u v : ℕ, u + v + 1 = 1000623 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000624 : ∃ u v : ℕ, u + v + 1 = 1000624 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000625 : ∃ u v : ℕ, u + v + 1 = 1000625 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000626 : ∃ u v : ℕ, u + v + 1 = 1000626 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000627 : ∃ u v : ℕ, u + v + 1 = 1000627 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000626, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000628 : ∃ u v : ℕ, u + v + 1 = 1000628 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000626, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000629 : ∃ u v : ℕ, u + v + 1 = 1000629 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000628, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000630 : ∃ u v : ℕ, u + v + 1 = 1000630 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000628, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000631 : ∃ u v : ℕ, u + v + 1 = 1000631 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000628, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000632 : ∃ u v : ℕ, u + v + 1 = 1000632 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000633 : ∃ u v : ℕ, u + v + 1 = 1000633 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000634 : ∃ u v : ℕ, u + v + 1 = 1000634 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000635 : ∃ u v : ℕ, u + v + 1 = 1000635 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000636 : ∃ u v : ℕ, u + v + 1 = 1000636 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000637 : ∃ u v : ℕ, u + v + 1 = 1000637 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000638 : ∃ u v : ℕ, u + v + 1 = 1000638 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000639 : ∃ u v : ℕ, u + v + 1 = 1000639 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000638, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000640 : ∃ u v : ℕ, u + v + 1 = 1000640 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000638, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000641 : ∃ u v : ℕ, u + v + 1 = 1000641 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000638, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000642 : ∃ u v : ℕ, u + v + 1 = 1000642 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000638, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000643 : ∃ u v : ℕ, u + v + 1 = 1000643 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000638, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000644 : ∃ u v : ℕ, u + v + 1 = 1000644 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000645 : ∃ u v : ℕ, u + v + 1 = 1000645 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000638, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000646 : ∃ u v : ℕ, u + v + 1 = 1000646 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000645, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000647 : ∃ u v : ℕ, u + v + 1 = 1000647 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000646, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000648 : ∃ u v : ℕ, u + v + 1 = 1000648 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000646, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000649 : ∃ u v : ℕ, u + v + 1 = 1000649 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000648, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000650 : ∃ u v : ℕ, u + v + 1 = 1000650 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000648, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000651 : ∃ u v : ℕ, u + v + 1 = 1000651 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000648, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000652 : ∃ u v : ℕ, u + v + 1 = 1000652 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000648, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000653 : ∃ u v : ℕ, u + v + 1 = 1000653 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000648, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000654 : ∃ u v : ℕ, u + v + 1 = 1000654 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000646, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000655 : ∃ u v : ℕ, u + v + 1 = 1000655 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000648, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000656 : ∃ u v : ℕ, u + v + 1 = 1000656 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000648, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000657 : ∃ u v : ℕ, u + v + 1 = 1000657 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000648, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000658 : ∃ u v : ℕ, u + v + 1 = 1000658 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000648, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000659 : ∃ u v : ℕ, u + v + 1 = 1000659 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000645, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000660 : ∃ u v : ℕ, u + v + 1 = 1000660 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000648, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000661 : ∃ u v : ℕ, u + v + 1 = 1000661 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000660, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000662 : ∃ u v : ℕ, u + v + 1 = 1000662 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000663 : ∃ u v : ℕ, u + v + 1 = 1000663 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000664 : ∃ u v : ℕ, u + v + 1 = 1000664 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000665 : ∃ u v : ℕ, u + v + 1 = 1000665 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000666 : ∃ u v : ℕ, u + v + 1 = 1000666 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000667 : ∃ u v : ℕ, u + v + 1 = 1000667 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000666, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000668 : ∃ u v : ℕ, u + v + 1 = 1000668 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000666, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000669 : ∃ u v : ℕ, u + v + 1 = 1000669 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000666, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000670 : ∃ u v : ℕ, u + v + 1 = 1000670 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000666, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000671 : ∃ u v : ℕ, u + v + 1 = 1000671 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000666, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000672 : ∃ u v : ℕ, u + v + 1 = 1000672 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000660, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000673 : ∃ u v : ℕ, u + v + 1 = 1000673 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000666, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000674 : ∃ u v : ℕ, u + v + 1 = 1000674 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000666, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000675 : ∃ u v : ℕ, u + v + 1 = 1000675 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000666, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000676 : ∃ u v : ℕ, u + v + 1 = 1000676 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000675, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000677 : ∃ u v : ℕ, u + v + 1 = 1000677 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000675, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000678 : ∃ u v : ℕ, u + v + 1 = 1000678 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000679 : ∃ u v : ℕ, u + v + 1 = 1000679 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000680 : ∃ u v : ℕ, u + v + 1 = 1000680 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000681 : ∃ u v : ℕ, u + v + 1 = 1000681 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000680, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000682 : ∃ u v : ℕ, u + v + 1 = 1000682 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000680, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000683 : ∃ u v : ℕ, u + v + 1 = 1000683 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000680, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000684 : ∃ u v : ℕ, u + v + 1 = 1000684 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000680, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000685 : ∃ u v : ℕ, u + v + 1 = 1000685 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000680, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000686 : ∃ u v : ℕ, u + v + 1 = 1000686 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000687 : ∃ u v : ℕ, u + v + 1 = 1000687 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000680, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000688 : ∃ u v : ℕ, u + v + 1 = 1000688 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000689 : ∃ u v : ℕ, u + v + 1 = 1000689 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000690 : ∃ u v : ℕ, u + v + 1 = 1000690 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000691 : ∃ u v : ℕ, u + v + 1 = 1000691 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000692 : ∃ u v : ℕ, u + v + 1 = 1000692 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000693 : ∃ u v : ℕ, u + v + 1 = 1000693 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000675, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000694 : ∃ u v : ℕ, u + v + 1 = 1000694 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000695 : ∃ u v : ℕ, u + v + 1 = 1000695 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000696 : ∃ u v : ℕ, u + v + 1 = 1000696 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000697 : ∃ u v : ℕ, u + v + 1 = 1000697 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000698 : ∃ u v : ℕ, u + v + 1 = 1000698 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000699 : ∃ u v : ℕ, u + v + 1 = 1000699 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000700 : ∃ u v : ℕ, u + v + 1 = 1000700 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000701 : ∃ u v : ℕ, u + v + 1 = 1000701 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000702 : ∃ u v : ℕ, u + v + 1 = 1000702 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000703 : ∃ u v : ℕ, u + v + 1 = 1000703 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000704 : ∃ u v : ℕ, u + v + 1 = 1000704 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000705 : ∃ u v : ℕ, u + v + 1 = 1000705 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000706 : ∃ u v : ℕ, u + v + 1 = 1000706 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000707 : ∃ u v : ℕ, u + v + 1 = 1000707 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000708 : ∃ u v : ℕ, u + v + 1 = 1000708 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000709 : ∃ u v : ℕ, u + v + 1 = 1000709 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000710 : ∃ u v : ℕ, u + v + 1 = 1000710 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000711 : ∃ u v : ℕ, u + v + 1 = 1000711 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000712 : ∃ u v : ℕ, u + v + 1 = 1000712 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000713 : ∃ u v : ℕ, u + v + 1 = 1000713 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000714 : ∃ u v : ℕ, u + v + 1 = 1000714 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000715 : ∃ u v : ℕ, u + v + 1 = 1000715 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000716 : ∃ u v : ℕ, u + v + 1 = 1000716 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000717 : ∃ u v : ℕ, u + v + 1 = 1000717 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000718 : ∃ u v : ℕ, u + v + 1 = 1000718 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000719 : ∃ u v : ℕ, u + v + 1 = 1000719 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000720 : ∃ u v : ℕ, u + v + 1 = 1000720 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000721 : ∃ u v : ℕ, u + v + 1 = 1000721 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000722 : ∃ u v : ℕ, u + v + 1 = 1000722 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000723 : ∃ u v : ℕ, u + v + 1 = 1000723 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000724 : ∃ u v : ℕ, u + v + 1 = 1000724 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000725 : ∃ u v : ℕ, u + v + 1 = 1000725 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1000702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000726 : ∃ u v : ℕ, u + v + 1 = 1000726 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨24, 1000701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000727 : ∃ u v : ℕ, u + v + 1 = 1000727 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000728 : ∃ u v : ℕ, u + v + 1 = 1000728 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000729 : ∃ u v : ℕ, u + v + 1 = 1000729 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨27, 1000701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000730 : ∃ u v : ℕ, u + v + 1 = 1000730 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨24, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000731 : ∃ u v : ℕ, u + v + 1 = 1000731 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨28, 1000702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000732 : ∃ u v : ℕ, u + v + 1 = 1000732 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨29, 1000702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000733 : ∃ u v : ℕ, u + v + 1 = 1000733 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨27, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000734 : ∃ u v : ℕ, u + v + 1 = 1000734 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨28, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000735 : ∃ u v : ℕ, u + v + 1 = 1000735 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨29, 1000705, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000736 : ∃ u v : ℕ, u + v + 1 = 1000736 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000735, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000737 : ∃ u v : ℕ, u + v + 1 = 1000737 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000735, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000738 : ∃ u v : ℕ, u + v + 1 = 1000738 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000735, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000739 : ∃ u v : ℕ, u + v + 1 = 1000739 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000740 : ∃ u v : ℕ, u + v + 1 = 1000740 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000741 : ∃ u v : ℕ, u + v + 1 = 1000741 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000742 : ∃ u v : ℕ, u + v + 1 = 1000742 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000743 : ∃ u v : ℕ, u + v + 1 = 1000743 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000744 : ∃ u v : ℕ, u + v + 1 = 1000744 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000735, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000745 : ∃ u v : ℕ, u + v + 1 = 1000745 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000746 : ∃ u v : ℕ, u + v + 1 = 1000746 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000747 : ∃ u v : ℕ, u + v + 1 = 1000747 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000748 : ∃ u v : ℕ, u + v + 1 = 1000748 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000749 : ∃ u v : ℕ, u + v + 1 = 1000749 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000735, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000750 : ∃ u v : ℕ, u + v + 1 = 1000750 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000738, by norm_num, by norm_num, by norm_num⟩

private theorem block_1000601_1000625 (k : ℕ) (hlo : 1000601 ≤ k) (hhi : k ≤ 1000625) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000601
  · exact exists_1000602
  · exact exists_1000603
  · exact exists_1000604
  · exact exists_1000605
  · exact exists_1000606
  · exact exists_1000607
  · exact exists_1000608
  · exact exists_1000609
  · exact exists_1000610
  · exact exists_1000611
  · exact exists_1000612
  · exact exists_1000613
  · exact exists_1000614
  · exact exists_1000615
  · exact exists_1000616
  · exact exists_1000617
  · exact exists_1000618
  · exact exists_1000619
  · exact exists_1000620
  · exact exists_1000621
  · exact exists_1000622
  · exact exists_1000623
  · exact exists_1000624
  · exact exists_1000625
private theorem block_1000626_1000650 (k : ℕ) (hlo : 1000626 ≤ k) (hhi : k ≤ 1000650) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000626
  · exact exists_1000627
  · exact exists_1000628
  · exact exists_1000629
  · exact exists_1000630
  · exact exists_1000631
  · exact exists_1000632
  · exact exists_1000633
  · exact exists_1000634
  · exact exists_1000635
  · exact exists_1000636
  · exact exists_1000637
  · exact exists_1000638
  · exact exists_1000639
  · exact exists_1000640
  · exact exists_1000641
  · exact exists_1000642
  · exact exists_1000643
  · exact exists_1000644
  · exact exists_1000645
  · exact exists_1000646
  · exact exists_1000647
  · exact exists_1000648
  · exact exists_1000649
  · exact exists_1000650
private theorem block_1000651_1000675 (k : ℕ) (hlo : 1000651 ≤ k) (hhi : k ≤ 1000675) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000651
  · exact exists_1000652
  · exact exists_1000653
  · exact exists_1000654
  · exact exists_1000655
  · exact exists_1000656
  · exact exists_1000657
  · exact exists_1000658
  · exact exists_1000659
  · exact exists_1000660
  · exact exists_1000661
  · exact exists_1000662
  · exact exists_1000663
  · exact exists_1000664
  · exact exists_1000665
  · exact exists_1000666
  · exact exists_1000667
  · exact exists_1000668
  · exact exists_1000669
  · exact exists_1000670
  · exact exists_1000671
  · exact exists_1000672
  · exact exists_1000673
  · exact exists_1000674
  · exact exists_1000675
private theorem block_1000676_1000700 (k : ℕ) (hlo : 1000676 ≤ k) (hhi : k ≤ 1000700) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000676
  · exact exists_1000677
  · exact exists_1000678
  · exact exists_1000679
  · exact exists_1000680
  · exact exists_1000681
  · exact exists_1000682
  · exact exists_1000683
  · exact exists_1000684
  · exact exists_1000685
  · exact exists_1000686
  · exact exists_1000687
  · exact exists_1000688
  · exact exists_1000689
  · exact exists_1000690
  · exact exists_1000691
  · exact exists_1000692
  · exact exists_1000693
  · exact exists_1000694
  · exact exists_1000695
  · exact exists_1000696
  · exact exists_1000697
  · exact exists_1000698
  · exact exists_1000699
  · exact exists_1000700
private theorem block_1000701_1000725 (k : ℕ) (hlo : 1000701 ≤ k) (hhi : k ≤ 1000725) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000701
  · exact exists_1000702
  · exact exists_1000703
  · exact exists_1000704
  · exact exists_1000705
  · exact exists_1000706
  · exact exists_1000707
  · exact exists_1000708
  · exact exists_1000709
  · exact exists_1000710
  · exact exists_1000711
  · exact exists_1000712
  · exact exists_1000713
  · exact exists_1000714
  · exact exists_1000715
  · exact exists_1000716
  · exact exists_1000717
  · exact exists_1000718
  · exact exists_1000719
  · exact exists_1000720
  · exact exists_1000721
  · exact exists_1000722
  · exact exists_1000723
  · exact exists_1000724
  · exact exists_1000725
private theorem block_1000726_1000750 (k : ℕ) (hlo : 1000726 ≤ k) (hhi : k ≤ 1000750) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000726
  · exact exists_1000727
  · exact exists_1000728
  · exact exists_1000729
  · exact exists_1000730
  · exact exists_1000731
  · exact exists_1000732
  · exact exists_1000733
  · exact exists_1000734
  · exact exists_1000735
  · exact exists_1000736
  · exact exists_1000737
  · exact exists_1000738
  · exact exists_1000739
  · exact exists_1000740
  · exact exists_1000741
  · exact exists_1000742
  · exact exists_1000743
  · exact exists_1000744
  · exact exists_1000745
  · exact exists_1000746
  · exact exists_1000747
  · exact exists_1000748
  · exact exists_1000749
  · exact exists_1000750

private theorem of_range (k : ℕ) (hlo : 1000601 ≤ k) (hN : k ≤ 1000750) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  rcases Nat.lt_or_ge k 1000626 with h1000626 | h1000626
  · exact block_1000601_1000625 k hlo (Nat.lt_succ_iff.mp h1000626)
  rcases Nat.lt_or_ge k 1000651 with h1000651 | h1000651
  · exact block_1000626_1000650 k h1000626 (Nat.lt_succ_iff.mp h1000651)
  rcases Nat.lt_or_ge k 1000676 with h1000676 | h1000676
  · exact block_1000651_1000675 k h1000651 (Nat.lt_succ_iff.mp h1000676)
  rcases Nat.lt_or_ge k 1000701 with h1000701 | h1000701
  · exact block_1000676_1000700 k h1000676 (Nat.lt_succ_iff.mp h1000701)
  rcases Nat.lt_or_ge k 1000726 with h1000726 | h1000726
  · exact block_1000701_1000725 k h1000701 (Nat.lt_succ_iff.mp h1000726)
  exact block_1000726_1000750 k h1000726 hN

def H1 : Prop := ∀ k : ℕ, 1000600 < k → k ≤ 1000750 → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

def H2 : Prop := ∀ k : ℕ, 1000750 < k → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1000601 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1000750
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
