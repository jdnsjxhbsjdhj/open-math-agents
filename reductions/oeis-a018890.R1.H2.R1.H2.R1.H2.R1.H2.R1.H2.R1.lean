import OMAReductions.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a018890.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 20750 (cases in [20601, 20750]). -/

namespace OMA.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_20601 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20601 :=
  ⟨[3, 15, 15, 24], by decide, by decide, by decide⟩
private theorem exists_20602 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20602 :=
  ⟨[4, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20603 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20603 :=
  ⟨[1, 4, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20604 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20604 :=
  ⟨[3, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20605 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20605 :=
  ⟨[1, 3, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20606 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20606 :=
  ⟨[1, 1, 3, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20607 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20607 :=
  ⟨[2, 5, 17, 17, 22], by decide, by decide, by decide⟩
private theorem exists_20608 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20608 :=
  ⟨[8, 16, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20609 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20609 :=
  ⟨[8, 12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20610 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20610 :=
  ⟨[2, 4, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20611 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20611 :=
  ⟨[1, 2, 4, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20612 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20612 :=
  ⟨[2, 3, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20613 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20613 :=
  ⟨[1, 2, 3, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20614 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20614 :=
  ⟨[4, 10, 12, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20615 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20615 :=
  ⟨[6, 14, 14, 14, 23], by decide, by decide, by decide⟩
private theorem exists_20616 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20616 :=
  ⟨[2, 8, 16, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20617 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20617 :=
  ⟨[2, 8, 12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20618 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20618 :=
  ⟨[2, 2, 4, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20619 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20619 :=
  ⟨[3, 3, 3, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20620 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20620 :=
  ⟨[3, 3, 13, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20621 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20621 :=
  ⟨[3, 7, 14, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20622 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20622 :=
  ⟨[3, 7, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20623 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20623 :=
  ⟨[4, 7, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20624 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20624 :=
  ⟨[1, 4, 7, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20625 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20625 :=
  ⟨[2, 2, 8, 12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20626 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20626 :=
  ⟨[3, 5, 17, 17, 22], by decide, by decide, by decide⟩
private theorem exists_20627 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20627 :=
  ⟨[5, 9, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20628 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20628 :=
  ⟨[6, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20629 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20629 :=
  ⟨[1, 6, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20630 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20630 :=
  ⟨[4, 13, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20631 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20631 :=
  ⟨[1, 4, 13, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20632 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20632 :=
  ⟨[4, 12, 16, 16, 22], by decide, by decide, by decide⟩
private theorem exists_20633 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20633 :=
  ⟨[5, 5, 6, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20634 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20634 :=
  ⟨[4, 5, 5, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20635 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20635 :=
  ⟨[11, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20636 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20636 :=
  ⟨[15, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20637 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20637 :=
  ⟨[1, 15, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20638 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20638 :=
  ⟨[9, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20639 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20639 :=
  ⟨[1, 9, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20640 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20640 :=
  ⟨[4, 16, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20641 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20641 :=
  ⟨[4, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20642 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20642 :=
  ⟨[1, 4, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20643 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20643 :=
  ⟨[2, 11, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20644 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20644 :=
  ⟨[2, 15, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20645 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20645 :=
  ⟨[12, 15, 15, 23], by decide, by decide, by decide⟩
private theorem exists_20646 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20646 :=
  ⟨[2, 9, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20647 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20647 :=
  ⟨[7, 10, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20648 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20648 :=
  ⟨[10, 10, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20649 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20649 :=
  ⟨[1, 10, 10, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20650 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20650 :=
  ⟨[10, 13, 16, 16, 21], by decide, by decide, by decide⟩
private theorem exists_20651 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20651 :=
  ⟨[2, 2, 11, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20652 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20652 :=
  ⟨[2, 2, 15, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20653 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20653 :=
  ⟨[2, 12, 15, 15, 23], by decide, by decide, by decide⟩
private theorem exists_20654 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20654 :=
  ⟨[2, 2, 9, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20655 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20655 :=
  ⟨[3, 6, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20656 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20656 :=
  ⟨[10, 18, 24], by decide, by decide, by decide⟩
private theorem exists_20657 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20657 :=
  ⟨[1, 10, 18, 24], by decide, by decide, by decide⟩
private theorem exists_20658 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20658 :=
  ⟨[1, 1, 10, 18, 24], by decide, by decide, by decide⟩
private theorem exists_20659 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20659 :=
  ⟨[4, 7, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20660 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20660 :=
  ⟨[8, 8, 9, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20661 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20661 :=
  ⟨[5, 6, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20662 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20662 :=
  ⟨[3, 11, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20663 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20663 :=
  ⟨[5, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20664 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20664 :=
  ⟨[14, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20665 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20665 :=
  ⟨[1, 14, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20666 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20666 :=
  ⟨[4, 4, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20667 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20667 :=
  ⟨[1, 4, 4, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20668 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20668 :=
  ⟨[3, 4, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20669 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20669 :=
  ⟨[2, 5, 6, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20670 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20670 :=
  ⟨[2, 3, 11, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20671 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20671 :=
  ⟨[2, 5, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20672 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20672 :=
  ⟨[2, 14, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20673 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20673 :=
  ⟨[16, 17, 18, 18], by decide, by decide, by decide⟩
private theorem exists_20674 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20674 :=
  ⟨[7, 11, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20675 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20675 :=
  ⟨[1, 7, 11, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20676 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20676 :=
  ⟨[6, 7, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20677 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20677 :=
  ⟨[10, 10, 13, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20678 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20678 :=
  ⟨[5, 9, 14, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20679 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20679 :=
  ⟨[8, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20680 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20680 :=
  ⟨[1, 8, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20681 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20681 :=
  ⟨[6, 12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20682 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20682 :=
  ⟨[1, 6, 12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20683 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20683 :=
  ⟨[10, 27], by decide, by decide, by decide⟩
private theorem exists_20684 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20684 :=
  ⟨[1, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20685 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20685 :=
  ⟨[1, 1, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20686 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20686 :=
  ⟨[1, 1, 1, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20687 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20687 :=
  ⟨[2, 8, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20688 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20688 :=
  ⟨[1, 2, 8, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20689 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20689 :=
  ⟨[2, 6, 12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20690 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20690 :=
  ⟨[3, 5, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20691 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20691 :=
  ⟨[2, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20692 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20692 :=
  ⟨[1, 2, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20693 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20693 :=
  ⟨[1, 1, 2, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20694 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20694 :=
  ⟨[4, 4, 13, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20695 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20695 :=
  ⟨[2, 2, 8, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20696 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20696 :=
  ⟨[5, 17, 17, 17, 18], by decide, by decide, by decide⟩
private theorem exists_20697 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20697 :=
  ⟨[1, 5, 17, 17, 17, 18], by decide, by decide, by decide⟩
private theorem exists_20698 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20698 :=
  ⟨[2, 3, 5, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20699 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20699 :=
  ⟨[2, 2, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20700 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20700 :=
  ⟨[4, 15, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20701 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20701 :=
  ⟨[5, 16, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20702 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20702 :=
  ⟨[4, 9, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20703 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20703 :=
  ⟨[1, 4, 9, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20704 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20704 :=
  ⟨[10, 13, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20705 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20705 :=
  ⟨[1, 10, 13, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20706 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20706 :=
  ⟨[3, 8, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20707 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20707 :=
  ⟨[8, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20708 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20708 :=
  ⟨[1, 8, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20709 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20709 :=
  ⟨[1, 1, 8, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20710 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20710 :=
  ⟨[3, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20711 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20711 :=
  ⟨[1, 3, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20712 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20712 :=
  ⟨[7, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20713 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20713 :=
  ⟨[1, 7, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20714 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20714 :=
  ⟨[2, 3, 8, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20715 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20715 :=
  ⟨[2, 8, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20716 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20716 :=
  ⟨[1, 2, 8, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20717 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20717 :=
  ⟨[12, 12, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20718 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20718 :=
  ⟨[2, 3, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20719 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20719 :=
  ⟨[13, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20720 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20720 :=
  ⟨[1, 13, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20721 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20721 :=
  ⟨[10, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20722 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20722 :=
  ⟨[1, 10, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20723 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20723 :=
  ⟨[1, 1, 10, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20724 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20724 :=
  ⟨[5, 5, 17, 17, 22], by decide, by decide, by decide⟩
private theorem exists_20725 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20725 :=
  ⟨[2, 12, 12, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20726 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20726 :=
  ⟨[6, 7, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20727 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20727 :=
  ⟨[2, 13, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20728 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20728 :=
  ⟨[12, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20729 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20729 :=
  ⟨[1, 12, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20730 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20730 :=
  ⟨[1, 1, 12, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20731 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20731 :=
  ⟨[3, 10, 13, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20732 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20732 :=
  ⟨[1, 3, 10, 13, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20733 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20733 :=
  ⟨[3, 3, 8, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20734 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20734 :=
  ⟨[3, 8, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20735 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20735 :=
  ⟨[9, 17, 18, 21], by decide, by decide, by decide⟩
private theorem exists_20736 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20736 :=
  ⟨[2, 12, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20737 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20737 :=
  ⟨[3, 3, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20738 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20738 :=
  ⟨[1, 3, 3, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20739 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20739 :=
  ⟨[3, 7, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20740 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20740 :=
  ⟨[9, 13, 16, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20741 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20741 :=
  ⟨[1, 9, 13, 16, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20742 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20742 :=
  ⟨[2, 3, 8, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20743 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20743 :=
  ⟨[14, 18, 23], by decide, by decide, by decide⟩
private theorem exists_20744 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20744 :=
  ⟨[1, 14, 18, 23], by decide, by decide, by decide⟩
private theorem exists_20745 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20745 :=
  ⟨[8, 8, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20746 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20746 :=
  ⟨[3, 13, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20747 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20747 :=
  ⟨[4, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20748 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20748 :=
  ⟨[1, 4, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20749 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20749 :=
  ⟨[1, 1, 4, 10, 27], by decide, by decide, by decide⟩
private theorem exists_20750 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20750 :=
  ⟨[8, 11, 11, 26], by decide, by decide, by decide⟩

private theorem block_20601_20625 (n : ℕ) (hlo : 20601 ≤ n) (hhi : n ≤ 20625) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20601
  · exact exists_20602
  · exact exists_20603
  · exact exists_20604
  · exact exists_20605
  · exact exists_20606
  · exact exists_20607
  · exact exists_20608
  · exact exists_20609
  · exact exists_20610
  · exact exists_20611
  · exact exists_20612
  · exact exists_20613
  · exact exists_20614
  · exact exists_20615
  · exact exists_20616
  · exact exists_20617
  · exact exists_20618
  · exact exists_20619
  · exact exists_20620
  · exact exists_20621
  · exact exists_20622
  · exact exists_20623
  · exact exists_20624
  · exact exists_20625
private theorem block_20626_20650 (n : ℕ) (hlo : 20626 ≤ n) (hhi : n ≤ 20650) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20626
  · exact exists_20627
  · exact exists_20628
  · exact exists_20629
  · exact exists_20630
  · exact exists_20631
  · exact exists_20632
  · exact exists_20633
  · exact exists_20634
  · exact exists_20635
  · exact exists_20636
  · exact exists_20637
  · exact exists_20638
  · exact exists_20639
  · exact exists_20640
  · exact exists_20641
  · exact exists_20642
  · exact exists_20643
  · exact exists_20644
  · exact exists_20645
  · exact exists_20646
  · exact exists_20647
  · exact exists_20648
  · exact exists_20649
  · exact exists_20650
private theorem block_20651_20675 (n : ℕ) (hlo : 20651 ≤ n) (hhi : n ≤ 20675) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20651
  · exact exists_20652
  · exact exists_20653
  · exact exists_20654
  · exact exists_20655
  · exact exists_20656
  · exact exists_20657
  · exact exists_20658
  · exact exists_20659
  · exact exists_20660
  · exact exists_20661
  · exact exists_20662
  · exact exists_20663
  · exact exists_20664
  · exact exists_20665
  · exact exists_20666
  · exact exists_20667
  · exact exists_20668
  · exact exists_20669
  · exact exists_20670
  · exact exists_20671
  · exact exists_20672
  · exact exists_20673
  · exact exists_20674
  · exact exists_20675
private theorem block_20676_20700 (n : ℕ) (hlo : 20676 ≤ n) (hhi : n ≤ 20700) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20676
  · exact exists_20677
  · exact exists_20678
  · exact exists_20679
  · exact exists_20680
  · exact exists_20681
  · exact exists_20682
  · exact exists_20683
  · exact exists_20684
  · exact exists_20685
  · exact exists_20686
  · exact exists_20687
  · exact exists_20688
  · exact exists_20689
  · exact exists_20690
  · exact exists_20691
  · exact exists_20692
  · exact exists_20693
  · exact exists_20694
  · exact exists_20695
  · exact exists_20696
  · exact exists_20697
  · exact exists_20698
  · exact exists_20699
  · exact exists_20700
private theorem block_20701_20725 (n : ℕ) (hlo : 20701 ≤ n) (hhi : n ≤ 20725) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20701
  · exact exists_20702
  · exact exists_20703
  · exact exists_20704
  · exact exists_20705
  · exact exists_20706
  · exact exists_20707
  · exact exists_20708
  · exact exists_20709
  · exact exists_20710
  · exact exists_20711
  · exact exists_20712
  · exact exists_20713
  · exact exists_20714
  · exact exists_20715
  · exact exists_20716
  · exact exists_20717
  · exact exists_20718
  · exact exists_20719
  · exact exists_20720
  · exact exists_20721
  · exact exists_20722
  · exact exists_20723
  · exact exists_20724
  · exact exists_20725
private theorem block_20726_20750 (n : ℕ) (hlo : 20726 ≤ n) (hhi : n ≤ 20750) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20726
  · exact exists_20727
  · exact exists_20728
  · exact exists_20729
  · exact exists_20730
  · exact exists_20731
  · exact exists_20732
  · exact exists_20733
  · exact exists_20734
  · exact exists_20735
  · exact exists_20736
  · exact exists_20737
  · exact exists_20738
  · exact exists_20739
  · exact exists_20740
  · exact exists_20741
  · exact exists_20742
  · exact exists_20743
  · exact exists_20744
  · exact exists_20745
  · exact exists_20746
  · exact exists_20747
  · exact exists_20748
  · exact exists_20749
  · exact exists_20750

private theorem of_range (n : ℕ) (hlo : 20601 ≤ n) (hN : n ≤ 20750) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  rcases Nat.lt_or_ge n 20626 with h20626 | h20626
  · exact block_20601_20625 n hlo (Nat.lt_succ_iff.mp h20626)
  rcases Nat.lt_or_ge n 20651 with h20651 | h20651
  · exact block_20626_20650 n h20626 (Nat.lt_succ_iff.mp h20651)
  rcases Nat.lt_or_ge n 20676 with h20676 | h20676
  · exact block_20651_20675 n h20651 (Nat.lt_succ_iff.mp h20676)
  rcases Nat.lt_or_ge n 20701 with h20701 | h20701
  · exact block_20676_20700 n h20676 (Nat.lt_succ_iff.mp h20701)
  rcases Nat.lt_or_ge n 20726 with h20726 | h20726
  · exact block_20701_20725 n h20701 (Nat.lt_succ_iff.mp h20726)
  exact block_20726_20750 n h20726 hN

def H1 : Prop := ∀ n : ℕ, 20600 < n → n ≤ 20750 → ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

def H2 : Prop := ∀ n : ℕ, 20750 < n → ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 20601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 20750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
