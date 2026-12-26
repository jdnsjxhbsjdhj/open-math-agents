import OMAReductions.R_oeis_a350088_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a350088.R1.H3.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a350088_R1_H3_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 (hc : 601 % 16 ≠ 0) (hs : ¬ IsSquare 601) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 601 % 2 ∧
      601 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hc : 602 % 16 ≠ 0) (hs : ¬ IsSquare 602) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 602 % 2 ∧
      602 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (hc : 603 % 16 ≠ 0) (hs : ¬ IsSquare 603) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 603 % 2 ∧
      603 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hc : 604 % 16 ≠ 0) (hs : ¬ IsSquare 604) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 604 % 2 ∧
      604 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (hc : 605 % 16 ≠ 0) (hs : ¬ IsSquare 605) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 605 % 2 ∧
      605 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (hc : 606 % 16 ≠ 0) (hs : ¬ IsSquare 606) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 606 % 2 ∧
      606 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (hc : 607 % 16 ≠ 0) (hs : ¬ IsSquare 607) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 607 % 2 ∧
      607 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hc : 608 % 16 ≠ 0) (hs : ¬ IsSquare 608) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 608 % 2 ∧
      608 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_609 (hc : 609 % 16 ≠ 0) (hs : ¬ IsSquare 609) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 609 % 2 ∧
      609 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hc : 610 % 16 ≠ 0) (hs : ¬ IsSquare 610) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 610 % 2 ∧
      610 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (hc : 611 % 16 ≠ 0) (hs : ¬ IsSquare 611) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 611 % 2 ∧
      611 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 4, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (hc : 612 % 16 ≠ 0) (hs : ¬ IsSquare 612) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 612 % 2 ∧
      612 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (hc : 613 % 16 ≠ 0) (hs : ¬ IsSquare 613) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 613 % 2 ∧
      613 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hc : 614 % 16 ≠ 0) (hs : ¬ IsSquare 614) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 614 % 2 ∧
      614 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 0, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (hc : 615 % 16 ≠ 0) (hs : ¬ IsSquare 615) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 615 % 2 ∧
      615 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (hc : 616 % 16 ≠ 0) (hs : ¬ IsSquare 616) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 616 % 2 ∧
      616 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (hc : 617 % 16 ≠ 0) (hs : ¬ IsSquare 617) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 617 % 2 ∧
      617 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 2, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hc : 618 % 16 ≠ 0) (hs : ¬ IsSquare 618) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 618 % 2 ∧
      618 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (hc : 619 % 16 ≠ 0) (hs : ¬ IsSquare 619) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 619 % 2 ∧
      619 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hc : 620 % 16 ≠ 0) (hs : ¬ IsSquare 620) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 620 % 2 ∧
      620 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (hc : 621 % 16 ≠ 0) (hs : ¬ IsSquare 621) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 621 % 2 ∧
      621 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (hc : 622 % 16 ≠ 0) (hs : ¬ IsSquare 622) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 622 % 2 ∧
      622 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 3, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (hc : 623 % 16 ≠ 0) (hs : ¬ IsSquare 623) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 623 % 2 ∧
      623 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (hc : 624 % 16 ≠ 0) (hs : ¬ IsSquare 624) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 624 % 2 ∧
      624 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_625 (hc : 625 % 16 ≠ 0) (hs : ¬ IsSquare 625) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 625 % 2 ∧
      625 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨25, by norm_num⟩ hs
private theorem exists_626 (hc : 626 % 16 ≠ 0) (hs : ¬ IsSquare 626) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 626 % 2 ∧
      626 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (hc : 627 % 16 ≠ 0) (hs : ¬ IsSquare 627) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 627 % 2 ∧
      627 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨17, 0, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (hc : 628 % 16 ≠ 0) (hs : ¬ IsSquare 628) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 628 % 2 ∧
      628 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (hc : 629 % 16 ≠ 0) (hs : ¬ IsSquare 629) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 629 % 2 ∧
      629 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hc : 630 % 16 ≠ 0) (hs : ¬ IsSquare 630) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 630 % 2 ∧
      630 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (hc : 631 % 16 ≠ 0) (hs : ¬ IsSquare 631) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 631 % 2 ∧
      631 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hc : 632 % 16 ≠ 0) (hs : ¬ IsSquare 632) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 632 % 2 ∧
      632 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (hc : 633 % 16 ≠ 0) (hs : ¬ IsSquare 633) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 633 % 2 ∧
      633 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (hc : 634 % 16 ≠ 0) (hs : ¬ IsSquare 634) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 634 % 2 ∧
      634 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (hc : 635 % 16 ≠ 0) (hs : ¬ IsSquare 635) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 635 % 2 ∧
      635 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (hc : 636 % 16 ≠ 0) (hs : ¬ IsSquare 636) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 636 % 2 ∧
      636 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (hc : 637 % 16 ≠ 0) (hs : ¬ IsSquare 637) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 637 % 2 ∧
      637 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (hc : 638 % 16 ≠ 0) (hs : ¬ IsSquare 638) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 638 % 2 ∧
      638 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hc : 639 % 16 ≠ 0) (hs : ¬ IsSquare 639) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 639 % 2 ∧
      639 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 1, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (hc : 640 % 16 ≠ 0) (hs : ¬ IsSquare 640) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 640 % 2 ∧
      640 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_641 (hc : 641 % 16 ≠ 0) (hs : ¬ IsSquare 641) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 641 % 2 ∧
      641 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hc : 642 % 16 ≠ 0) (hs : ¬ IsSquare 642) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 642 % 2 ∧
      642 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 1, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (hc : 643 % 16 ≠ 0) (hs : ¬ IsSquare 643) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 643 % 2 ∧
      643 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hc : 644 % 16 ≠ 0) (hs : ¬ IsSquare 644) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 644 % 2 ∧
      644 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (hc : 645 % 16 ≠ 0) (hs : ¬ IsSquare 645) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 645 % 2 ∧
      645 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (hc : 646 % 16 ≠ 0) (hs : ¬ IsSquare 646) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 646 % 2 ∧
      646 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 3, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (hc : 647 % 16 ≠ 0) (hs : ¬ IsSquare 647) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 647 % 2 ∧
      647 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 1, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hc : 648 % 16 ≠ 0) (hs : ¬ IsSquare 648) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 648 % 2 ∧
      648 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (hc : 649 % 16 ≠ 0) (hs : ¬ IsSquare 649) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 649 % 2 ∧
      649 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 0, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (hc : 650 % 16 ≠ 0) (hs : ¬ IsSquare 650) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 650 % 2 ∧
      650 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (hc : 651 % 16 ≠ 0) (hs : ¬ IsSquare 651) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 651 % 2 ∧
      651 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (hc : 652 % 16 ≠ 0) (hs : ¬ IsSquare 652) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 652 % 2 ∧
      652 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 0, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (hc : 653 % 16 ≠ 0) (hs : ¬ IsSquare 653) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 653 % 2 ∧
      653 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hc : 654 % 16 ≠ 0) (hs : ¬ IsSquare 654) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 654 % 2 ∧
      654 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 1, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (hc : 655 % 16 ≠ 0) (hs : ¬ IsSquare 655) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 655 % 2 ∧
      655 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (hc : 656 % 16 ≠ 0) (hs : ¬ IsSquare 656) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 656 % 2 ∧
      656 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_657 (hc : 657 % 16 ≠ 0) (hs : ¬ IsSquare 657) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 657 % 2 ∧
      657 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 0, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (hc : 658 % 16 ≠ 0) (hs : ¬ IsSquare 658) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 658 % 2 ∧
      658 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (hc : 659 % 16 ≠ 0) (hs : ¬ IsSquare 659) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 659 % 2 ∧
      659 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hc : 660 % 16 ≠ 0) (hs : ¬ IsSquare 660) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 660 % 2 ∧
      660 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 2, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (hc : 661 % 16 ≠ 0) (hs : ¬ IsSquare 661) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 661 % 2 ∧
      661 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (hc : 662 % 16 ≠ 0) (hs : ¬ IsSquare 662) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 662 % 2 ∧
      662 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (hc : 663 % 16 ≠ 0) (hs : ¬ IsSquare 663) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 663 % 2 ∧
      663 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (hc : 664 % 16 ≠ 0) (hs : ¬ IsSquare 664) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 664 % 2 ∧
      664 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (hc : 665 % 16 ≠ 0) (hs : ¬ IsSquare 665) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 665 % 2 ∧
      665 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (hc : 666 % 16 ≠ 0) (hs : ¬ IsSquare 666) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 666 % 2 ∧
      666 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (hc : 667 % 16 ≠ 0) (hs : ¬ IsSquare 667) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 667 % 2 ∧
      667 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (hc : 668 % 16 ≠ 0) (hs : ¬ IsSquare 668) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 668 % 2 ∧
      668 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (hc : 669 % 16 ≠ 0) (hs : ¬ IsSquare 669) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 669 % 2 ∧
      669 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 2, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (hc : 670 % 16 ≠ 0) (hs : ¬ IsSquare 670) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 670 % 2 ∧
      670 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (hc : 671 % 16 ≠ 0) (hs : ¬ IsSquare 671) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 671 % 2 ∧
      671 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 0, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (hc : 672 % 16 ≠ 0) (hs : ¬ IsSquare 672) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 672 % 2 ∧
      672 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_673 (hc : 673 % 16 ≠ 0) (hs : ¬ IsSquare 673) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 673 % 2 ∧
      673 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 2, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hc : 674 % 16 ≠ 0) (hs : ¬ IsSquare 674) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 674 % 2 ∧
      674 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 2, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (hc : 675 % 16 ≠ 0) (hs : ¬ IsSquare 675) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 675 % 2 ∧
      675 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 3, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (hc : 676 % 16 ≠ 0) (hs : ¬ IsSquare 676) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 676 % 2 ∧
      676 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨26, by norm_num⟩ hs
private theorem exists_677 (hc : 677 % 16 ≠ 0) (hs : ¬ IsSquare 677) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 677 % 2 ∧
      677 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 2, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hc : 678 % 16 ≠ 0) (hs : ¬ IsSquare 678) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 678 % 2 ∧
      678 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 1, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (hc : 679 % 16 ≠ 0) (hs : ¬ IsSquare 679) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 679 % 2 ∧
      679 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 0, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (hc : 680 % 16 ≠ 0) (hs : ¬ IsSquare 680) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 680 % 2 ∧
      680 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (hc : 681 % 16 ≠ 0) (hs : ¬ IsSquare 681) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 681 % 2 ∧
      681 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 2, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (hc : 682 % 16 ≠ 0) (hs : ¬ IsSquare 682) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 682 % 2 ∧
      682 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 3, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (hc : 683 % 16 ≠ 0) (hs : ¬ IsSquare 683) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 683 % 2 ∧
      683 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hc : 684 % 16 ≠ 0) (hs : ¬ IsSquare 684) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 684 % 2 ∧
      684 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (hc : 685 % 16 ≠ 0) (hs : ¬ IsSquare 685) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 685 % 2 ∧
      685 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (hc : 686 % 16 ≠ 0) (hs : ¬ IsSquare 686) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 686 % 2 ∧
      686 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 5, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (hc : 687 % 16 ≠ 0) (hs : ¬ IsSquare 687) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 687 % 2 ∧
      687 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 5, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (hc : 688 % 16 ≠ 0) (hs : ¬ IsSquare 688) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 688 % 2 ∧
      688 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_689 (hc : 689 % 16 ≠ 0) (hs : ¬ IsSquare 689) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 689 % 2 ∧
      689 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (hc : 690 % 16 ≠ 0) (hs : ¬ IsSquare 690) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 690 % 2 ∧
      690 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (hc : 691 % 16 ≠ 0) (hs : ¬ IsSquare 691) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 691 % 2 ∧
      691 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 5, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (hc : 692 % 16 ≠ 0) (hs : ¬ IsSquare 692) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 692 % 2 ∧
      692 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (hc : 693 % 16 ≠ 0) (hs : ¬ IsSquare 693) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 693 % 2 ∧
      693 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (hc : 694 % 16 ≠ 0) (hs : ¬ IsSquare 694) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 694 % 2 ∧
      694 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 4, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (hc : 695 % 16 ≠ 0) (hs : ¬ IsSquare 695) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 695 % 2 ∧
      695 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (hc : 696 % 16 ≠ 0) (hs : ¬ IsSquare 696) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 696 % 2 ∧
      696 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (hc : 697 % 16 ≠ 0) (hs : ¬ IsSquare 697) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 697 % 2 ∧
      697 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (hc : 698 % 16 ≠ 0) (hs : ¬ IsSquare 698) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 698 % 2 ∧
      698 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (hc : 699 % 16 ≠ 0) (hs : ¬ IsSquare 699) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 699 % 2 ∧
      699 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (hc : 700 % 16 ≠ 0) (hs : ¬ IsSquare 700) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 700 % 2 ∧
      700 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (hc : 701 % 16 ≠ 0) (hs : ¬ IsSquare 701) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 701 % 2 ∧
      701 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hc : 702 % 16 ≠ 0) (hs : ¬ IsSquare 702) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 702 % 2 ∧
      702 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (hc : 703 % 16 ≠ 0) (hs : ¬ IsSquare 703) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 703 % 2 ∧
      703 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (hc : 704 % 16 ≠ 0) (hs : ¬ IsSquare 704) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 704 % 2 ∧
      704 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_705 (hc : 705 % 16 ≠ 0) (hs : ¬ IsSquare 705) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 705 % 2 ∧
      705 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (hc : 706 % 16 ≠ 0) (hs : ¬ IsSquare 706) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 706 % 2 ∧
      706 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (hc : 707 % 16 ≠ 0) (hs : ¬ IsSquare 707) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 707 % 2 ∧
      707 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (hc : 708 % 16 ≠ 0) (hs : ¬ IsSquare 708) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 708 % 2 ∧
      708 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (hc : 709 % 16 ≠ 0) (hs : ¬ IsSquare 709) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 709 % 2 ∧
      709 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hc : 710 % 16 ≠ 0) (hs : ¬ IsSquare 710) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 710 % 2 ∧
      710 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (hc : 711 % 16 ≠ 0) (hs : ¬ IsSquare 711) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 711 % 2 ∧
      711 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 2, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (hc : 712 % 16 ≠ 0) (hs : ¬ IsSquare 712) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 712 % 2 ∧
      712 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 5, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (hc : 713 % 16 ≠ 0) (hs : ¬ IsSquare 713) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 713 % 2 ∧
      713 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (hc : 714 % 16 ≠ 0) (hs : ¬ IsSquare 714) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 714 % 2 ∧
      714 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (hc : 715 % 16 ≠ 0) (hs : ¬ IsSquare 715) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 715 % 2 ∧
      715 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (hc : 716 % 16 ≠ 0) (hs : ¬ IsSquare 716) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 716 % 2 ∧
      716 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (hc : 717 % 16 ≠ 0) (hs : ¬ IsSquare 717) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 717 % 2 ∧
      717 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (hc : 718 % 16 ≠ 0) (hs : ¬ IsSquare 718) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 718 % 2 ∧
      718 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (hc : 719 % 16 ≠ 0) (hs : ¬ IsSquare 719) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 719 % 2 ∧
      719 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5, 1, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hc : 720 % 16 ≠ 0) (hs : ¬ IsSquare 720) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 720 % 2 ∧
      720 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_721 (hc : 721 % 16 ≠ 0) (hs : ¬ IsSquare 721) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 721 % 2 ∧
      721 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5, 2, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (hc : 722 % 16 ≠ 0) (hs : ¬ IsSquare 722) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 722 % 2 ∧
      722 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (hc : 723 % 16 ≠ 0) (hs : ¬ IsSquare 723) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 723 % 2 ∧
      723 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (hc : 724 % 16 ≠ 0) (hs : ¬ IsSquare 724) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 724 % 2 ∧
      724 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 0, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (hc : 725 % 16 ≠ 0) (hs : ¬ IsSquare 725) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 725 % 2 ∧
      725 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (hc : 726 % 16 ≠ 0) (hs : ¬ IsSquare 726) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 726 % 2 ∧
      726 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 4, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (hc : 727 % 16 ≠ 0) (hs : ¬ IsSquare 727) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 727 % 2 ∧
      727 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 5, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hc : 728 % 16 ≠ 0) (hs : ¬ IsSquare 728) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 728 % 2 ∧
      728 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (hc : 729 % 16 ≠ 0) (hs : ¬ IsSquare 729) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 729 % 2 ∧
      729 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨27, by norm_num⟩ hs
private theorem exists_730 (hc : 730 % 16 ≠ 0) (hs : ¬ IsSquare 730) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 730 % 2 ∧
      730 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (hc : 731 % 16 ≠ 0) (hs : ¬ IsSquare 731) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 731 % 2 ∧
      731 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 5, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (hc : 732 % 16 ≠ 0) (hs : ¬ IsSquare 732) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 732 % 2 ∧
      732 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 2, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 3, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (hc : 733 % 16 ≠ 0) (hs : ¬ IsSquare 733) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 733 % 2 ∧
      733 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 2, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hc : 734 % 16 ≠ 0) (hs : ¬ IsSquare 734) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 734 % 2 ∧
      734 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (hc : 735 % 16 ≠ 0) (hs : ¬ IsSquare 735) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 735 % 2 ∧
      735 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 4, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (hc : 736 % 16 ≠ 0) (hs : ¬ IsSquare 736) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 736 % 2 ∧
      736 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_737 (hc : 737 % 16 ≠ 0) (hs : ¬ IsSquare 737) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 737 % 2 ∧
      737 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (hc : 738 % 16 ≠ 0) (hs : ¬ IsSquare 738) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 738 % 2 ∧
      738 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (hc : 739 % 16 ≠ 0) (hs : ¬ IsSquare 739) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 739 % 2 ∧
      739 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hc : 740 % 16 ≠ 0) (hs : ¬ IsSquare 740) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 740 % 2 ∧
      740 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (hc : 741 % 16 ≠ 0) (hs : ¬ IsSquare 741) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 741 % 2 ∧
      741 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 2, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (hc : 742 % 16 ≠ 0) (hs : ¬ IsSquare 742) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 742 % 2 ∧
      742 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (hc : 743 % 16 ≠ 0) (hs : ¬ IsSquare 743) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 743 % 2 ∧
      743 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hc : 744 % 16 ≠ 0) (hs : ¬ IsSquare 744) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 744 % 2 ∧
      744 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (hc : 745 % 16 ≠ 0) (hs : ¬ IsSquare 745) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 745 % 2 ∧
      745 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 0, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (hc : 746 % 16 ≠ 0) (hs : ¬ IsSquare 746) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 746 % 2 ∧
      746 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (hc : 747 % 16 ≠ 0) (hs : ¬ IsSquare 747) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 747 % 2 ∧
      747 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (hc : 748 % 16 ≠ 0) (hs : ¬ IsSquare 748) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 748 % 2 ∧
      748 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 2, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (hc : 749 % 16 ≠ 0) (hs : ¬ IsSquare 749) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 749 % 2 ∧
      749 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (hc : 750 % 16 ≠ 0) (hs : ¬ IsSquare 750) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 750 % 2 ∧
      750 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_601 h0 h1
  · exact exists_602 h0 h1
  · exact exists_603 h0 h1
  · exact exists_604 h0 h1
  · exact exists_605 h0 h1
  · exact exists_606 h0 h1
  · exact exists_607 h0 h1
  · exact exists_608 h0 h1
  · exact exists_609 h0 h1
  · exact exists_610 h0 h1
  · exact exists_611 h0 h1
  · exact exists_612 h0 h1
  · exact exists_613 h0 h1
  · exact exists_614 h0 h1
  · exact exists_615 h0 h1
  · exact exists_616 h0 h1
  · exact exists_617 h0 h1
  · exact exists_618 h0 h1
  · exact exists_619 h0 h1
  · exact exists_620 h0 h1
  · exact exists_621 h0 h1
  · exact exists_622 h0 h1
  · exact exists_623 h0 h1
  · exact exists_624 h0 h1
  · exact exists_625 h0 h1
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
  · exact exists_628 h0 h1
  · exact exists_629 h0 h1
  · exact exists_630 h0 h1
  · exact exists_631 h0 h1
  · exact exists_632 h0 h1
  · exact exists_633 h0 h1
  · exact exists_634 h0 h1
  · exact exists_635 h0 h1
  · exact exists_636 h0 h1
  · exact exists_637 h0 h1
  · exact exists_638 h0 h1
  · exact exists_639 h0 h1
  · exact exists_640 h0 h1
  · exact exists_641 h0 h1
  · exact exists_642 h0 h1
  · exact exists_643 h0 h1
  · exact exists_644 h0 h1
  · exact exists_645 h0 h1
  · exact exists_646 h0 h1
  · exact exists_647 h0 h1
  · exact exists_648 h0 h1
  · exact exists_649 h0 h1
  · exact exists_650 h0 h1
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_651 h0 h1
  · exact exists_652 h0 h1
  · exact exists_653 h0 h1
  · exact exists_654 h0 h1
  · exact exists_655 h0 h1
  · exact exists_656 h0 h1
  · exact exists_657 h0 h1
  · exact exists_658 h0 h1
  · exact exists_659 h0 h1
  · exact exists_660 h0 h1
  · exact exists_661 h0 h1
  · exact exists_662 h0 h1
  · exact exists_663 h0 h1
  · exact exists_664 h0 h1
  · exact exists_665 h0 h1
  · exact exists_666 h0 h1
  · exact exists_667 h0 h1
  · exact exists_668 h0 h1
  · exact exists_669 h0 h1
  · exact exists_670 h0 h1
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_676 h0 h1
  · exact exists_677 h0 h1
  · exact exists_678 h0 h1
  · exact exists_679 h0 h1
  · exact exists_680 h0 h1
  · exact exists_681 h0 h1
  · exact exists_682 h0 h1
  · exact exists_683 h0 h1
  · exact exists_684 h0 h1
  · exact exists_685 h0 h1
  · exact exists_686 h0 h1
  · exact exists_687 h0 h1
  · exact exists_688 h0 h1
  · exact exists_689 h0 h1
  · exact exists_690 h0 h1
  · exact exists_691 h0 h1
  · exact exists_692 h0 h1
  · exact exists_693 h0 h1
  · exact exists_694 h0 h1
  · exact exists_695 h0 h1
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_701 h0 h1
  · exact exists_702 h0 h1
  · exact exists_703 h0 h1
  · exact exists_704 h0 h1
  · exact exists_705 h0 h1
  · exact exists_706 h0 h1
  · exact exists_707 h0 h1
  · exact exists_708 h0 h1
  · exact exists_709 h0 h1
  · exact exists_710 h0 h1
  · exact exists_711 h0 h1
  · exact exists_712 h0 h1
  · exact exists_713 h0 h1
  · exact exists_714 h0 h1
  · exact exists_715 h0 h1
  · exact exists_716 h0 h1
  · exact exists_717 h0 h1
  · exact exists_718 h0 h1
  · exact exists_719 h0 h1
  · exact exists_720 h0 h1
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_726 h0 h1
  · exact exists_727 h0 h1
  · exact exists_728 h0 h1
  · exact exists_729 h0 h1
  · exact exists_730 h0 h1
  · exact exists_731 h0 h1
  · exact exists_732 h0 h1
  · exact exists_733 h0 h1
  · exact exists_734 h0 h1
  · exact exists_735 h0 h1
  · exact exists_736 h0 h1
  · exact exists_737 h0 h1
  · exact exists_738 h0 h1
  · exact exists_739 h0 h1
  · exact exists_740 h0 h1
  · exact exists_741 h0 h1
  · exact exists_742 h0 h1
  · exact exists_743 h0 h1
  · exact exists_744 h0 h1
  · exact exists_745 h0 h1
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0 h1
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0 h1
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0 h1
  exact block_726_750 n h726 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → n % 16 ≠ 0 → ¬ IsSquare n → ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

def H2 : Prop := ∀ n : ℕ, 750 < n → n % 16 ≠ 0 → ¬ IsSquare n → ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a350088_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a350088_R1_H3_R1_H2_R1_H2_R1_H2_R1
