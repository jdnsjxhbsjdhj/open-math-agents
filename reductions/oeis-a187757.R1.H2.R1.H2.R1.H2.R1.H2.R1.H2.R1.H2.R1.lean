import OMAReductions.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a187757.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4750 (cases in [4601, 4750]). -/

namespace OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4601 (h1 : 1 < 4601) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4601 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4602 (h1 : 1 < 4602) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4602 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨220, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4603 (h1 : 1 < 4603) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4603 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4604 (h1 : 1 < 4604) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4604 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4605 (h1 : 1 < 4605) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4605 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨312, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4606 (h1 : 1 < 4606) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4606 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨220, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4607 (h1 : 1 < 4607) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4607 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4608 (h1 : 1 < 4608) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4608 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨182, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4609 (h1 : 1 < 4609) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4609 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4610 (h1 : 1 < 4610) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4610 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨287, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4611 (h1 : 1 < 4611) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4611 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4612 (h1 : 1 < 4612) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4612 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4613 (h1 : 1 < 4613) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4613 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨357, 4256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4614 (h1 : 1 < 4614) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4614 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨278, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4615 (h1 : 1 < 4615) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4615 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4616 (h1 : 1 < 4616) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4616 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4617 (h1 : 1 < 4617) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4617 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4616, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4618 (h1 : 1 < 4618) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4618 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4616, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4619 (h1 : 1 < 4619) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4619 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4616, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4620 (h1 : 1 < 4620) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4620 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4621 (h1 : 1 < 4621) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4621 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4616, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4622 (h1 : 1 < 4622) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4622 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4623 (h1 : 1 < 4623) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4623 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4624 (h1 : 1 < 4624) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4624 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4625 (h1 : 1 < 4625) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4625 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4626 (h1 : 1 < 4626) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4626 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4627 (h1 : 1 < 4627) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4627 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4628 (h1 : 1 < 4628) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4628 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4629 (h1 : 1 < 4629) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4629 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4630 (h1 : 1 < 4630) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4630 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4631 (h1 : 1 < 4631) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4631 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨205, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4632 (h1 : 1 < 4632) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4632 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4633 (h1 : 1 < 4633) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4633 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4634 (h1 : 1 < 4634) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4634 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4635 (h1 : 1 < 4635) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4635 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4636 (h1 : 1 < 4636) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4636 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4637 (h1 : 1 < 4637) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4637 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4638 (h1 : 1 < 4638) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4638 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4639 (h1 : 1 < 4639) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4639 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4640 (h1 : 1 < 4640) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4640 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4641 (h1 : 1 < 4641) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4641 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4642 (h1 : 1 < 4642) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4642 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4643 (h1 : 1 < 4643) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4643 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4644 (h1 : 1 < 4644) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4644 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4645 (h1 : 1 < 4645) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4645 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4646 (h1 : 1 < 4646) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4646 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4647 (h1 : 1 < 4647) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4647 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4648 (h1 : 1 < 4648) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4648 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4649 (h1 : 1 < 4649) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4649 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4650 (h1 : 1 < 4650) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4650 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4651 (h1 : 1 < 4651) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4651 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4652 (h1 : 1 < 4652) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4652 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4653 (h1 : 1 < 4653) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4653 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4654 (h1 : 1 < 4654) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4654 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4655 (h1 : 1 < 4655) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4655 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4656 (h1 : 1 < 4656) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4656 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4657 (h1 : 1 < 4657) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4657 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4658 (h1 : 1 < 4658) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4658 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4659 (h1 : 1 < 4659) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4659 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4660 (h1 : 1 < 4660) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4660 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4661 (h1 : 1 < 4661) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4661 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4662 (h1 : 1 < 4662) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4662 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4663 (h1 : 1 < 4663) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4663 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4664 (h1 : 1 < 4664) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4664 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4665 (h1 : 1 < 4665) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4665 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4666 (h1 : 1 < 4666) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4666 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4667 (h1 : 1 < 4667) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4667 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4668 (h1 : 1 < 4668) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4668 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4669 (h1 : 1 < 4669) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4669 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4670 (h1 : 1 < 4670) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4670 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4671 (h1 : 1 < 4671) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4671 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4672 (h1 : 1 < 4672) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4672 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4673 (h1 : 1 < 4673) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4673 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4674 (h1 : 1 < 4674) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4674 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4675 (h1 : 1 < 4675) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4675 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4676 (h1 : 1 < 4676) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4676 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4677 (h1 : 1 < 4677) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4677 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4678 (h1 : 1 < 4678) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4678 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4679 (h1 : 1 < 4679) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4679 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4680 (h1 : 1 < 4680) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4680 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4681 (h1 : 1 < 4681) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4681 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4682 (h1 : 1 < 4682) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4682 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4683 (h1 : 1 < 4683) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4683 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4684 (h1 : 1 < 4684) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4684 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4685 (h1 : 1 < 4685) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4685 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4686 (h1 : 1 < 4686) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4686 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4687 (h1 : 1 < 4687) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4687 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4688 (h1 : 1 < 4688) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4688 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4689 (h1 : 1 < 4689) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4689 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4690 (h1 : 1 < 4690) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4690 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4691 (h1 : 1 < 4691) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4691 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4692 (h1 : 1 < 4692) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4692 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4693 (h1 : 1 < 4693) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4693 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4694 (h1 : 1 < 4694) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4694 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4695 (h1 : 1 < 4695) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4695 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4696 (h1 : 1 < 4696) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4696 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4697 (h1 : 1 < 4697) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4697 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4698 (h1 : 1 < 4698) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4698 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4699 (h1 : 1 < 4699) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4699 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4700 (h1 : 1 < 4700) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4700 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 4623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4701 (h1 : 1 < 4701) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4701 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4702 (h1 : 1 < 4702) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4702 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4703 (h1 : 1 < 4703) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4703 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4704 (h1 : 1 < 4704) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4704 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4705 (h1 : 1 < 4705) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4705 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4706 (h1 : 1 < 4706) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4706 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4707 (h1 : 1 < 4707) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4707 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4708 (h1 : 1 < 4708) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4708 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨137, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4709 (h1 : 1 < 4709) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4709 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4710 (h1 : 1 < 4710) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4710 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4711 (h1 : 1 < 4711) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4711 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4712 (h1 : 1 < 4712) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4712 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨495, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4713 (h1 : 1 < 4713) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4713 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4714 (h1 : 1 < 4714) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4714 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4715 (h1 : 1 < 4715) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4715 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4716 (h1 : 1 < 4716) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4716 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4717 (h1 : 1 < 4717) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4717 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4718 (h1 : 1 < 4718) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4718 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4719 (h1 : 1 < 4719) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4719 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 4616, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4720 (h1 : 1 < 4720) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4720 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4721 (h1 : 1 < 4721) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4721 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨175, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4722 (h1 : 1 < 4722) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4722 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4723 (h1 : 1 < 4723) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4723 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4724 (h1 : 1 < 4724) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4724 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4725 (h1 : 1 < 4725) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4725 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4726 (h1 : 1 < 4726) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4726 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 4623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4727 (h1 : 1 < 4727) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4727 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4728 (h1 : 1 < 4728) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4728 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨87, 4641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4729 (h1 : 1 < 4729) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4729 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4730 (h1 : 1 < 4730) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4730 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4731 (h1 : 1 < 4731) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4731 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4732 (h1 : 1 < 4732) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4732 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4733 (h1 : 1 < 4733) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4733 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4734 (h1 : 1 < 4734) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4734 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4735 (h1 : 1 < 4735) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4735 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨283, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4736 (h1 : 1 < 4736) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4736 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4737 (h1 : 1 < 4737) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4737 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4738 (h1 : 1 < 4738) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4738 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4739 (h1 : 1 < 4739) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4739 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4738, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4740 (h1 : 1 < 4740) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4740 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4738, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4741 (h1 : 1 < 4741) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4741 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4738, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4742 (h1 : 1 < 4742) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4742 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨500, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4743 (h1 : 1 < 4743) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4743 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4738, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4744 (h1 : 1 < 4744) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4744 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨87, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4745 (h1 : 1 < 4745) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4745 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4738, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4746 (h1 : 1 < 4746) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4746 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4747 (h1 : 1 < 4747) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4747 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4748 (h1 : 1 < 4748) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4748 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4738, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4749 (h1 : 1 < 4749) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4749 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨333, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4750 (h1 : 1 < 4750) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4750 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4738, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_4601_4625 (n : ℕ) (hlo : 4601 ≤ n) (hhi : n ≤ 4625) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4601 h0
  · exact exists_4602 h0
  · exact exists_4603 h0
  · exact exists_4604 h0
  · exact exists_4605 h0
  · exact exists_4606 h0
  · exact exists_4607 h0
  · exact exists_4608 h0
  · exact exists_4609 h0
  · exact exists_4610 h0
  · exact exists_4611 h0
  · exact exists_4612 h0
  · exact exists_4613 h0
  · exact exists_4614 h0
  · exact exists_4615 h0
  · exact exists_4616 h0
  · exact exists_4617 h0
  · exact exists_4618 h0
  · exact exists_4619 h0
  · exact exists_4620 h0
  · exact exists_4621 h0
  · exact exists_4622 h0
  · exact exists_4623 h0
  · exact exists_4624 h0
  · exact exists_4625 h0
private theorem block_4626_4650 (n : ℕ) (hlo : 4626 ≤ n) (hhi : n ≤ 4650) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4626 h0
  · exact exists_4627 h0
  · exact exists_4628 h0
  · exact exists_4629 h0
  · exact exists_4630 h0
  · exact exists_4631 h0
  · exact exists_4632 h0
  · exact exists_4633 h0
  · exact exists_4634 h0
  · exact exists_4635 h0
  · exact exists_4636 h0
  · exact exists_4637 h0
  · exact exists_4638 h0
  · exact exists_4639 h0
  · exact exists_4640 h0
  · exact exists_4641 h0
  · exact exists_4642 h0
  · exact exists_4643 h0
  · exact exists_4644 h0
  · exact exists_4645 h0
  · exact exists_4646 h0
  · exact exists_4647 h0
  · exact exists_4648 h0
  · exact exists_4649 h0
  · exact exists_4650 h0
private theorem block_4651_4675 (n : ℕ) (hlo : 4651 ≤ n) (hhi : n ≤ 4675) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4651 h0
  · exact exists_4652 h0
  · exact exists_4653 h0
  · exact exists_4654 h0
  · exact exists_4655 h0
  · exact exists_4656 h0
  · exact exists_4657 h0
  · exact exists_4658 h0
  · exact exists_4659 h0
  · exact exists_4660 h0
  · exact exists_4661 h0
  · exact exists_4662 h0
  · exact exists_4663 h0
  · exact exists_4664 h0
  · exact exists_4665 h0
  · exact exists_4666 h0
  · exact exists_4667 h0
  · exact exists_4668 h0
  · exact exists_4669 h0
  · exact exists_4670 h0
  · exact exists_4671 h0
  · exact exists_4672 h0
  · exact exists_4673 h0
  · exact exists_4674 h0
  · exact exists_4675 h0
private theorem block_4676_4700 (n : ℕ) (hlo : 4676 ≤ n) (hhi : n ≤ 4700) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4676 h0
  · exact exists_4677 h0
  · exact exists_4678 h0
  · exact exists_4679 h0
  · exact exists_4680 h0
  · exact exists_4681 h0
  · exact exists_4682 h0
  · exact exists_4683 h0
  · exact exists_4684 h0
  · exact exists_4685 h0
  · exact exists_4686 h0
  · exact exists_4687 h0
  · exact exists_4688 h0
  · exact exists_4689 h0
  · exact exists_4690 h0
  · exact exists_4691 h0
  · exact exists_4692 h0
  · exact exists_4693 h0
  · exact exists_4694 h0
  · exact exists_4695 h0
  · exact exists_4696 h0
  · exact exists_4697 h0
  · exact exists_4698 h0
  · exact exists_4699 h0
  · exact exists_4700 h0
private theorem block_4701_4725 (n : ℕ) (hlo : 4701 ≤ n) (hhi : n ≤ 4725) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4701 h0
  · exact exists_4702 h0
  · exact exists_4703 h0
  · exact exists_4704 h0
  · exact exists_4705 h0
  · exact exists_4706 h0
  · exact exists_4707 h0
  · exact exists_4708 h0
  · exact exists_4709 h0
  · exact exists_4710 h0
  · exact exists_4711 h0
  · exact exists_4712 h0
  · exact exists_4713 h0
  · exact exists_4714 h0
  · exact exists_4715 h0
  · exact exists_4716 h0
  · exact exists_4717 h0
  · exact exists_4718 h0
  · exact exists_4719 h0
  · exact exists_4720 h0
  · exact exists_4721 h0
  · exact exists_4722 h0
  · exact exists_4723 h0
  · exact exists_4724 h0
  · exact exists_4725 h0
private theorem block_4726_4750 (n : ℕ) (hlo : 4726 ≤ n) (hhi : n ≤ 4750) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4726 h0
  · exact exists_4727 h0
  · exact exists_4728 h0
  · exact exists_4729 h0
  · exact exists_4730 h0
  · exact exists_4731 h0
  · exact exists_4732 h0
  · exact exists_4733 h0
  · exact exists_4734 h0
  · exact exists_4735 h0
  · exact exists_4736 h0
  · exact exists_4737 h0
  · exact exists_4738 h0
  · exact exists_4739 h0
  · exact exists_4740 h0
  · exact exists_4741 h0
  · exact exists_4742 h0
  · exact exists_4743 h0
  · exact exists_4744 h0
  · exact exists_4745 h0
  · exact exists_4746 h0
  · exact exists_4747 h0
  · exact exists_4748 h0
  · exact exists_4749 h0
  · exact exists_4750 h0

private theorem of_range (n : ℕ) (hlo : 4601 ≤ n) (hN : n ≤ 4750) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 4626 with h4626 | h4626
  · exact block_4601_4625 n hlo (Nat.lt_succ_iff.mp h4626) h0
  rcases Nat.lt_or_ge n 4651 with h4651 | h4651
  · exact block_4626_4650 n h4626 (Nat.lt_succ_iff.mp h4651) h0
  rcases Nat.lt_or_ge n 4676 with h4676 | h4676
  · exact block_4651_4675 n h4651 (Nat.lt_succ_iff.mp h4676) h0
  rcases Nat.lt_or_ge n 4701 with h4701 | h4701
  · exact block_4676_4700 n h4676 (Nat.lt_succ_iff.mp h4701) h0
  rcases Nat.lt_or_ge n 4726 with h4726 | h4726
  · exact block_4701_4725 n h4701 (Nat.lt_succ_iff.mp h4726) h0
  exact block_4726_4750 n h4726 hN h0

def H1 : Prop := ∀ n : ℕ, 4600 < n → n ≤ 4750 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop := ∀ n : ℕ, 4750 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 4601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 4750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
