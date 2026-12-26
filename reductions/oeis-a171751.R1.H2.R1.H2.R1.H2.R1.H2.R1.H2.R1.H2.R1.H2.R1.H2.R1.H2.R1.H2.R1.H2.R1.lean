import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4720 (cases in [4571, 4720]). -/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4571 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4571 ∧ (4571 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4572 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4572 ∧ (4572 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4573 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4573 ∧ (4573 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4574 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4574 ∧ (4574 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4575 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4575 ∧ (4575 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4576 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4576 ∧ (4576 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4577 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4577 ∧ (4577 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4578 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4578 ∧ (4578 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4579 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4579 ∧ (4579 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4580 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4580 ∧ (4580 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4581 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4581 ∧ (4581 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4582 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4582 ∧ (4582 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4583 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4583 ∧ (4583 * k + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4584 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4584 ∧ (4584 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4585 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4585 ∧ (4585 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4586 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4586 ∧ (4586 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4587 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4587 ∧ (4587 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4588 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4588 ∧ (4588 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4589 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4589 ∧ (4589 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4590 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4590 ∧ (4590 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4591 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4591 ∧ (4591 * k + 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4592 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4592 ∧ (4592 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4593 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4593 ∧ (4593 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4594 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4594 ∧ (4594 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4595 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4595 ∧ (4595 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4596 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4596 ∧ (4596 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4597 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4597 ∧ (4597 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4598 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4598 ∧ (4598 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4599 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4599 ∧ (4599 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4600 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4600 ∧ (4600 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4601 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4601 ∧ (4601 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4602 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4602 ∧ (4602 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4603 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4603 ∧ (4603 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4604 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4604 ∧ (4604 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4605 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4605 ∧ (4605 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4606 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4606 ∧ (4606 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4607 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4607 ∧ (4607 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4608 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4608 ∧ (4608 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4609 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4609 ∧ (4609 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4610 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4610 ∧ (4610 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4611 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4611 ∧ (4611 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4612 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4612 ∧ (4612 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4613 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4613 ∧ (4613 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4614 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4614 ∧ (4614 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4615 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4615 ∧ (4615 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4616 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4616 ∧ (4616 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4617 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4617 ∧ (4617 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4618 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4618 ∧ (4618 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4619 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4619 ∧ (4619 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4620 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4620 ∧ (4620 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4621 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4621 ∧ (4621 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4622 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4622 ∧ (4622 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4623 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4623 ∧ (4623 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4624 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4624 ∧ (4624 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4625 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4625 ∧ (4625 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4626 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4626 ∧ (4626 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4627 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4627 ∧ (4627 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4628 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4628 ∧ (4628 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4629 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4629 ∧ (4629 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4630 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4630 ∧ (4630 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4631 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4631 ∧ (4631 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4632 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4632 ∧ (4632 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4633 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4633 ∧ (4633 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4634 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4634 ∧ (4634 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4635 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4635 ∧ (4635 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4636 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4636 ∧ (4636 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4637 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4637 ∧ (4637 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4638 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4638 ∧ (4638 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4639 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4639 ∧ (4639 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4640 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4640 ∧ (4640 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4641 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4641 ∧ (4641 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4642 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4642 ∧ (4642 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4643 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4643 ∧ (4643 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4644 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4644 ∧ (4644 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4645 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4645 ∧ (4645 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4646 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4646 ∧ (4646 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4647 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4647 ∧ (4647 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4648 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4648 ∧ (4648 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4649 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4649 ∧ (4649 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4650 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4650 ∧ (4650 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4651 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4651 ∧ (4651 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4652 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4652 ∧ (4652 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4653 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4653 ∧ (4653 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4654 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4654 ∧ (4654 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4655 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4655 ∧ (4655 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4656 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4656 ∧ (4656 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4657 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4657 ∧ (4657 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4658 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4658 ∧ (4658 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4659 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4659 ∧ (4659 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4660 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4660 ∧ (4660 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4661 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4661 ∧ (4661 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4662 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4662 ∧ (4662 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4663 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4663 ∧ (4663 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4664 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4664 ∧ (4664 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4665 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4665 ∧ (4665 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4666 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4666 ∧ (4666 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4667 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4667 ∧ (4667 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4668 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4668 ∧ (4668 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4669 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4669 ∧ (4669 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4670 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4670 ∧ (4670 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4671 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4671 ∧ (4671 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4672 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4672 ∧ (4672 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4673 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4673 ∧ (4673 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4674 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4674 ∧ (4674 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4675 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4675 ∧ (4675 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4676 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4676 ∧ (4676 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4677 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4677 ∧ (4677 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4678 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4678 ∧ (4678 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4679 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4679 ∧ (4679 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4680 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4680 ∧ (4680 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4681 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4681 ∧ (4681 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4682 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4682 ∧ (4682 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4683 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4683 ∧ (4683 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4684 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4684 ∧ (4684 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4685 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4685 ∧ (4685 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4686 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4686 ∧ (4686 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4687 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4687 ∧ (4687 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4688 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4688 ∧ (4688 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4689 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4689 ∧ (4689 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4690 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4690 ∧ (4690 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4691 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4691 ∧ (4691 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4692 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4692 ∧ (4692 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4693 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4693 ∧ (4693 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4694 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4694 ∧ (4694 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4695 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4695 ∧ (4695 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4696 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4696 ∧ (4696 * k + 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4697 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4697 ∧ (4697 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4698 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4698 ∧ (4698 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4699 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4699 ∧ (4699 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4700 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4700 ∧ (4700 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4701 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4701 ∧ (4701 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4702 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4702 ∧ (4702 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4703 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4703 ∧ (4703 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4704 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4704 ∧ (4704 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4705 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4705 ∧ (4705 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4706 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4706 ∧ (4706 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4707 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4707 ∧ (4707 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4708 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4708 ∧ (4708 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4709 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4709 ∧ (4709 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4710 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4710 ∧ (4710 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4711 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4711 ∧ (4711 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4712 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4712 ∧ (4712 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4713 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4713 ∧ (4713 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4714 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4714 ∧ (4714 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4715 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4715 ∧ (4715 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4716 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4716 ∧ (4716 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4717 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4717 ∧ (4717 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4718 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4718 ∧ (4718 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4719 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4719 ∧ (4719 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4720 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4720 ∧ (4720 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩

private theorem block_4571_4595 (n : ℕ) (hlo : 4571 ≤ n) (hhi : n ≤ 4595) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4571
  · exact exists_4572
  · exact exists_4573
  · exact exists_4574
  · exact exists_4575
  · exact exists_4576
  · exact exists_4577
  · exact exists_4578
  · exact exists_4579
  · exact exists_4580
  · exact exists_4581
  · exact exists_4582
  · exact exists_4583
  · exact exists_4584
  · exact exists_4585
  · exact exists_4586
  · exact exists_4587
  · exact exists_4588
  · exact exists_4589
  · exact exists_4590
  · exact exists_4591
  · exact exists_4592
  · exact exists_4593
  · exact exists_4594
  · exact exists_4595
private theorem block_4596_4620 (n : ℕ) (hlo : 4596 ≤ n) (hhi : n ≤ 4620) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4596
  · exact exists_4597
  · exact exists_4598
  · exact exists_4599
  · exact exists_4600
  · exact exists_4601
  · exact exists_4602
  · exact exists_4603
  · exact exists_4604
  · exact exists_4605
  · exact exists_4606
  · exact exists_4607
  · exact exists_4608
  · exact exists_4609
  · exact exists_4610
  · exact exists_4611
  · exact exists_4612
  · exact exists_4613
  · exact exists_4614
  · exact exists_4615
  · exact exists_4616
  · exact exists_4617
  · exact exists_4618
  · exact exists_4619
  · exact exists_4620
private theorem block_4621_4645 (n : ℕ) (hlo : 4621 ≤ n) (hhi : n ≤ 4645) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4621
  · exact exists_4622
  · exact exists_4623
  · exact exists_4624
  · exact exists_4625
  · exact exists_4626
  · exact exists_4627
  · exact exists_4628
  · exact exists_4629
  · exact exists_4630
  · exact exists_4631
  · exact exists_4632
  · exact exists_4633
  · exact exists_4634
  · exact exists_4635
  · exact exists_4636
  · exact exists_4637
  · exact exists_4638
  · exact exists_4639
  · exact exists_4640
  · exact exists_4641
  · exact exists_4642
  · exact exists_4643
  · exact exists_4644
  · exact exists_4645
private theorem block_4646_4670 (n : ℕ) (hlo : 4646 ≤ n) (hhi : n ≤ 4670) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4646
  · exact exists_4647
  · exact exists_4648
  · exact exists_4649
  · exact exists_4650
  · exact exists_4651
  · exact exists_4652
  · exact exists_4653
  · exact exists_4654
  · exact exists_4655
  · exact exists_4656
  · exact exists_4657
  · exact exists_4658
  · exact exists_4659
  · exact exists_4660
  · exact exists_4661
  · exact exists_4662
  · exact exists_4663
  · exact exists_4664
  · exact exists_4665
  · exact exists_4666
  · exact exists_4667
  · exact exists_4668
  · exact exists_4669
  · exact exists_4670
private theorem block_4671_4695 (n : ℕ) (hlo : 4671 ≤ n) (hhi : n ≤ 4695) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4671
  · exact exists_4672
  · exact exists_4673
  · exact exists_4674
  · exact exists_4675
  · exact exists_4676
  · exact exists_4677
  · exact exists_4678
  · exact exists_4679
  · exact exists_4680
  · exact exists_4681
  · exact exists_4682
  · exact exists_4683
  · exact exists_4684
  · exact exists_4685
  · exact exists_4686
  · exact exists_4687
  · exact exists_4688
  · exact exists_4689
  · exact exists_4690
  · exact exists_4691
  · exact exists_4692
  · exact exists_4693
  · exact exists_4694
  · exact exists_4695
private theorem block_4696_4720 (n : ℕ) (hlo : 4696 ≤ n) (hhi : n ≤ 4720) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4696
  · exact exists_4697
  · exact exists_4698
  · exact exists_4699
  · exact exists_4700
  · exact exists_4701
  · exact exists_4702
  · exact exists_4703
  · exact exists_4704
  · exact exists_4705
  · exact exists_4706
  · exact exists_4707
  · exact exists_4708
  · exact exists_4709
  · exact exists_4710
  · exact exists_4711
  · exact exists_4712
  · exact exists_4713
  · exact exists_4714
  · exact exists_4715
  · exact exists_4716
  · exact exists_4717
  · exact exists_4718
  · exact exists_4719
  · exact exists_4720

private theorem of_range (n : ℕ) (hlo : 4571 ≤ n) (hN : n ≤ 4720) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  rcases Nat.lt_or_ge n 4596 with h4596 | h4596
  · exact block_4571_4595 n hlo (Nat.lt_succ_iff.mp h4596)
  rcases Nat.lt_or_ge n 4621 with h4621 | h4621
  · exact block_4596_4620 n h4596 (Nat.lt_succ_iff.mp h4621)
  rcases Nat.lt_or_ge n 4646 with h4646 | h4646
  · exact block_4621_4645 n h4621 (Nat.lt_succ_iff.mp h4646)
  rcases Nat.lt_or_ge n 4671 with h4671 | h4671
  · exact block_4646_4670 n h4646 (Nat.lt_succ_iff.mp h4671)
  rcases Nat.lt_or_ge n 4696 with h4696 | h4696
  · exact block_4671_4695 n h4671 (Nat.lt_succ_iff.mp h4696)
  exact block_4696_4720 n h4696 hN

def H1 : Prop := ∀ n : ℕ, 4570 < n → n ≤ 4720 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 4720 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4571 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4720
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
