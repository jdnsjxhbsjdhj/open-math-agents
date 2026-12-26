import OMAReductions.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283170.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 (hc : ¬ (16 ∣ 601)) : ∃ a t b s : ℤ, 10 * (601 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-8 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hc : ¬ (16 ∣ 602)) : ∃ a t b s : ℤ, 10 * (602 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (hc : ¬ (16 ∣ 603)) : ∃ a t b s : ℤ, 10 * (603 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-3 : ℤ), (-43 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hc : ¬ (16 ∣ 604)) : ∃ a t b s : ℤ, 10 * (604 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (hc : ¬ (16 ∣ 605)) : ∃ a t b s : ℤ, 10 * (605 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (hc : ¬ (16 ∣ 606)) : ∃ a t b s : ℤ, 10 * (606 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-33 : ℤ), (-7 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (hc : ¬ (16 ∣ 607)) : ∃ a t b s : ℤ, 10 * (607 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-47 : ℤ), (-2 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hc : ¬ (16 ∣ 608)) : ∃ a t b s : ℤ, 10 * (608 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_609 (hc : ¬ (16 ∣ 609)) : ∃ a t b s : ℤ, 10 * (609 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hc : ¬ (16 ∣ 610)) : ∃ a t b s : ℤ, 10 * (610 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-43 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (hc : ¬ (16 ∣ 611)) : ∃ a t b s : ℤ, 10 * (611 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (hc : ¬ (16 ∣ 612)) : ∃ a t b s : ℤ, 10 * (612 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (hc : ¬ (16 ∣ 613)) : ∃ a t b s : ℤ, 10 * (613 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hc : ¬ (16 ∣ 614)) : ∃ a t b s : ℤ, 10 * (614 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-33 : ℤ), (-5 : ℤ), (45 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (hc : ¬ (16 ∣ 615)) : ∃ a t b s : ℤ, 10 * (615 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (hc : ¬ (16 ∣ 616)) : ∃ a t b s : ℤ, 10 * (616 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-4 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (hc : ¬ (16 ∣ 617)) : ∃ a t b s : ℤ, 10 * (617 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-3 : ℤ), (-43 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hc : ¬ (16 ∣ 618)) : ∃ a t b s : ℤ, 10 * (618 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (hc : ¬ (16 ∣ 619)) : ∃ a t b s : ℤ, 10 * (619 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hc : ¬ (16 ∣ 620)) : ∃ a t b s : ℤ, 10 * (620 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (hc : ¬ (16 ∣ 621)) : ∃ a t b s : ℤ, 10 * (621 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-47 : ℤ), (0 : ℤ), (-40 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (hc : ¬ (16 ∣ 622)) : ∃ a t b s : ℤ, 10 * (622 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-37 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (hc : ¬ (16 ∣ 623)) : ∃ a t b s : ℤ, 10 * (623 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (hc : ¬ (16 ∣ 624)) : ∃ a t b s : ℤ, 10 * (624 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_625 (hc : ¬ (16 ∣ 625)) : ∃ a t b s : ℤ, 10 * (625 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-1 : ℤ), (-37 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (hc : ¬ (16 ∣ 626)) : ∃ a t b s : ℤ, 10 * (626 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (hc : ¬ (16 ∣ 627)) : ∃ a t b s : ℤ, 10 * (627 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (hc : ¬ (16 ∣ 628)) : ∃ a t b s : ℤ, 10 * (628 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (hc : ¬ (16 ∣ 629)) : ∃ a t b s : ℤ, 10 * (629 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hc : ¬ (16 ∣ 630)) : ∃ a t b s : ℤ, 10 * (630 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-57 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (hc : ¬ (16 ∣ 631)) : ∃ a t b s : ℤ, 10 * (631 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-1 : ℤ), (-47 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hc : ¬ (16 ∣ 632)) : ∃ a t b s : ℤ, 10 * (632 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (hc : ¬ (16 ∣ 633)) : ∃ a t b s : ℤ, 10 * (633 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-43 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (hc : ¬ (16 ∣ 634)) : ∃ a t b s : ℤ, 10 * (634 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-2 : ℤ), (-28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (hc : ¬ (16 ∣ 635)) : ∃ a t b s : ℤ, 10 * (635 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (hc : ¬ (16 ∣ 636)) : ∃ a t b s : ℤ, 10 * (636 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-6 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (hc : ¬ (16 ∣ 637)) : ∃ a t b s : ℤ, 10 * (637 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (hc : ¬ (16 ∣ 638)) : ∃ a t b s : ℤ, 10 * (638 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-53 : ℤ), (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hc : ¬ (16 ∣ 639)) : ∃ a t b s : ℤ, 10 * (639 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (hc : ¬ (16 ∣ 640)) : ∃ a t b s : ℤ, 10 * (640 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_641 (hc : ¬ (16 ∣ 641)) : ∃ a t b s : ℤ, 10 * (641 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-48 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hc : ¬ (16 ∣ 642)) : ∃ a t b s : ℤ, 10 * (642 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (hc : ¬ (16 ∣ 643)) : ∃ a t b s : ℤ, 10 * (643 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hc : ¬ (16 ∣ 644)) : ∃ a t b s : ℤ, 10 * (644 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (hc : ¬ (16 ∣ 645)) : ∃ a t b s : ℤ, 10 * (645 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-48 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (hc : ¬ (16 ∣ 646)) : ∃ a t b s : ℤ, 10 * (646 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-37 : ℤ), (-7 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (hc : ¬ (16 ∣ 647)) : ∃ a t b s : ℤ, 10 * (647 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hc : ¬ (16 ∣ 648)) : ∃ a t b s : ℤ, 10 * (648 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (hc : ¬ (16 ∣ 649)) : ∃ a t b s : ℤ, 10 * (649 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-48 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (hc : ¬ (16 ∣ 650)) : ∃ a t b s : ℤ, 10 * (650 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (hc : ¬ (16 ∣ 651)) : ∃ a t b s : ℤ, 10 * (651 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (hc : ¬ (16 ∣ 652)) : ∃ a t b s : ℤ, 10 * (652 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-18 : ℤ), (0 : ℤ), (-70 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (hc : ¬ (16 ∣ 653)) : ∃ a t b s : ℤ, 10 * (653 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-48 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hc : ¬ (16 ∣ 654)) : ∃ a t b s : ℤ, 10 * (654 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-47 : ℤ), (-3 : ℤ), (-43 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (hc : ¬ (16 ∣ 655)) : ∃ a t b s : ℤ, 10 * (655 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (hc : ¬ (16 ∣ 656)) : ∃ a t b s : ℤ, 10 * (656 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_657 (hc : ¬ (16 ∣ 657)) : ∃ a t b s : ℤ, 10 * (657 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (hc : ¬ (16 ∣ 658)) : ∃ a t b s : ℤ, 10 * (658 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (hc : ¬ (16 ∣ 659)) : ∃ a t b s : ℤ, 10 * (659 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hc : ¬ (16 ∣ 660)) : ∃ a t b s : ℤ, 10 * (660 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (hc : ¬ (16 ∣ 661)) : ∃ a t b s : ℤ, 10 * (661 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (hc : ¬ (16 ∣ 662)) : ∃ a t b s : ℤ, 10 * (662 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (hc : ¬ (16 ∣ 663)) : ∃ a t b s : ℤ, 10 * (663 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (hc : ¬ (16 ∣ 664)) : ∃ a t b s : ℤ, 10 * (664 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-72 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (hc : ¬ (16 ∣ 665)) : ∃ a t b s : ℤ, 10 * (665 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (hc : ¬ (16 ∣ 666)) : ∃ a t b s : ℤ, 10 * (666 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (hc : ¬ (16 ∣ 667)) : ∃ a t b s : ℤ, 10 * (667 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (hc : ¬ (16 ∣ 668)) : ∃ a t b s : ℤ, 10 * (668 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-58 : ℤ), (-4 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (hc : ¬ (16 ∣ 669)) : ∃ a t b s : ℤ, 10 * (669 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (hc : ¬ (16 ∣ 670)) : ∃ a t b s : ℤ, 10 * (670 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (hc : ¬ (16 ∣ 671)) : ∃ a t b s : ℤ, 10 * (671 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (hc : ¬ (16 ∣ 672)) : ∃ a t b s : ℤ, 10 * (672 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_673 (hc : ¬ (16 ∣ 673)) : ∃ a t b s : ℤ, 10 * (673 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hc : ¬ (16 ∣ 674)) : ∃ a t b s : ℤ, 10 * (674 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (hc : ¬ (16 ∣ 675)) : ∃ a t b s : ℤ, 10 * (675 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (hc : ¬ (16 ∣ 676)) : ∃ a t b s : ℤ, 10 * (676 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (hc : ¬ (16 ∣ 677)) : ∃ a t b s : ℤ, 10 * (677 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hc : ¬ (16 ∣ 678)) : ∃ a t b s : ℤ, 10 * (678 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (hc : ¬ (16 ∣ 679)) : ∃ a t b s : ℤ, 10 * (679 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-7 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (hc : ¬ (16 ∣ 680)) : ∃ a t b s : ℤ, 10 * (680 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-48 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (hc : ¬ (16 ∣ 681)) : ∃ a t b s : ℤ, 10 * (681 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (hc : ¬ (16 ∣ 682)) : ∃ a t b s : ℤ, 10 * (682 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (hc : ¬ (16 ∣ 683)) : ∃ a t b s : ℤ, 10 * (683 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hc : ¬ (16 ∣ 684)) : ∃ a t b s : ℤ, 10 * (684 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (hc : ¬ (16 ∣ 685)) : ∃ a t b s : ℤ, 10 * (685 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (hc : ¬ (16 ∣ 686)) : ∃ a t b s : ℤ, 10 * (686 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (hc : ¬ (16 ∣ 687)) : ∃ a t b s : ℤ, 10 * (687 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (hc : ¬ (16 ∣ 688)) : ∃ a t b s : ℤ, 10 * (688 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_689 (hc : ¬ (16 ∣ 689)) : ∃ a t b s : ℤ, 10 * (689 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (hc : ¬ (16 ∣ 690)) : ∃ a t b s : ℤ, 10 * (690 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (hc : ¬ (16 ∣ 691)) : ∃ a t b s : ℤ, 10 * (691 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (hc : ¬ (16 ∣ 692)) : ∃ a t b s : ℤ, 10 * (692 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (0 : ℤ), (-50 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (hc : ¬ (16 ∣ 693)) : ∃ a t b s : ℤ, 10 * (693 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (hc : ¬ (16 ∣ 694)) : ∃ a t b s : ℤ, 10 * (694 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (hc : ¬ (16 ∣ 695)) : ∃ a t b s : ℤ, 10 * (695 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (hc : ¬ (16 ∣ 696)) : ∃ a t b s : ℤ, 10 * (696 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (hc : ¬ (16 ∣ 697)) : ∃ a t b s : ℤ, 10 * (697 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (hc : ¬ (16 ∣ 698)) : ∃ a t b s : ℤ, 10 * (698 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (hc : ¬ (16 ∣ 699)) : ∃ a t b s : ℤ, 10 * (699 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (hc : ¬ (16 ∣ 700)) : ∃ a t b s : ℤ, 10 * (700 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-2 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (hc : ¬ (16 ∣ 701)) : ∃ a t b s : ℤ, 10 * (701 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hc : ¬ (16 ∣ 702)) : ∃ a t b s : ℤ, 10 * (702 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (hc : ¬ (16 ∣ 703)) : ∃ a t b s : ℤ, 10 * (703 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (hc : ¬ (16 ∣ 704)) : ∃ a t b s : ℤ, 10 * (704 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_705 (hc : ¬ (16 ∣ 705)) : ∃ a t b s : ℤ, 10 * (705 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (hc : ¬ (16 ∣ 706)) : ∃ a t b s : ℤ, 10 * (706 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-52 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (hc : ¬ (16 ∣ 707)) : ∃ a t b s : ℤ, 10 * (707 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (hc : ¬ (16 ∣ 708)) : ∃ a t b s : ℤ, 10 * (708 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (0 : ℤ), (-50 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (hc : ¬ (16 ∣ 709)) : ∃ a t b s : ℤ, 10 * (709 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hc : ¬ (16 ∣ 710)) : ∃ a t b s : ℤ, 10 * (710 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (hc : ¬ (16 ∣ 711)) : ∃ a t b s : ℤ, 10 * (711 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (hc : ¬ (16 ∣ 712)) : ∃ a t b s : ℤ, 10 * (712 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-52 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (hc : ¬ (16 ∣ 713)) : ∃ a t b s : ℤ, 10 * (713 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (hc : ¬ (16 ∣ 714)) : ∃ a t b s : ℤ, 10 * (714 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (hc : ¬ (16 ∣ 715)) : ∃ a t b s : ℤ, 10 * (715 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (hc : ¬ (16 ∣ 716)) : ∃ a t b s : ℤ, 10 * (716 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (hc : ¬ (16 ∣ 717)) : ∃ a t b s : ℤ, 10 * (717 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (hc : ¬ (16 ∣ 718)) : ∃ a t b s : ℤ, 10 * (718 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (hc : ¬ (16 ∣ 719)) : ∃ a t b s : ℤ, 10 * (719 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hc : ¬ (16 ∣ 720)) : ∃ a t b s : ℤ, 10 * (720 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_721 (hc : ¬ (16 ∣ 721)) : ∃ a t b s : ℤ, 10 * (721 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-48 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (hc : ¬ (16 ∣ 722)) : ∃ a t b s : ℤ, 10 * (722 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (hc : ¬ (16 ∣ 723)) : ∃ a t b s : ℤ, 10 * (723 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-7 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (hc : ¬ (16 ∣ 724)) : ∃ a t b s : ℤ, 10 * (724 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-4 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (hc : ¬ (16 ∣ 725)) : ∃ a t b s : ℤ, 10 * (725 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (hc : ¬ (16 ∣ 726)) : ∃ a t b s : ℤ, 10 * (726 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (hc : ¬ (16 ∣ 727)) : ∃ a t b s : ℤ, 10 * (727 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-7 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hc : ¬ (16 ∣ 728)) : ∃ a t b s : ℤ, 10 * (728 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-68 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (hc : ¬ (16 ∣ 729)) : ∃ a t b s : ℤ, 10 * (729 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (hc : ¬ (16 ∣ 730)) : ∃ a t b s : ℤ, 10 * (730 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (hc : ¬ (16 ∣ 731)) : ∃ a t b s : ℤ, 10 * (731 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (hc : ¬ (16 ∣ 732)) : ∃ a t b s : ℤ, 10 * (732 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-6 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (hc : ¬ (16 ∣ 733)) : ∃ a t b s : ℤ, 10 * (733 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hc : ¬ (16 ∣ 734)) : ∃ a t b s : ℤ, 10 * (734 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (hc : ¬ (16 ∣ 735)) : ∃ a t b s : ℤ, 10 * (735 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (hc : ¬ (16 ∣ 736)) : ∃ a t b s : ℤ, 10 * (736 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_737 (hc : ¬ (16 ∣ 737)) : ∃ a t b s : ℤ, 10 * (737 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (hc : ¬ (16 ∣ 738)) : ∃ a t b s : ℤ, 10 * (738 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (hc : ¬ (16 ∣ 739)) : ∃ a t b s : ℤ, 10 * (739 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hc : ¬ (16 ∣ 740)) : ∃ a t b s : ℤ, 10 * (740 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-58 : ℤ), (-6 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (hc : ¬ (16 ∣ 741)) : ∃ a t b s : ℤ, 10 * (741 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (hc : ¬ (16 ∣ 742)) : ∃ a t b s : ℤ, 10 * (742 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (hc : ¬ (16 ∣ 743)) : ∃ a t b s : ℤ, 10 * (743 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hc : ¬ (16 ∣ 744)) : ∃ a t b s : ℤ, 10 * (744 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-6 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (hc : ¬ (16 ∣ 745)) : ∃ a t b s : ℤ, 10 * (745 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (hc : ¬ (16 ∣ 746)) : ∃ a t b s : ℤ, 10 * (746 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (hc : ¬ (16 ∣ 747)) : ∃ a t b s : ℤ, 10 * (747 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (hc : ¬ (16 ∣ 748)) : ∃ a t b s : ℤ, 10 * (748 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (hc : ¬ (16 ∣ 749)) : ∃ a t b s : ℤ, 10 * (749 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (hc : ¬ (16 ∣ 750)) : ∃ a t b s : ℤ, 10 * (750 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0
  exact block_726_750 n h726 hN h0

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

def H2 : Prop := ∀ n : ℕ, 750 < n → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
