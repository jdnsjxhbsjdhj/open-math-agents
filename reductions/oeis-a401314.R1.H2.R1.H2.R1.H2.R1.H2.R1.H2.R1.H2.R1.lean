import OMAReductions.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1900 (cases in [1751, 1900]). -/

namespace OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_1751 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1751) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3502 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1752 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1752) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3504 = 44926) (by decide : step^[15] 44926 = 95954)) (by decide : step^[15] 95954 = 4269)) (by decide : step^[15] 4269 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1753 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1753) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3506 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1754 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1754) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3508 = 1874) (by decide : step^[15] 1874 = 2004)) (by decide : step^[15] 2004 = 51394)) (by decide : step^[15] 51394 = 1143)) (by decide : step^[15] 1143 = 58642)) (by decide : step^[15] 58642 = 62626)) (by decide : step^[15] 62626 = 66886)) (by decide : step^[15] 66886 = 11906)) (by decide : step^[15] 11906 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1755 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1755) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3510 = 312) (by decide : step^[14] 312 = 2))⟩
private theorem exists_1756 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1756) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3512 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1757 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1757) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3514 = 314) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1758 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1758) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3516 = 22538) (by decide : step^[15] 22538 = 251)) (by decide : step^[15] 251 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1759 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1759) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3518 = 626) (by decide : step^[15] 626 = 168)) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1760 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1760) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3520 = 22570) (by decide : step^[15] 22570 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1761 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1761) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3522 = 3766) (by decide : step^[15] 3766 = 2012)) (by decide : step^[15] 2012 = 1078)) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1762 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1762) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3524 = 45178) (by decide : step^[15] 45178 = 4022)) (by decide : step^[15] 4022 = 2150)) (by decide : step^[14] 2150 = 2))⟩
private theorem exists_1763 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1763) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3526 = 322) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1764 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1764) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3528 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1765 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1765) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3530 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1766 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1766) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3532 = 3778) (by decide : step^[15] 3778 = 1010)) (by decide : step^[15] 1010 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1767 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1767) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3534 = 3776) (by decide : step^[15] 3776 = 504)) (by decide : step^[15] 504 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1768 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1768) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3536 = 1889) (by decide : step^[15] 1889 = 1010)) (by decide : step^[15] 1010 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1769 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1769) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3538 = 945) (by decide : step^[15] 945 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1770 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1770) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3540 = 3781) (by decide : step^[15] 3781 = 336)) (by decide : step^[15] 336 = 542)) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1771 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1771) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3542 = 1894) (by decide : step^[15] 1894 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1772 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1772) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3544 = 39) (by decide : step^[15] 39 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1773 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1773) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3546 = 158) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1774 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1774) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3548 = 39) (by decide : step^[15] 39 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1775 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1775) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3550 = 7586) (by decide : step^[15] 7586 = 84)) (by decide : step^[15] 84 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1776 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1776) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3552 = 1898) (by decide : step^[15] 1898 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1777 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1777) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3554 = 322) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1778 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1778) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3556 = 950) (by decide : step^[15] 950 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_1779 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1779) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3558 = 3806) (by decide : step^[15] 3806 = 8134)) (by decide : step^[15] 8134 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1780 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1780) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3560 = 3806) (by decide : step^[15] 3806 = 8134)) (by decide : step^[15] 8134 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1781 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1781) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3562 = 159) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1782 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1782) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3564 = 322) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1783 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1783) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3566 = 3814) (by decide : step^[15] 3814 = 170)) (by decide : step^[3] 170 = 2))⟩
private theorem exists_1784 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1784) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3568 = 1906) (by decide : step^[15] 1906 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_1785 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1785) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3570 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1786 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1786) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3572 = 91582) (by decide : step^[15] 91582 = 8150)) (by decide : step^[15] 8150 = 4353)) (by decide : step^[15] 4353 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1787 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1787) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3574 = 1910) (by decide : step^[15] 1910 = 170)) (by decide : step^[3] 170 = 2))⟩
private theorem exists_1788 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1788) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3576 = 159) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1789 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1789) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3578 = 7654) (by decide : step^[15] 7654 = 681)) (by decide : step^[15] 681 = 2915)) (by decide : step^[15] 2915 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1790 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1790) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3580 = 45898) (by decide : step^[15] 45898 = 4085)) (by decide : step^[15] 4085 = 52366)) (by decide : step^[15] 52366 = 27962)) (by decide : step^[15] 27962 = 1244)) (by decide : step^[15] 1244 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1791 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1791) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3582 = 15308) (by decide : step^[15] 15308 = 681)) (by decide : step^[15] 681 = 2915)) (by decide : step^[15] 2915 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1792 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1792) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3584 = 958) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1793 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1793) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3586 = 80) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1794 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1794) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3588 = 3833) (by decide : step^[15] 3833 = 341)) (by decide : step^[15] 341 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1795 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1795) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3590 = 962) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1796 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1796) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3592 = 962) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1797 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1797) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3594 = 161) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1798 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1798) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3596 = 3842) (by decide : step^[15] 3842 = 514)) (by decide : step^[15] 514 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1799 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1799) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3598 = 320) (by decide : step^[15] 320 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1800 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1800) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3600 = 1923) (by decide : step^[15] 1923 = 85)) (by decide : step^[15] 85 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1801 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1801) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3602 = 1925) (by decide : step^[15] 1925 = 1030)) (by decide : step^[15] 1030 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1802 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1802) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3604 = 3850) (by decide : step^[15] 3850 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1803 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1803) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3606 = 1930) (by decide : step^[13] 1930 = 2))⟩
private theorem exists_1804 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1804) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3608 = 1930) (by decide : step^[13] 1930 = 2))⟩
private theorem exists_1805 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1805) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3610 = 323) (by decide : step^[15] 323 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1806 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1806) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3612 = 1930) (by decide : step^[13] 1930 = 2))⟩
private theorem exists_1807 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1807) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3614 = 646) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1808 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1808) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3616 = 483) (by decide : step^[15] 483 = 258)) (by decide : step^[15] 258 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1809 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1809) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3618 = 323) (by decide : step^[15] 323 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1810 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1810) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3620 = 3867) (by decide : step^[15] 3867 = 16523)) (by decide : step^[15] 16523 = 1470)) (by decide : step^[15] 1470 = 262)) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1811 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1811) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3622 = 3874) (by decide : step^[15] 3874 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1812 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1812) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3624 = 3874) (by decide : step^[15] 3874 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1813 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1813) = 2 :=
  ⟨7, by decide⟩
private theorem exists_1814 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1814) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3628 = 969) (by decide : step^[15] 969 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1815 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1815) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3630 = 647) (by decide : step^[15] 647 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1816 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1816) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3632 = 1940) (by decide : step^[15] 1940 = 2074)) (by decide : step^[15] 2074 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1817 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1817) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3634 = 7774) (by decide : step^[15] 7774 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1818 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1818) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3636 = 3884) (by decide : step^[15] 3884 = 2075)) (by decide : step^[15] 2075 = 4434)) (by decide : step^[15] 4434 = 9476)) (by decide : step^[15] 9476 = 5062)) (by decide : step^[15] 5062 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1819 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1819) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3638 = 7775) (by decide : step^[15] 7775 = 16607)) (by decide : step^[15] 16607 = 851290)) (by decide : step^[15] 851290 = 9469)) (by decide : step^[15] 9469 = 10114)) (by decide : step^[15] 10114 = 112)) (by decide : step^[15] 112 = 2914)) (by decide : step^[15] 2914 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1820 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1820) = 2 :=
  ⟨7, by decide⟩
private theorem exists_1821 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1821) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3642 = 40) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1822 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1822) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3644 = 1946) (by decide : step^[15] 1946 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1823 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1823) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3646 = 324) (by decide : step^[15] 324 = 347)) (by decide : step^[15] 347 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1824 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1824) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3648 = 974) (by decide : step^[15] 974 = 2086)) (by decide : step^[15] 2086 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1825 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1825) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3650 = 490) (by decide : step^[13] 490 = 2))⟩
private theorem exists_1826 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1826) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3652 = 93634) (by decide : step^[15] 93634 = 99994)) (by decide : step^[15] 99994 = 741)) (by decide : step^[15] 741 = 99)) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1827 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1827) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3654 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1828 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1828) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3656 = 1954) (by decide : step^[15] 1954 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1829 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1829) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3658 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1830 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1830) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3660 = 81) (by decide : step^[14] 81 = 2))⟩
private theorem exists_1831 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1831) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3662 = 3914) (by decide : step^[15] 3914 = 174)) (by decide : step^[15] 174 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1832 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1832) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3664 = 46978) (by decide : step^[15] 46978 = 25090)) (by decide : step^[15] 25090 = 139)) (by decide : step^[15] 139 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1833 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1833) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3666 = 326) (by decide : step^[15] 326 = 2))⟩
private theorem exists_1834 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1834) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3668 = 7836) (by decide : step^[15] 7836 = 100438)) (by decide : step^[15] 100438 = 26818)) (by decide : step^[15] 26818 = 1193)) (by decide : step^[15] 1193 = 5102)) (by decide : step^[15] 5102 = 10906)) (by decide : step^[15] 10906 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1835 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1835) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3670 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1836 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1836) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3672 = 982) (by decide : step^[15] 982 = 1052)) (by decide : step^[15] 1052 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1837 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1837) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3674 = 41) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1838 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1838) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3676 = 163) (by decide : step^[15] 163 = 4210)) (by decide : step^[15] 4210 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1839 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1839) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3678 = 1966) (by decide : step^[15] 1966 = 4210)) (by decide : step^[15] 4210 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1840 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1840) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3680 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1841 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1841) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3682 = 41) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1842 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1842) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3684 = 1970) (by decide : step^[13] 1970 = 2))⟩
private theorem exists_1843 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1843) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3686 = 166) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1844 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1844) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3688 = 3941) (by decide : step^[15] 3941 = 4211)) (by decide : step^[15] 4211 = 4498)) (by decide : step^[15] 4498 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1845 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1845) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3690 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1846 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1846) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3692 = 164) (by decide : step^[15] 164 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1847 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1847) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3694 = 658) (by decide : step^[15] 658 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1848 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1848) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3696 = 3948) (by decide : step^[15] 3948 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1849 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1849) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3698 = 1978) (by decide : step^[15] 1978 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1850 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1850) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3700 = 1976) (by decide : step^[15] 1976 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1851 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1851) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3702 = 166) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1852 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1852) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3704 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1853 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1853) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3706 = 330) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1854 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1854) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3708 = 990) (by decide : step^[15] 990 = 1059)) (by decide : step^[15] 1059 = 6794)) (by decide : step^[15] 6794 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1855 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1855) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3710 = 660) (by decide : step^[15] 660 = 1412)) (by decide : step^[15] 1412 = 9058)) (by decide : step^[15] 9058 = 404)) (by decide : step^[15] 404 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1856 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1856) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3712 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1857 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1857) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3714 = 22) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1858 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1858) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3716 = 992) (by decide : step^[15] 992 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1859 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1859) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3718 = 166) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1860 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1860) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3720 = 166) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1861 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1861) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3722 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1862 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1862) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3724 = 1989) (by decide : step^[15] 1989 = 2126)) (by decide : step^[15] 2126 = 1138)) (by decide : step^[15] 1138 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1863 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1863) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3726 = 3982) (by decide : step^[15] 3982 = 88)) (by decide : step^[15] 88 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1864 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1864) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3728 = 998) (by decide : step^[15] 998 = 89)) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1865 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1865) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3730 = 332) (by decide : step^[15] 332 = 358)) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1866 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1866) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3732 = 7973) (by decide : step^[15] 7973 = 177)) (by decide : step^[15] 177 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1867 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1867) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3734 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1868 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1868) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3736 = 1997) (by decide : step^[15] 1997 = 2134)) (by decide : step^[15] 2134 = 574)) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_1869 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1869) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3738 = 334) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1870 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1870) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3740 = 47950) (by decide : step^[15] 47950 = 2133)) (by decide : step^[15] 2133 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1871 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1871) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3742 = 166) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1872 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1872) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3744 = 83) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1873 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1873) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3746 = 334) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1874 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1874) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3748 = 4004) (by decide : step^[15] 4004 = 356)) (by decide : step^[14] 356 = 2))⟩
private theorem exists_1875 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1875) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3750 = 8018) (by decide : step^[15] 8018 = 8565)) (by decide : step^[15] 8565 = 4574)) (by decide : step^[15] 4574 = 9773)) (by decide : step^[15] 9773 = 10437)) (by decide : step^[15] 10437 = 11147)) (by decide : step^[15] 11147 = 47626)) (by decide : step^[15] 47626 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1876 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1876) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3752 = 8018) (by decide : step^[15] 8018 = 8565)) (by decide : step^[15] 8565 = 4574)) (by decide : step^[15] 4574 = 9773)) (by decide : step^[15] 9773 = 10437)) (by decide : step^[15] 10437 = 11147)) (by decide : step^[15] 11147 = 47626)) (by decide : step^[15] 47626 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1877 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1877) = 2 :=
  ⟨14, by decide⟩
private theorem exists_1878 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1878) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3756 = 1006) (by decide : step^[15] 1006 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1879 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1879) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3758 = 167) (by decide : step^[15] 167 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1880 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1880) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3760 = 1004) (by decide : step^[13] 1004 = 2))⟩
private theorem exists_1881 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1881) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3762 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1882 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1882) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3764 = 4022) (by decide : step^[15] 4022 = 2150)) (by decide : step^[14] 2150 = 2))⟩
private theorem exists_1883 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1883) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3766 = 2012) (by decide : step^[15] 2012 = 1078)) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1884 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1884) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3768 = 506) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1885 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1885) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3770 = 168) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1886 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1886) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3772 = 4029) (by decide : step^[15] 4029 = 89)) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1887 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1887) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3774 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1888 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1888) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3776 = 504) (by decide : step^[15] 504 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1889 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1889) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3778 = 1010) (by decide : step^[15] 1010 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1890 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1890) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3780 = 1010) (by decide : step^[15] 1010 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1891 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1891) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3782 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1892 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1892) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3784 = 168) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1893 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1893) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3786 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1894 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1894) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3788 = 8098) (by decide : step^[15] 8098 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_1895 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1895) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3790 = 8099) (by decide : step^[15] 8099 = 8650)) (by decide : step^[15] 8650 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1896 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1896) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3792 = 506) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1897 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1897) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3794 = 84) (by decide : step^[15] 84 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1898 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1898) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3796 = 8110) (by decide : step^[15] 8110 = 8666)) (by decide : step^[15] 8666 = 386)) (by decide : step^[15] 386 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1899 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1899) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3798 = 84) (by decide : step^[15] 84 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1900 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1900) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3800 = 42) (by decide : step^[2] 42 = 2))⟩

private theorem block_1751_1775 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1775) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1751
  · exact exists_1752
  · exact exists_1753
  · exact exists_1754
  · exact exists_1755
  · exact exists_1756
  · exact exists_1757
  · exact exists_1758
  · exact exists_1759
  · exact exists_1760
  · exact exists_1761
  · exact exists_1762
  · exact exists_1763
  · exact exists_1764
  · exact exists_1765
  · exact exists_1766
  · exact exists_1767
  · exact exists_1768
  · exact exists_1769
  · exact exists_1770
  · exact exists_1771
  · exact exists_1772
  · exact exists_1773
  · exact exists_1774
  · exact exists_1775
private theorem block_1776_1800 (n : ℕ) (hlo : 1776 ≤ n) (hhi : n ≤ 1800) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1776
  · exact exists_1777
  · exact exists_1778
  · exact exists_1779
  · exact exists_1780
  · exact exists_1781
  · exact exists_1782
  · exact exists_1783
  · exact exists_1784
  · exact exists_1785
  · exact exists_1786
  · exact exists_1787
  · exact exists_1788
  · exact exists_1789
  · exact exists_1790
  · exact exists_1791
  · exact exists_1792
  · exact exists_1793
  · exact exists_1794
  · exact exists_1795
  · exact exists_1796
  · exact exists_1797
  · exact exists_1798
  · exact exists_1799
  · exact exists_1800
private theorem block_1801_1825 (n : ℕ) (hlo : 1801 ≤ n) (hhi : n ≤ 1825) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1801
  · exact exists_1802
  · exact exists_1803
  · exact exists_1804
  · exact exists_1805
  · exact exists_1806
  · exact exists_1807
  · exact exists_1808
  · exact exists_1809
  · exact exists_1810
  · exact exists_1811
  · exact exists_1812
  · exact exists_1813
  · exact exists_1814
  · exact exists_1815
  · exact exists_1816
  · exact exists_1817
  · exact exists_1818
  · exact exists_1819
  · exact exists_1820
  · exact exists_1821
  · exact exists_1822
  · exact exists_1823
  · exact exists_1824
  · exact exists_1825
private theorem block_1826_1850 (n : ℕ) (hlo : 1826 ≤ n) (hhi : n ≤ 1850) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1826
  · exact exists_1827
  · exact exists_1828
  · exact exists_1829
  · exact exists_1830
  · exact exists_1831
  · exact exists_1832
  · exact exists_1833
  · exact exists_1834
  · exact exists_1835
  · exact exists_1836
  · exact exists_1837
  · exact exists_1838
  · exact exists_1839
  · exact exists_1840
  · exact exists_1841
  · exact exists_1842
  · exact exists_1843
  · exact exists_1844
  · exact exists_1845
  · exact exists_1846
  · exact exists_1847
  · exact exists_1848
  · exact exists_1849
  · exact exists_1850
private theorem block_1851_1875 (n : ℕ) (hlo : 1851 ≤ n) (hhi : n ≤ 1875) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1851
  · exact exists_1852
  · exact exists_1853
  · exact exists_1854
  · exact exists_1855
  · exact exists_1856
  · exact exists_1857
  · exact exists_1858
  · exact exists_1859
  · exact exists_1860
  · exact exists_1861
  · exact exists_1862
  · exact exists_1863
  · exact exists_1864
  · exact exists_1865
  · exact exists_1866
  · exact exists_1867
  · exact exists_1868
  · exact exists_1869
  · exact exists_1870
  · exact exists_1871
  · exact exists_1872
  · exact exists_1873
  · exact exists_1874
  · exact exists_1875
private theorem block_1876_1900 (n : ℕ) (hlo : 1876 ≤ n) (hhi : n ≤ 1900) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1876
  · exact exists_1877
  · exact exists_1878
  · exact exists_1879
  · exact exists_1880
  · exact exists_1881
  · exact exists_1882
  · exact exists_1883
  · exact exists_1884
  · exact exists_1885
  · exact exists_1886
  · exact exists_1887
  · exact exists_1888
  · exact exists_1889
  · exact exists_1890
  · exact exists_1891
  · exact exists_1892
  · exact exists_1893
  · exact exists_1894
  · exact exists_1895
  · exact exists_1896
  · exact exists_1897
  · exact exists_1898
  · exact exists_1899
  · exact exists_1900

private theorem of_range (n : ℕ) (hlo : 1751 ≤ n) (hN : n ≤ 1900) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  rcases Nat.lt_or_ge n 1776 with h1776 | h1776
  · exact block_1751_1775 n hlo (Nat.lt_succ_iff.mp h1776)
  rcases Nat.lt_or_ge n 1801 with h1801 | h1801
  · exact block_1776_1800 n h1776 (Nat.lt_succ_iff.mp h1801)
  rcases Nat.lt_or_ge n 1826 with h1826 | h1826
  · exact block_1801_1825 n h1801 (Nat.lt_succ_iff.mp h1826)
  rcases Nat.lt_or_ge n 1851 with h1851 | h1851
  · exact block_1826_1850 n h1826 (Nat.lt_succ_iff.mp h1851)
  rcases Nat.lt_or_ge n 1876 with h1876 | h1876
  · exact block_1851_1875 n h1851 (Nat.lt_succ_iff.mp h1876)
  exact block_1876_1900 n h1876 hN

def H1 : Prop := ∀ n : ℕ, 1750 < n → n ≤ 1900 → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

def H2 : Prop := ∀ n : ℕ, 1900 < n → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1751 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1900
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
