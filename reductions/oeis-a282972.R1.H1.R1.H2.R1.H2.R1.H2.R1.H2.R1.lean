import OMAReductions.R_oeis_a282972_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282972.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a282972_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 (hc : ¬16 ∣ 601) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=601 :=
  by exact ⟨2, by decide, 0, 6, 23, by norm_num⟩
private theorem exists_602 (hc : ¬16 ∣ 602) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=602 :=
  by exact ⟨2, by decide, 3, 11, 6, by norm_num⟩
private theorem exists_603 (hc : ¬16 ∣ 603) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=603 :=
  by exact ⟨2, by decide, 0, 9, 21, by norm_num⟩
private theorem exists_604 (hc : ¬16 ∣ 604) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=604 :=
  by exact ⟨2, by decide, 1, 10, 20, by norm_num⟩
private theorem exists_605 (hc : ¬16 ∣ 605) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=605 :=
  by exact ⟨2, by decide, 1, 6, 23, by norm_num⟩
private theorem exists_606 (hc : ¬16 ∣ 606) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=606 :=
  by exact ⟨5, by decide, 0, 7, 19, by norm_num⟩
private theorem exists_607 (hc : ¬16 ∣ 607) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=607 :=
  by exact ⟨2, by decide, 1, 9, 21, by norm_num⟩
private theorem exists_608 (hc : ¬16 ∣ 608) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=608 :=
  absurd hc (by decide)
private theorem exists_609 (hc : ¬16 ∣ 609) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=609 :=
  by exact ⟨5, by decide, 0, 4, 23, by norm_num⟩
private theorem exists_610 (hc : ¬16 ∣ 610) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=610 :=
  by exact ⟨5, by decide, 1, 7, 19, by norm_num⟩
private theorem exists_611 (hc : ¬16 ∣ 611) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=611 :=
  by exact ⟨2, by decide, 2, 3, 23, by norm_num⟩
private theorem exists_612 (hc : ¬16 ∣ 612) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=612 :=
  by exact ⟨2, by decide, 0, 8, 22, by norm_num⟩
private theorem exists_613 (hc : ¬16 ∣ 613) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=613 :=
  by exact ⟨2, by decide, 3, 0, 17, by norm_num⟩
private theorem exists_614 (hc : ¬16 ∣ 614) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=614 :=
  by exact ⟨2, by decide, 0, 17, 6, by norm_num⟩
private theorem exists_615 (hc : ¬16 ∣ 615) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=615 :=
  by exact ⟨2, by decide, 3, 1, 17, by norm_num⟩
private theorem exists_616 (hc : ¬16 ∣ 616) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=616 :=
  by exact ⟨2, by decide, 1, 8, 22, by norm_num⟩
private theorem exists_617 (hc : ¬16 ∣ 617) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=617 :=
  by exact ⟨2, by decide, 0, 14, 15, by norm_num⟩
private theorem exists_618 (hc : ¬16 ∣ 618) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=618 :=
  by exact ⟨2, by decide, 1, 17, 6, by norm_num⟩
private theorem exists_619 (hc : ¬16 ∣ 619) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=619 :=
  by exact ⟨2, by decide, 0, 15, 13, by norm_num⟩
private theorem exists_620 (hc : ¬16 ∣ 620) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=620 :=
  by exact ⟨2, by decide, 2, 6, 22, by norm_num⟩
private theorem exists_621 (hc : ¬16 ∣ 621) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=621 :=
  by exact ⟨2, by decide, 1, 14, 15, by norm_num⟩
private theorem exists_622 (hc : ¬16 ∣ 622) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=622 :=
  by exact ⟨13, by decide, 2, 3, 21, by norm_num⟩
private theorem exists_623 (hc : ¬16 ∣ 623) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=623 :=
  by exact ⟨2, by decide, 1, 15, 13, by norm_num⟩
private theorem exists_624 (hc : ¬16 ∣ 624) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=624 :=
  absurd hc (by decide)
private theorem exists_625 (hc : ¬16 ∣ 625) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=625 :=
  by exact ⟨2, by decide, 0, 0, 25, by norm_num⟩
private theorem exists_626 (hc : ¬16 ∣ 626) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=626 :=
  by exact ⟨2, by decide, 0, 5, 24, by norm_num⟩
private theorem exists_627 (hc : ¬16 ∣ 627) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=627 :=
  by exact ⟨2, by decide, 0, 1, 25, by norm_num⟩
private theorem exists_628 (hc : ¬16 ∣ 628) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=628 :=
  by exact ⟨2, by decide, 3, 12, 4, by norm_num⟩
private theorem exists_629 (hc : ¬16 ∣ 629) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=629 :=
  by exact ⟨2, by decide, 1, 0, 25, by norm_num⟩
private theorem exists_630 (hc : ¬16 ∣ 630) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=630 :=
  by exact ⟨2, by decide, 1, 5, 24, by norm_num⟩
private theorem exists_631 (hc : ¬16 ∣ 631) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=631 :=
  by exact ⟨2, by decide, 1, 1, 25, by norm_num⟩
private theorem exists_632 (hc : ¬16 ∣ 632) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=632 :=
  by exact ⟨13, by decide, 1, 2, 24, by norm_num⟩
private theorem exists_633 (hc : ¬16 ∣ 633) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=633 :=
  by exact ⟨2, by decide, 0, 2, 25, by norm_num⟩
private theorem exists_634 (hc : ¬16 ∣ 634) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=634 :=
  by exact ⟨5, by decide, 1, 1, 25, by norm_num⟩
private theorem exists_635 (hc : ¬16 ∣ 635) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=635 :=
  by exact ⟨2, by decide, 2, 15, 11, by norm_num⟩
private theorem exists_636 (hc : ¬16 ∣ 636) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=636 :=
  by exact ⟨74, by decide, 3, 2, 4, by norm_num⟩
private theorem exists_637 (hc : ¬16 ∣ 637) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=637 :=
  by exact ⟨2, by decide, 1, 2, 25, by norm_num⟩
private theorem exists_638 (hc : ¬16 ∣ 638) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=638 :=
  by exact ⟨5, by decide, 2, 3, 23, by norm_num⟩
private theorem exists_639 (hc : ¬16 ∣ 639) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=639 :=
  by exact ⟨10, by decide, 1, 1, 25, by norm_num⟩
private theorem exists_640 (hc : ¬16 ∣ 640) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=640 :=
  absurd hc (by decide)
private theorem exists_641 (hc : ¬16 ∣ 641) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=641 :=
  by exact ⟨2, by decide, 0, 10, 21, by norm_num⟩
private theorem exists_642 (hc : ¬16 ∣ 642) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=642 :=
  by exact ⟨2, by decide, 0, 11, 20, by norm_num⟩
private theorem exists_643 (hc : ¬16 ∣ 643) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=643 :=
  by exact ⟨2, by decide, 0, 3, 25, by norm_num⟩
private theorem exists_644 (hc : ¬16 ∣ 644) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=644 :=
  by exact ⟨5, by decide, 0, 8, 18, by norm_num⟩
private theorem exists_645 (hc : ¬16 ∣ 645) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=645 :=
  by exact ⟨2, by decide, 1, 10, 21, by norm_num⟩
private theorem exists_646 (hc : ¬16 ∣ 646) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=646 :=
  by exact ⟨2, by decide, 0, 9, 22, by norm_num⟩
private theorem exists_647 (hc : ¬16 ∣ 647) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=647 :=
  by exact ⟨2, by decide, 1, 3, 25, by norm_num⟩
private theorem exists_648 (hc : ¬16 ∣ 648) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=648 :=
  by exact ⟨2, by decide, 0, 6, 24, by norm_num⟩
private theorem exists_649 (hc : ¬16 ∣ 649) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=649 :=
  by exact ⟨2, by decide, 0, 12, 19, by norm_num⟩
private theorem exists_650 (hc : ¬16 ∣ 650) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=650 :=
  by exact ⟨2, by decide, 1, 9, 22, by norm_num⟩
private theorem exists_651 (hc : ¬16 ∣ 651) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=651 :=
  by exact ⟨2, by decide, 2, 17, 3, by norm_num⟩
private theorem exists_652 (hc : ¬16 ∣ 652) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=652 :=
  by exact ⟨2, by decide, 0, 18, 2, by norm_num⟩
private theorem exists_653 (hc : ¬16 ∣ 653) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=653 :=
  by exact ⟨2, by decide, 1, 12, 19, by norm_num⟩
private theorem exists_654 (hc : ¬16 ∣ 654) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=654 :=
  by exact ⟨5, by decide, 0, 5, 23, by norm_num⟩
private theorem exists_655 (hc : ¬16 ∣ 655) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=655 :=
  by exact ⟨2, by decide, 3, 9, 13, by norm_num⟩
private theorem exists_656 (hc : ¬16 ∣ 656) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=656 :=
  absurd hc (by decide)
private theorem exists_657 (hc : ¬16 ∣ 657) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=657 :=
  by exact ⟨2, by decide, 0, 4, 25, by norm_num⟩
private theorem exists_658 (hc : ¬16 ∣ 658) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=658 :=
  by exact ⟨2, by decide, 2, 3, 24, by norm_num⟩
private theorem exists_659 (hc : ¬16 ∣ 659) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=659 :=
  by exact ⟨2, by decide, 0, 17, 9, by norm_num⟩
private theorem exists_660 (hc : ¬16 ∣ 660) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=660 :=
  by exact ⟨2, by decide, 1, 16, 12, by norm_num⟩
private theorem exists_661 (hc : ¬16 ∣ 661) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=661 :=
  by exact ⟨2, by decide, 1, 4, 25, by norm_num⟩
private theorem exists_662 (hc : ¬16 ∣ 662) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=662 :=
  by exact ⟨2, by decide, 0, 13, 18, by norm_num⟩
private theorem exists_663 (hc : ¬16 ∣ 663) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=663 :=
  by exact ⟨2, by decide, 1, 17, 9, by norm_num⟩
private theorem exists_664 (hc : ¬16 ∣ 664) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=664 :=
  by exact ⟨2, by decide, 0, 18, 4, by norm_num⟩
private theorem exists_665 (hc : ¬16 ∣ 665) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=665 :=
  by exact ⟨2, by decide, 2, 6, 23, by norm_num⟩
private theorem exists_666 (hc : ¬16 ∣ 666) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=666 :=
  by exact ⟨2, by decide, 1, 13, 18, by norm_num⟩
private theorem exists_667 (hc : ¬16 ∣ 667) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=667 :=
  by exact ⟨2, by decide, 2, 9, 21, by norm_num⟩
private theorem exists_668 (hc : ¬16 ∣ 668) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=668 :=
  by exact ⟨2, by decide, 1, 18, 4, by norm_num⟩
private theorem exists_669 (hc : ¬16 ∣ 669) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=669 :=
  by exact ⟨5, by decide, 0, 10, 13, by norm_num⟩
private theorem exists_670 (hc : ¬16 ∣ 670) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=670 :=
  by exact ⟨5, by decide, 0, 3, 25, by norm_num⟩
private theorem exists_671 (hc : ¬16 ∣ 671) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=671 :=
  by exact ⟨2, by decide, 3, 13, 3, by norm_num⟩
private theorem exists_672 (hc : ¬16 ∣ 672) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=672 :=
  absurd hc (by decide)
private theorem exists_673 (hc : ¬16 ∣ 673) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=673 :=
  by exact ⟨2, by decide, 0, 18, 5, by norm_num⟩
private theorem exists_674 (hc : ¬16 ∣ 674) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=674 :=
  by exact ⟨2, by decide, 0, 7, 24, by norm_num⟩
private theorem exists_675 (hc : ¬16 ∣ 675) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=675 :=
  by exact ⟨2, by decide, 0, 5, 25, by norm_num⟩
private theorem exists_676 (hc : ¬16 ∣ 676) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=676 :=
  by exact ⟨2, by decide, 0, 0, 26, by norm_num⟩
private theorem exists_677 (hc : ¬16 ∣ 677) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=677 :=
  by exact ⟨2, by decide, 1, 18, 5, by norm_num⟩
private theorem exists_678 (hc : ¬16 ∣ 678) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=678 :=
  by exact ⟨2, by decide, 0, 1, 26, by norm_num⟩
private theorem exists_679 (hc : ¬16 ∣ 679) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=679 :=
  by exact ⟨2, by decide, 1, 5, 25, by norm_num⟩
private theorem exists_680 (hc : ¬16 ∣ 680) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=680 :=
  by exact ⟨2, by decide, 1, 0, 26, by norm_num⟩
private theorem exists_681 (hc : ¬16 ∣ 681) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=681 :=
  by exact ⟨2, by decide, 0, 14, 17, by norm_num⟩
private theorem exists_682 (hc : ¬16 ∣ 682) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=682 :=
  by exact ⟨2, by decide, 1, 1, 26, by norm_num⟩
private theorem exists_683 (hc : ¬16 ∣ 683) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=683 :=
  by exact ⟨2, by decide, 0, 11, 21, by norm_num⟩
private theorem exists_684 (hc : ¬16 ∣ 684) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=684 :=
  by exact ⟨2, by decide, 0, 2, 26, by norm_num⟩
private theorem exists_685 (hc : ¬16 ∣ 685) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=685 :=
  by exact ⟨2, by decide, 1, 14, 17, by norm_num⟩
private theorem exists_686 (hc : ¬16 ∣ 686) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=686 :=
  by exact ⟨5, by decide, 0, 7, 21, by norm_num⟩
private theorem exists_687 (hc : ¬16 ∣ 687) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=687 :=
  by exact ⟨2, by decide, 1, 11, 21, by norm_num⟩
private theorem exists_688 (hc : ¬16 ∣ 688) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=688 :=
  absurd hc (by decide)
private theorem exists_689 (hc : ¬16 ∣ 689) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=689 :=
  by exact ⟨2, by decide, 2, 0, 25, by norm_num⟩
private theorem exists_690 (hc : ¬16 ∣ 690) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=690 :=
  by exact ⟨2, by decide, 2, 5, 24, by norm_num⟩
private theorem exists_691 (hc : ¬16 ∣ 691) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=691 :=
  by exact ⟨2, by decide, 0, 9, 23, by norm_num⟩
private theorem exists_692 (hc : ¬16 ∣ 692) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=692 :=
  by exact ⟨2, by decide, 1, 12, 20, by norm_num⟩
private theorem exists_693 (hc : ¬16 ∣ 693) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=693 :=
  by exact ⟨2, by decide, 3, 2, 19, by norm_num⟩
private theorem exists_694 (hc : ¬16 ∣ 694) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=694 :=
  by exact ⟨2, by decide, 0, 3, 26, by norm_num⟩
private theorem exists_695 (hc : ¬16 ∣ 695) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=695 :=
  by exact ⟨2, by decide, 1, 9, 23, by norm_num⟩
private theorem exists_696 (hc : ¬16 ∣ 696) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=696 :=
  by exact ⟨5, by decide, 0, 2, 26, by norm_num⟩
private theorem exists_697 (hc : ¬16 ∣ 697) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=697 :=
  by exact ⟨2, by decide, 0, 6, 25, by norm_num⟩
private theorem exists_698 (hc : ¬16 ∣ 698) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=698 :=
  by exact ⟨2, by decide, 1, 3, 26, by norm_num⟩
private theorem exists_699 (hc : ¬16 ∣ 699) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=699 :=
  by exact ⟨2, by decide, 0, 13, 19, by norm_num⟩
private theorem exists_700 (hc : ¬16 ∣ 700) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=700 :=
  by exact ⟨5, by decide, 1, 2, 26, by norm_num⟩
private theorem exists_701 (hc : ¬16 ∣ 701) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=701 :=
  by exact ⟨2, by decide, 1, 6, 25, by norm_num⟩
private theorem exists_702 (hc : ¬16 ∣ 702) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=702 :=
  by exact ⟨13, by decide, 2, 1, 25, by norm_num⟩
private theorem exists_703 (hc : ¬16 ∣ 703) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=703 :=
  by exact ⟨2, by decide, 1, 13, 19, by norm_num⟩
private theorem exists_704 (hc : ¬16 ∣ 704) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=704 :=
  absurd hc (by decide)
private theorem exists_705 (hc : ¬16 ∣ 705) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=705 :=
  by exact ⟨2, by decide, 2, 10, 21, by norm_num⟩
private theorem exists_706 (hc : ¬16 ∣ 706) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=706 :=
  by exact ⟨2, by decide, 0, 15, 16, by norm_num⟩
private theorem exists_707 (hc : ¬16 ∣ 707) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=707 :=
  by exact ⟨2, by decide, 2, 3, 25, by norm_num⟩
private theorem exists_708 (hc : ¬16 ∣ 708) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=708 :=
  by exact ⟨2, by decide, 0, 4, 26, by norm_num⟩
private theorem exists_709 (hc : ¬16 ∣ 709) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=709 :=
  by exact ⟨5, by decide, 0, 6, 23, by norm_num⟩
private theorem exists_710 (hc : ¬16 ∣ 710) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=710 :=
  by exact ⟨2, by decide, 1, 15, 16, by norm_num⟩
private theorem exists_711 (hc : ¬16 ∣ 711) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=711 :=
  by exact ⟨2, by decide, 3, 7, 17, by norm_num⟩
private theorem exists_712 (hc : ¬16 ∣ 712) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=712 :=
  by exact ⟨2, by decide, 0, 18, 8, by norm_num⟩
private theorem exists_713 (hc : ¬16 ∣ 713) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=713 :=
  by exact ⟨2, by decide, 2, 12, 19, by norm_num⟩
private theorem exists_714 (hc : ¬16 ∣ 714) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=714 :=
  by exact ⟨10, by decide, 2, 5, 20, by norm_num⟩
private theorem exists_715 (hc : ¬16 ∣ 715) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=715 :=
  by exact ⟨10, by decide, 0, 3, 25, by norm_num⟩
private theorem exists_716 (hc : ¬16 ∣ 716) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=716 :=
  by exact ⟨2, by decide, 0, 14, 18, by norm_num⟩
private theorem exists_717 (hc : ¬16 ∣ 717) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=717 :=
  by exact ⟨2, by decide, 3, 4, 19, by norm_num⟩
private theorem exists_718 (hc : ¬16 ∣ 718) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=718 :=
  by exact ⟨5, by decide, 2, 5, 23, by norm_num⟩
private theorem exists_719 (hc : ¬16 ∣ 719) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=719 :=
  by exact ⟨10, by decide, 1, 3, 25, by norm_num⟩
private theorem exists_720 (hc : ¬16 ∣ 720) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=720 :=
  absurd hc (by decide)
private theorem exists_721 (hc : ¬16 ∣ 721) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=721 :=
  by exact ⟨2, by decide, 2, 4, 25, by norm_num⟩
private theorem exists_722 (hc : ¬16 ∣ 722) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=722 :=
  by exact ⟨2, by decide, 0, 17, 12, by norm_num⟩
private theorem exists_723 (hc : ¬16 ∣ 723) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=723 :=
  by exact ⟨2, by decide, 0, 7, 25, by norm_num⟩
private theorem exists_724 (hc : ¬16 ∣ 724) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=724 :=
  by exact ⟨2, by decide, 3, 0, 20, by norm_num⟩
private theorem exists_725 (hc : ¬16 ∣ 725) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=725 :=
  by exact ⟨2, by decide, 3, 14, 3, by norm_num⟩
private theorem exists_726 (hc : ¬16 ∣ 726) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=726 :=
  by exact ⟨2, by decide, 0, 5, 26, by norm_num⟩
private theorem exists_727 (hc : ¬16 ∣ 727) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=727 :=
  by exact ⟨2, by decide, 1, 7, 25, by norm_num⟩
private theorem exists_728 (hc : ¬16 ∣ 728) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=728 :=
  by exact ⟨2, by decide, 2, 18, 4, by norm_num⟩
private theorem exists_729 (hc : ¬16 ∣ 729) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=729 :=
  by exact ⟨2, by decide, 0, 0, 27, by norm_num⟩
private theorem exists_730 (hc : ¬16 ∣ 730) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=730 :=
  by exact ⟨2, by decide, 1, 5, 26, by norm_num⟩
private theorem exists_731 (hc : ¬16 ∣ 731) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=731 :=
  by exact ⟨2, by decide, 0, 1, 27, by norm_num⟩
private theorem exists_732 (hc : ¬16 ∣ 732) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=732 :=
  by exact ⟨2, by decide, 3, 2, 20, by norm_num⟩
private theorem exists_733 (hc : ¬16 ∣ 733) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=733 :=
  by exact ⟨2, by decide, 1, 0, 27, by norm_num⟩
private theorem exists_734 (hc : ¬16 ∣ 734) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=734 :=
  by exact ⟨5, by decide, 0, 1, 27, by norm_num⟩
private theorem exists_735 (hc : ¬16 ∣ 735) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=735 :=
  by exact ⟨2, by decide, 1, 1, 27, by norm_num⟩
private theorem exists_736 (hc : ¬16 ∣ 736) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=736 :=
  absurd hc (by decide)
private theorem exists_737 (hc : ¬16 ∣ 737) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=737 :=
  by exact ⟨2, by decide, 0, 2, 27, by norm_num⟩
private theorem exists_738 (hc : ¬16 ∣ 738) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=738 :=
  by exact ⟨2, by decide, 0, 9, 24, by norm_num⟩
private theorem exists_739 (hc : ¬16 ∣ 739) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=739 :=
  by exact ⟨2, by decide, 0, 15, 17, by norm_num⟩
private theorem exists_740 (hc : ¬16 ∣ 740) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=740 :=
  by exact ⟨2, by decide, 2, 0, 26, by norm_num⟩
private theorem exists_741 (hc : ¬16 ∣ 741) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=741 :=
  by exact ⟨2, by decide, 1, 2, 27, by norm_num⟩
private theorem exists_742 (hc : ¬16 ∣ 742) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=742 :=
  by exact ⟨2, by decide, 1, 9, 24, by norm_num⟩
private theorem exists_743 (hc : ¬16 ∣ 743) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=743 :=
  by exact ⟨2, by decide, 1, 15, 17, by norm_num⟩
private theorem exists_744 (hc : ¬16 ∣ 744) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=744 :=
  by exact ⟨5, by decide, 3, 2, 20, by norm_num⟩
private theorem exists_745 (hc : ¬16 ∣ 745) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=745 :=
  by exact ⟨2, by decide, 2, 14, 17, by norm_num⟩
private theorem exists_746 (hc : ¬16 ∣ 746) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=746 :=
  by exact ⟨2, by decide, 3, 7, 18, by norm_num⟩
private theorem exists_747 (hc : ¬16 ∣ 747) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=747 :=
  by exact ⟨2, by decide, 0, 3, 27, by norm_num⟩
private theorem exists_748 (hc : ¬16 ∣ 748) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=748 :=
  by exact ⟨2, by decide, 0, 6, 26, by norm_num⟩
private theorem exists_749 (hc : ¬16 ∣ 749) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=749 :=
  by exact ⟨2, by decide, 3, 10, 15, by norm_num⟩
private theorem exists_750 (hc : ¬16 ∣ 750) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=750 :=
  by exact ⟨5, by decide, 0, 5, 25, by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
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
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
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
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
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

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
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

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → ¬16 ∣ n → ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n

def H2 : Prop := ∀ n : ℕ, 750 < n → ¬16 ∣ n → ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a282972_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a282972_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
