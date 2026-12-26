import OMAReductions.R_oeis_a291624_R1_H2_R1_H2_R1_H1_R1

/-!
Prove `OMA.R_oeis_a291624_R1_H2_R1_H2_R1_H1_R1.H1`:
for every `656 < n ≤ 956` with `Even n`, `¬ 4 ∣ n`, and not of the form `c + w^2`
for `c ∈ EXC`, there exist `x, y, z, w` with `x^2 + y^2 + z^2 + w^2 = n` and
`t - 2, t, t + 4` all prime where `t = x + 2y + 5z`.
Of the 75 values with `n % 4 = 2` in `(656, 956]`, 59 are excluded as `c + w^2`,
and the remaining 16 have explicit witnesses with `t ≤ 109`.
-/

namespace OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1

private def excC : List ℕ :=
  [2, 5, 6, 10, 13, 14, 17, 21, 22, 25, 26, 33, 34, 37, 38, 41, 42, 49, 50, 53, 54, 58, 62, 65]

private def excWitness (n : ℕ) : ℕ × ℕ :=
  match n with
  | 658 => (33, 25)
  | 662 => (37, 25)
  | 666 => (41, 25)
  | 674 => (49, 25)
  | 678 => (2, 26)
  | 682 => (6, 26)
  | 686 => (10, 26)
  | 690 => (14, 26)
  | 698 => (22, 26)
  | 702 => (26, 26)
  | 710 => (34, 26)
  | 714 => (38, 26)
  | 718 => (42, 26)
  | 726 => (50, 26)
  | 730 => (54, 26)
  | 734 => (5, 27)
  | 738 => (62, 26)
  | 742 => (13, 27)
  | 746 => (17, 27)
  | 750 => (21, 27)
  | 754 => (25, 27)
  | 762 => (33, 27)
  | 766 => (37, 27)
  | 770 => (41, 27)
  | 778 => (49, 27)
  | 782 => (53, 27)
  | 786 => (2, 28)
  | 790 => (6, 28)
  | 794 => (10, 28)
  | 798 => (14, 28)
  | 806 => (22, 28)
  | 810 => (26, 28)
  | 818 => (34, 28)
  | 822 => (38, 28)
  | 826 => (42, 28)
  | 834 => (50, 28)
  | 838 => (54, 28)
  | 842 => (58, 28)
  | 846 => (5, 29)
  | 854 => (13, 29)
  | 858 => (17, 29)
  | 862 => (21, 29)
  | 866 => (25, 29)
  | 874 => (33, 29)
  | 878 => (37, 29)
  | 882 => (41, 29)
  | 890 => (49, 29)
  | 894 => (53, 29)
  | 902 => (2, 30)
  | 906 => (6, 30)
  | 910 => (10, 30)
  | 914 => (14, 30)
  | 922 => (22, 30)
  | 926 => (26, 30)
  | 934 => (34, 30)
  | 938 => (38, 30)
  | 942 => (42, 30)
  | 950 => (50, 30)
  | 954 => (54, 30)
  | _ => (0, 0)

private def isExcCheck (n : ℕ) : Bool :=
  let (c, w) := excWitness n
  (c ∈ excC) && (c + w * w == n)

private lemma exc_of_isExcCheck {n : ℕ} (h : isExcCheck n = true) :
    ∃ c ∈ ({2, 5, 6, 10, 13, 14, 17, 21, 22, 25, 26, 33, 34, 37, 38, 41, 42, 49, 50, 53, 54, 58, 62, 65} : Finset ℕ),
      ∃ w : ℕ, n = c + w ^ 2 := by
  unfold isExcCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hc, heq⟩ := h
  refine ⟨(excWitness n).1, ?_, (excWitness n).2, ?_⟩
  · simp only [excC, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hc
  · nlinarith

private def isPrimeLe113 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7].all fun q => if q * q ≤ n then n % q != 0 else true

private lemma prime_of_isPrimeLe113 {n : ℕ} (hle : n ≤ 113) (h : isPrimeLe113 n = true) :
    n.Prime := by
  unfold isPrimeLe113 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hge2, hdiv⟩
  by_contra hnp
  have hmin : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hlt11 : n.minFac < 11 := by nlinarith
  have hmem : n.minFac ∈ ([2, 3, 5, 7] : List ℕ) := by
    have hp := hmin
    have hge := hmin.two_le
    interval_cases hq : n.minFac
    · simp
    · simp
    · exact absurd hp (by norm_num)
    · simp
    · exact absurd hp (by norm_num)
    · simp
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
  have hnd := hdiv n.minFac hmem
  simp only [hsq, ↓reduceIte, bne_iff_ne, ne_eq] at hnd
  exact hnd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def witness (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match n with
  | 670 => (0, 2, 21, 15)
  | 694 => (0, 9, 17, 18)
  | 706 => (0, 24, 11, 3)
  | 722 => (0, 12, 17, 17)
  | 758 => (1, 9, 0, 26)
  | 774 => (0, 22, 13, 11)
  | 802 => (1, 1, 20, 20)
  | 814 => (1, 11, 4, 26)
  | 830 => (0, 14, 3, 25)
  | 850 => (0, 27, 11, 0)
  | 870 => (2, 21, 13, 16)
  | 886 => (0, 2, 21, 21)
  | 898 => (1, 26, 10, 11)
  | 918 => (2, 28, 9, 7)
  | 930 => (0, 19, 13, 20)
  | 946 => (0, 9, 17, 24)
  | _ => (0, 0, 0, 0)

private def checkOne (n : ℕ) : Bool :=
  isExcCheck n ||
  let (x, y, z, w) := witness n
  let t := x + 2 * y + 5 * z
  (x * x + y * y + z * z + w * w == n) &&
  (t ≤ 109) && (2 ≤ t) &&
  isPrimeLe113 t && isPrimeLe113 (t - 2) && isPrimeLe113 (t + 4)

private lemma check_all : (List.range 75).all (fun k => checkOne (658 + 4 * k)) = true := by
  decide

end OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a291624_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi h4 hev hexc
  have hmod : n % 4 = 2 := by
    obtain ⟨m, hm⟩ := hev
    omega
  have hk_lt : (n - 658) / 4 < 75 := by omega
  have hnk : n = 658 + 4 * ((n - 658) / 4) := by omega
  have hchk := List.all_eq_true.mp OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1.check_all
    ((n - 658) / 4) (List.mem_range.mpr hk_lt)
  rw [← hnk] at hchk
  unfold OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1.checkOne at hchk
  rw [Bool.or_eq_true] at hchk
  rcases hchk with he | hw
  · exact (hexc (OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1.exc_of_isExcCheck he)).elim
  · dsimp only at hw
    set x := (OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1.witness n).1
    set y := (OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1.witness n).2.1
    set z := (OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1.witness n).2.2.1
    set w := (OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1.witness n).2.2.2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨⟨⟨⟨hsum, ht109⟩, ht2⟩, hpt⟩, hptm⟩, hptp⟩
    refine ⟨x, y, z, w, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · exact OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1.prime_of_isPrimeLe113 (by omega) hpt
    · exact OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1.prime_of_isPrimeLe113 (by omega) hptm
    · exact OMA_a291624_R1_H2_R1_H2_R1_H1_R1_H1.prime_of_isPrimeLe113 (by omega) hptp
