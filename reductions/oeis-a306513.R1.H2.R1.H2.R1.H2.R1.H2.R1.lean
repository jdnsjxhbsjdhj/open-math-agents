import OMAReductions.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_751 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 751 := by
  refine ⟨5, 1499, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1499)]
private theorem exists_752 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 752 := by
  refine ⟨7, 1499, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1499)]
private theorem exists_753 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 753 := by
  refine ⟨19, 1489, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1489)]
private theorem exists_754 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 754 := by
  refine ⟨11, 1499, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1499)]
private theorem exists_755 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 755 := by
  refine ⟨13, 1499, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1499)]
private theorem exists_756 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 756 := by
  refine ⟨3, 1511, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1511)]
private theorem exists_757 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 757 := by
  refine ⟨5, 1511, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1511)]
private theorem exists_758 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 758 := by
  refine ⟨7, 1511, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1511)]
private theorem exists_759 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 759 := by
  refine ⟨31, 1489, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 1489)]
private theorem exists_760 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 760 := by
  refine ⟨11, 1511, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1511)]
private theorem exists_761 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 761 := by
  refine ⟨13, 1511, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1511)]
private theorem exists_762 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 762 := by
  refine ⟨3, 1523, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1523)]
private theorem exists_763 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 763 := by
  refine ⟨5, 1523, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1523)]
private theorem exists_764 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 764 := by
  refine ⟨7, 1523, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1523)]
private theorem exists_765 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 765 := by
  refine ⟨43, 1489, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 43), Nat.totient_prime (by norm_num : Nat.Prime 1489)]
private theorem exists_766 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 766 := by
  refine ⟨3, 1531, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1531)]
private theorem exists_767 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 767 := by
  refine ⟨5, 1531, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1531)]
private theorem exists_768 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 768 := by
  refine ⟨7, 1531, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1531)]
private theorem exists_769 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 769 := by
  refine ⟨17, 1523, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1523)]
private theorem exists_770 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 770 := by
  refine ⟨11, 1531, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1531)]
private theorem exists_771 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 771 := by
  refine ⟨13, 1531, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1531)]
private theorem exists_772 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 772 := by
  refine ⟨3, 1543, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1543)]
private theorem exists_773 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 773 := by
  refine ⟨5, 1543, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1543)]
private theorem exists_774 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 774 := by
  refine ⟨7, 1543, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1543)]
private theorem exists_775 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 775 := by
  refine ⟨3, 1549, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1549)]
private theorem exists_776 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 776 := by
  refine ⟨5, 1549, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1549)]
private theorem exists_777 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 777 := by
  refine ⟨3, 1553, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1553)]
private theorem exists_778 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 778 := by
  refine ⟨5, 1553, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1553)]
private theorem exists_779 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 779 := by
  refine ⟨7, 1553, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1553)]
private theorem exists_780 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 780 := by
  refine ⟨3, 1559, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1559)]
private theorem exists_781 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 781 := by
  refine ⟨5, 1559, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1559)]
private theorem exists_782 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 782 := by
  refine ⟨7, 1559, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1559)]
private theorem exists_783 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 783 := by
  refine ⟨19, 1549, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1549)]
private theorem exists_784 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 784 := by
  refine ⟨3, 1567, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1567)]
private theorem exists_785 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 785 := by
  refine ⟨5, 1567, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1567)]
private theorem exists_786 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 786 := by
  refine ⟨3, 1571, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1571)]
private theorem exists_787 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 787 := by
  refine ⟨5, 1571, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1571)]
private theorem exists_788 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 788 := by
  refine ⟨7, 1571, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1571)]
private theorem exists_789 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 789 := by
  refine ⟨13, 1567, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1567)]
private theorem exists_790 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 790 := by
  refine ⟨3, 1579, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1579)]
private theorem exists_791 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 791 := by
  refine ⟨5, 1579, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1579)]
private theorem exists_792 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 792 := by
  refine ⟨3, 1583, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1583)]
private theorem exists_793 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 793 := by
  refine ⟨5, 1583, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1583)]
private theorem exists_794 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 794 := by
  refine ⟨7, 1583, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1583)]
private theorem exists_795 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 795 := by
  refine ⟨13, 1579, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1579)]
private theorem exists_796 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 796 := by
  refine ⟨11, 1583, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1583)]
private theorem exists_797 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 797 := by
  refine ⟨13, 1583, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1583)]
private theorem exists_798 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 798 := by
  refine ⟨19, 1579, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1579)]
private theorem exists_799 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 799 := by
  refine ⟨3, 1597, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1597)]
private theorem exists_800 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 800 := by
  refine ⟨5, 1597, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1597)]
private theorem exists_801 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 801 := by
  refine ⟨3, 1601, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1601)]
private theorem exists_802 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 802 := by
  refine ⟨5, 1601, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1601)]
private theorem exists_803 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 803 := by
  refine ⟨7, 1601, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1601)]
private theorem exists_804 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 804 := by
  refine ⟨3, 1607, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1607)]
private theorem exists_805 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 805 := by
  refine ⟨3, 1609, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1609)]
private theorem exists_806 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 806 := by
  refine ⟨5, 1609, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1609)]
private theorem exists_807 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 807 := by
  refine ⟨3, 1613, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1613)]
private theorem exists_808 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 808 := by
  refine ⟨5, 1613, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1613)]
private theorem exists_809 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 809 := by
  refine ⟨7, 1613, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1613)]
private theorem exists_810 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 810 := by
  refine ⟨3, 1619, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1619)]
private theorem exists_811 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 811 := by
  refine ⟨3, 1621, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1621)]
private theorem exists_812 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 812 := by
  refine ⟨5, 1621, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1621)]
private theorem exists_813 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 813 := by
  refine ⟨7, 1621, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1621)]
private theorem exists_814 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 814 := by
  refine ⟨3, 1627, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1627)]
private theorem exists_815 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 815 := by
  refine ⟨5, 1627, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1627)]
private theorem exists_816 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 816 := by
  refine ⟨7, 1627, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1627)]
private theorem exists_817 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 817 := by
  refine ⟨17, 1619, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1619)]
private theorem exists_818 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 818 := by
  refine ⟨11, 1627, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1627)]
private theorem exists_819 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 819 := by
  refine ⟨3, 1637, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1637)]
private theorem exists_820 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 820 := by
  refine ⟨5, 1637, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1637)]
private theorem exists_821 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 821 := by
  refine ⟨7, 1637, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1637)]
private theorem exists_822 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 822 := by
  refine ⟨19, 1627, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1627)]
private theorem exists_823 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 823 := by
  refine ⟨11, 1637, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1637)]
private theorem exists_824 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 824 := by
  refine ⟨13, 1637, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1637)]
private theorem exists_825 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 825 := by
  refine ⟨31, 1621, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 1621)]
private theorem exists_826 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 826 := by
  refine ⟨17, 1637, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1637)]
private theorem exists_827 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 827 := by
  refine ⟨19, 1637, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1637)]
private theorem exists_828 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 828 := by
  refine ⟨31, 1627, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 1627)]
private theorem exists_829 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 829 := by
  refine ⟨3, 1657, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1657)]
private theorem exists_830 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 830 := by
  refine ⟨5, 1657, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1657)]
private theorem exists_831 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 831 := by
  refine ⟨7, 1657, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1657)]
private theorem exists_832 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 832 := by
  refine ⟨3, 1663, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1663)]
private theorem exists_833 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 833 := by
  refine ⟨5, 1663, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1663)]
private theorem exists_834 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 834 := by
  refine ⟨3, 1667, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1667)]
private theorem exists_835 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 835 := by
  refine ⟨3, 1669, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1669)]
private theorem exists_836 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 836 := by
  refine ⟨5, 1669, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1669)]
private theorem exists_837 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 837 := by
  refine ⟨7, 1669, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1669)]
private theorem exists_838 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 838 := by
  refine ⟨11, 1667, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1667)]
private theorem exists_839 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 839 := by
  refine ⟨11, 1669, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1669)]
private theorem exists_840 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 840 := by
  refine ⟨13, 1669, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1669)]
private theorem exists_841 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 841 := by
  refine ⟨17, 1667, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1667)]
private theorem exists_842 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 842 := by
  refine ⟨17, 1669, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1669)]
private theorem exists_843 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 843 := by
  refine ⟨19, 1669, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1669)]
private theorem exists_844 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 844 := by
  refine ⟨23, 1667, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 1667)]
private theorem exists_845 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 845 := by
  refine ⟨23, 1669, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 1669)]
private theorem exists_846 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 846 := by
  refine ⟨31, 1663, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 1663)]
private theorem exists_847 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 847 := by
  refine ⟨3, 1693, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1693)]
private theorem exists_848 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 848 := by
  refine ⟨5, 1693, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1693)]
private theorem exists_849 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 849 := by
  refine ⟨3, 1697, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1697)]
private theorem exists_850 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 850 := by
  refine ⟨3, 1699, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1699)]
private theorem exists_851 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 851 := by
  refine ⟨5, 1699, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1699)]
private theorem exists_852 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 852 := by
  refine ⟨7, 1699, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1699)]
private theorem exists_853 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 853 := by
  refine ⟨11, 1697, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1697)]
private theorem exists_854 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 854 := by
  refine ⟨11, 1699, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1699)]
private theorem exists_855 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 855 := by
  refine ⟨3, 1709, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1709)]
private theorem exists_856 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 856 := by
  refine ⟨5, 1709, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1709)]
private theorem exists_857 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 857 := by
  refine ⟨7, 1709, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1709)]
private theorem exists_858 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 858 := by
  refine ⟨19, 1699, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1699)]
private theorem exists_859 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 859 := by
  refine ⟨11, 1709, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1709)]
private theorem exists_860 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 860 := by
  refine ⟨13, 1709, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1709)]
private theorem exists_861 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 861 := by
  refine ⟨3, 1721, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1721)]
private theorem exists_862 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 862 := by
  refine ⟨3, 1723, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1723)]
private theorem exists_863 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 863 := by
  refine ⟨5, 1723, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1723)]
private theorem exists_864 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 864 := by
  refine ⟨7, 1723, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1723)]
private theorem exists_865 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 865 := by
  refine ⟨11, 1721, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1721)]
private theorem exists_866 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 866 := by
  refine ⟨11, 1723, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1723)]
private theorem exists_867 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 867 := by
  refine ⟨3, 1733, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1733)]
private theorem exists_868 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 868 := by
  refine ⟨5, 1733, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1733)]
private theorem exists_869 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 869 := by
  refine ⟨7, 1733, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1733)]
private theorem exists_870 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 870 := by
  refine ⟨19, 1723, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1723)]
private theorem exists_871 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 871 := by
  refine ⟨3, 1741, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1741)]
private theorem exists_872 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 872 := by
  refine ⟨5, 1741, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1741)]
private theorem exists_873 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 873 := by
  refine ⟨7, 1741, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1741)]
private theorem exists_874 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 874 := by
  refine ⟨3, 1747, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1747)]
private theorem exists_875 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 875 := by
  refine ⟨5, 1747, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1747)]
private theorem exists_876 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 876 := by
  refine ⟨7, 1747, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1747)]
private theorem exists_877 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 877 := by
  refine ⟨3, 1753, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1753)]
private theorem exists_878 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 878 := by
  refine ⟨5, 1753, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1753)]
private theorem exists_879 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 879 := by
  refine ⟨7, 1753, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1753)]
private theorem exists_880 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 880 := by
  refine ⟨3, 1759, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1759)]
private theorem exists_881 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 881 := by
  refine ⟨5, 1759, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1759)]
private theorem exists_882 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 882 := by
  refine ⟨7, 1759, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1759)]
private theorem exists_883 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 883 := by
  refine ⟨47, 1721, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 47), Nat.totient_prime (by norm_num : Nat.Prime 1721)]
private theorem exists_884 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 884 := by
  refine ⟨11, 1759, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1759)]
private theorem exists_885 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 885 := by
  refine ⟨13, 1759, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1759)]
private theorem exists_886 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 886 := by
  refine ⟨41, 1733, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 41), Nat.totient_prime (by norm_num : Nat.Prime 1733)]
private theorem exists_887 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 887 := by
  refine ⟨17, 1759, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1759)]
private theorem exists_888 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 888 := by
  refine ⟨19, 1759, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1759)]
private theorem exists_889 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 889 := by
  refine ⟨3, 1777, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1777)]
private theorem exists_890 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 890 := by
  refine ⟨5, 1777, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1777)]
private theorem exists_891 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 891 := by
  refine ⟨7, 1777, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1777)]
private theorem exists_892 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 892 := by
  refine ⟨3, 1783, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1783)]
private theorem exists_893 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 893 := by
  refine ⟨5, 1783, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1783)]
private theorem exists_894 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 894 := by
  refine ⟨3, 1787, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1787)]
private theorem exists_895 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 895 := by
  refine ⟨3, 1789, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1789)]
private theorem exists_896 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 896 := by
  refine ⟨5, 1789, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1789)]
private theorem exists_897 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 897 := by
  refine ⟨7, 1789, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1789)]
private theorem exists_898 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 898 := by
  refine ⟨11, 1787, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1787)]
private theorem exists_899 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 899 := by
  refine ⟨11, 1789, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1789)]
private theorem exists_900 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 900 := by
  refine ⟨13, 1789, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1789)]

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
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
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776)
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801)
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826)
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851)
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876)
  exact block_876_900 n h876 hN

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

def H2 : Prop := ∀ n : ℕ, 900 < n → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1
