import OMAReductions.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282585.R1.H2.R1.H2.R1.H2.R1 at n = 2600 (cases in [2451, 2600]). -/

namespace OMA.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282585

private theorem exists_2451 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2451 :=
  ⟨1, 1, 898, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2452 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2452 :=
  ⟨1, 2, 898, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2453 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2453 :=
  ⟨1, 3, 898, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2454 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2454 :=
  ⟨1, 5, 787, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 787).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2455 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2455 :=
  ⟨1, 5, 898, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2456 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2456 :=
  ⟨1, 6, 898, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2457 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2457 :=
  ⟨1, 7, 898, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2458 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2458 :=
  ⟨1, 1, 454, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 227).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2459 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2459 :=
  ⟨1, 2, 454, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 227).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2460 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2460 :=
  ⟨1, 1, 797, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2461 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2461 :=
  ⟨1, 2, 797, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2462 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2462 :=
  ⟨1, 3, 797, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2463 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2463 :=
  ⟨1, 6, 454, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 227).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2464 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2464 :=
  ⟨1, 5, 797, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2465 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2465 :=
  ⟨1, 6, 797, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2466 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2466 :=
  ⟨1, 7, 797, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2467 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2467 :=
  ⟨1, 1, 474, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2468 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2468 :=
  ⟨1, 2, 474, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2469 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2469 :=
  ⟨1, 3, 474, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2470 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2470 :=
  ⟨1, 11, 797, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2471 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2471 :=
  ⟨1, 5, 474, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2472 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2472 :=
  ⟨1, 1, 919, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2473 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2473 :=
  ⟨1, 2, 919, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2474 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2474 :=
  ⟨1, 3, 919, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2475 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2475 :=
  ⟨1, 77, 626, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2476 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2476 :=
  ⟨1, 5, 919, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2477 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2477 :=
  ⟨1, 6, 919, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2478 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2478 :=
  ⟨1, 1, 474, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2479 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2479 :=
  ⟨1, 2, 474, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2480 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2480 :=
  ⟨1, 1, 707, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2481 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2481 :=
  ⟨1, 1, 818, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2482 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2482 :=
  ⟨1, 1, 929, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2483 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2483 :=
  ⟨1, 2, 929, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2484 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2484 :=
  ⟨1, 3, 929, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2485 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2485 :=
  ⟨1, 5, 818, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2486 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2486 :=
  ⟨1, 1, 262, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2487 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2487 :=
  ⟨1, 1, 494, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2488 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2488 :=
  ⟨1, 2, 494, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2489 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2489 :=
  ⟨1, 3, 494, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2490 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2490 :=
  ⟨1, 1, 717, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2491 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2491 :=
  ⟨1, 2, 717, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2492 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2492 :=
  ⟨1, 1, 939, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2493 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2493 :=
  ⟨1, 2, 939, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2494 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2494 :=
  ⟨1, 3, 939, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2495 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2495 :=
  ⟨1, 6, 717, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2496 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2496 :=
  ⟨1, 5, 939, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2497 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2497 :=
  ⟨1, 6, 939, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2498 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2498 :=
  ⟨1, 1, 494, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2499 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2499 :=
  ⟨1, 2, 494, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2500 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2500 :=
  ⟨1, 1, 727, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 727).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2501 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2501 :=
  ⟨1, 1, 838, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2502 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2502 :=
  ⟨1, 1, 949, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2503 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2503 :=
  ⟨1, 2, 949, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2504 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2504 :=
  ⟨1, 3, 949, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2505 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2505 :=
  ⟨1, 5, 838, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2506 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2506 :=
  ⟨1, 1, 282, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2507 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2507 :=
  ⟨1, 2, 282, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2508 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2508 :=
  ⟨1, 1, 515, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 103).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2509 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2509 :=
  ⟨1, 1, 505, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2510 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2510 :=
  ⟨1, 1, 737, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 67).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2511 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2511 :=
  ⟨1, 2, 737, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 67).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2512 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2512 :=
  ⟨1, 1, 959, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2513 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2513 :=
  ⟨1, 2, 959, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2514 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2514 :=
  ⟨1, 3, 959, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2515 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2515 :=
  ⟨1, 6, 737, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 67).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2516 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2516 :=
  ⟨1, 5, 959, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2517 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2517 :=
  ⟨1, 6, 959, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2518 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2518 :=
  ⟨1, 7, 959, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2519 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2519 :=
  ⟨1, 1, 515, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 103).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2520 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2520 :=
  ⟨1, 2, 515, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 103).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2521 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2521 :=
  ⟨1, 1, 858, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2522 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2522 :=
  ⟨1, 1, 969, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2523 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2523 :=
  ⟨1, 2, 969, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2524 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2524 :=
  ⟨1, 3, 969, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2525 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2525 :=
  ⟨1, 5, 858, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2526 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2526 :=
  ⟨1, 5, 969, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2527 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2527 :=
  ⟨1, 1, 303, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2528 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2528 :=
  ⟨1, 1, 535, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 107).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2529 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2529 :=
  ⟨1, 2, 535, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 107).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2530 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2530 :=
  ⟨1, 1, 757, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2531 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2531 :=
  ⟨1, 2, 757, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2532 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2532 :=
  ⟨1, 1, 979, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2533 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2533 :=
  ⟨1, 2, 979, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2534 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2534 :=
  ⟨1, 3, 979, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2535 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2535 :=
  ⟨1, 6, 757, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2536 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2536 :=
  ⟨1, 5, 979, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2537 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2537 :=
  ⟨1, 1, 313, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 313).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2538 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2538 :=
  ⟨1, 1, 545, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 109).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2539 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2539 :=
  ⟨1, 1, 535, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 107).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2540 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2540 :=
  ⟨1, 1, 767, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 59).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2541 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2541 :=
  ⟨1, 1, 878, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2542 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2542 :=
  ⟨1, 1, 989, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2543 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2543 :=
  ⟨1, 2, 989, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2544 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2544 :=
  ⟨1, 3, 989, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2545 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2545 :=
  ⟨1, 5, 878, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2546 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2546 :=
  ⟨1, 5, 989, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2547 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2547 :=
  ⟨1, 1, 323, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2548 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2548 :=
  ⟨1, 1, 555, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2549 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2549 :=
  ⟨1, 1, 545, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 109).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2550 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2550 :=
  ⟨1, 1, 777, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2551 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2551 :=
  ⟨1, 2, 777, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2552 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2552 :=
  ⟨1, 3, 777, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2553 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2553 :=
  ⟨1, 5, 545, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 109).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2554 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2554 :=
  ⟨1, 1, 1001, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2555 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2555 :=
  ⟨1, 2, 1001, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2556 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2556 :=
  ⟨1, 3, 1001, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2557 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2557 :=
  ⟨1, 11, 323, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2558 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2558 :=
  ⟨1, 1, 565, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 113).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2559 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2559 :=
  ⟨1, 1, 555, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2560 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2560 :=
  ⟨1, 1, 787, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 787).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2561 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2561 :=
  ⟨1, 1, 898, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2562 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2562 :=
  ⟨1, 2, 898, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2563 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2563 :=
  ⟨1, 3, 898, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2564 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2564 :=
  ⟨1, 5, 787, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 787).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2565 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2565 :=
  ⟨1, 5, 898, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2566 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2566 :=
  ⟨1, 6, 898, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2567 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2567 :=
  ⟨1, 7, 898, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2568 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2568 :=
  ⟨1, 11, 565, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 113).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2569 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2569 :=
  ⟨1, 1, 565, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 113).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2570 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2570 :=
  ⟨1, 1, 797, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2571 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2571 :=
  ⟨1, 2, 797, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2572 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2572 :=
  ⟨1, 3, 797, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2573 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2573 :=
  ⟨1, 5, 565, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 113).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2574 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2574 :=
  ⟨1, 5, 797, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2575 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2575 :=
  ⟨1, 6, 797, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2576 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2576 :=
  ⟨1, 7, 797, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2577 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2577 :=
  ⟨1, 1, 353, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2578 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2578 :=
  ⟨1, 2, 353, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2579 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2579 :=
  ⟨1, 3, 353, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2580 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2580 :=
  ⟨1, 11, 797, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2581 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2581 :=
  ⟨1, 5, 353, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2582 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2582 :=
  ⟨1, 1, 919, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2583 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2583 :=
  ⟨1, 2, 919, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2584 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2584 :=
  ⟨1, 3, 919, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2585 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2585 :=
  ⟨1, 77, 505, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2586 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2586 :=
  ⟨1, 5, 919, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2587 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2587 :=
  ⟨1, 6, 919, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2588 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2588 :=
  ⟨1, 1, 595, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2589 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2589 :=
  ⟨1, 2, 595, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2590 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2590 :=
  ⟨1, 3, 595, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2591 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2591 :=
  ⟨1, 1, 818, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2592 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2592 :=
  ⟨1, 1, 929, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2593 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2593 :=
  ⟨1, 2, 929, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2594 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2594 :=
  ⟨1, 3, 929, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2595 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2595 :=
  ⟨1, 5, 818, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2596 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2596 :=
  ⟨1, 5, 929, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2597 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2597 :=
  ⟨1, 1, 373, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 373).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2598 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2598 :=
  ⟨1, 2, 373, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 373).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2599 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2599 :=
  ⟨1, 1, 595, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2600 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2600 :=
  ⟨1, 2, 595, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩

private theorem block_2451_2475 (n : ℕ) (hlo : 2451 ≤ n) (hhi : n ≤ 2475) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2451
  · exact exists_2452
  · exact exists_2453
  · exact exists_2454
  · exact exists_2455
  · exact exists_2456
  · exact exists_2457
  · exact exists_2458
  · exact exists_2459
  · exact exists_2460
  · exact exists_2461
  · exact exists_2462
  · exact exists_2463
  · exact exists_2464
  · exact exists_2465
  · exact exists_2466
  · exact exists_2467
  · exact exists_2468
  · exact exists_2469
  · exact exists_2470
  · exact exists_2471
  · exact exists_2472
  · exact exists_2473
  · exact exists_2474
  · exact exists_2475
private theorem block_2476_2500 (n : ℕ) (hlo : 2476 ≤ n) (hhi : n ≤ 2500) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2476
  · exact exists_2477
  · exact exists_2478
  · exact exists_2479
  · exact exists_2480
  · exact exists_2481
  · exact exists_2482
  · exact exists_2483
  · exact exists_2484
  · exact exists_2485
  · exact exists_2486
  · exact exists_2487
  · exact exists_2488
  · exact exists_2489
  · exact exists_2490
  · exact exists_2491
  · exact exists_2492
  · exact exists_2493
  · exact exists_2494
  · exact exists_2495
  · exact exists_2496
  · exact exists_2497
  · exact exists_2498
  · exact exists_2499
  · exact exists_2500
private theorem block_2501_2525 (n : ℕ) (hlo : 2501 ≤ n) (hhi : n ≤ 2525) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2501
  · exact exists_2502
  · exact exists_2503
  · exact exists_2504
  · exact exists_2505
  · exact exists_2506
  · exact exists_2507
  · exact exists_2508
  · exact exists_2509
  · exact exists_2510
  · exact exists_2511
  · exact exists_2512
  · exact exists_2513
  · exact exists_2514
  · exact exists_2515
  · exact exists_2516
  · exact exists_2517
  · exact exists_2518
  · exact exists_2519
  · exact exists_2520
  · exact exists_2521
  · exact exists_2522
  · exact exists_2523
  · exact exists_2524
  · exact exists_2525
private theorem block_2526_2550 (n : ℕ) (hlo : 2526 ≤ n) (hhi : n ≤ 2550) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2526
  · exact exists_2527
  · exact exists_2528
  · exact exists_2529
  · exact exists_2530
  · exact exists_2531
  · exact exists_2532
  · exact exists_2533
  · exact exists_2534
  · exact exists_2535
  · exact exists_2536
  · exact exists_2537
  · exact exists_2538
  · exact exists_2539
  · exact exists_2540
  · exact exists_2541
  · exact exists_2542
  · exact exists_2543
  · exact exists_2544
  · exact exists_2545
  · exact exists_2546
  · exact exists_2547
  · exact exists_2548
  · exact exists_2549
  · exact exists_2550
private theorem block_2551_2575 (n : ℕ) (hlo : 2551 ≤ n) (hhi : n ≤ 2575) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2551
  · exact exists_2552
  · exact exists_2553
  · exact exists_2554
  · exact exists_2555
  · exact exists_2556
  · exact exists_2557
  · exact exists_2558
  · exact exists_2559
  · exact exists_2560
  · exact exists_2561
  · exact exists_2562
  · exact exists_2563
  · exact exists_2564
  · exact exists_2565
  · exact exists_2566
  · exact exists_2567
  · exact exists_2568
  · exact exists_2569
  · exact exists_2570
  · exact exists_2571
  · exact exists_2572
  · exact exists_2573
  · exact exists_2574
  · exact exists_2575
private theorem block_2576_2600 (n : ℕ) (hlo : 2576 ≤ n) (hhi : n ≤ 2600) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2576
  · exact exists_2577
  · exact exists_2578
  · exact exists_2579
  · exact exists_2580
  · exact exists_2581
  · exact exists_2582
  · exact exists_2583
  · exact exists_2584
  · exact exists_2585
  · exact exists_2586
  · exact exists_2587
  · exact exists_2588
  · exact exists_2589
  · exact exists_2590
  · exact exists_2591
  · exact exists_2592
  · exact exists_2593
  · exact exists_2594
  · exact exists_2595
  · exact exists_2596
  · exact exists_2597
  · exact exists_2598
  · exact exists_2599
  · exact exists_2600

private theorem of_range (n : ℕ) (hlo : 2451 ≤ n) (hN : n ≤ 2600) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  rcases Nat.lt_or_ge n 2476 with h2476 | h2476
  · exact block_2451_2475 n hlo (Nat.lt_succ_iff.mp h2476)
  rcases Nat.lt_or_ge n 2501 with h2501 | h2501
  · exact block_2476_2500 n h2476 (Nat.lt_succ_iff.mp h2501)
  rcases Nat.lt_or_ge n 2526 with h2526 | h2526
  · exact block_2501_2525 n h2501 (Nat.lt_succ_iff.mp h2526)
  rcases Nat.lt_or_ge n 2551 with h2551 | h2551
  · exact block_2526_2550 n h2526 (Nat.lt_succ_iff.mp h2551)
  rcases Nat.lt_or_ge n 2576 with h2576 | h2576
  · exact block_2551_2575 n h2551 (Nat.lt_succ_iff.mp h2576)
  exact block_2576_2600 n h2576 hN

def H1 : Prop := ∀ n : ℕ, 2450 < n → n ≤ 2600 → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

def H2 : Prop := ∀ n : ℕ, 2600 < n → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1_H2_R1
