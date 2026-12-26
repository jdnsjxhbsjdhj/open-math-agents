import OMAReductions.R_oeis_a282585_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282585.R1.H2.R1.H2.R1 at n = 2450 (cases in [2301, 2450]). -/

namespace OMA.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282585

private theorem exists_2301 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2301 :=
  ⟨1, 1, 77, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2302 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2302 :=
  ⟨1, 2, 77, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2303 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2303 :=
  ⟨1, 3, 77, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2304 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2304 :=
  ⟨1, 77, 565, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 113).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2305 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2305 :=
  ⟨1, 5, 77, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2306 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2306 :=
  ⟨1, 1, 313, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 313).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2307 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2307 :=
  ⟨1, 1, 303, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2308 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2308 :=
  ⟨1, 1, 535, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 107).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2309 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2309 :=
  ⟨1, 1, 646, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2310 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2310 :=
  ⟨1, 1, 757, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2311 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2311 :=
  ⟨1, 2, 757, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2312 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2312 :=
  ⟨1, 3, 757, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2313 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2313 :=
  ⟨1, 5, 646, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2314 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2314 :=
  ⟨1, 5, 757, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2315 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2315 :=
  ⟨1, 6, 757, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2316 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2316 :=
  ⟨1, 1, 323, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2317 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2317 :=
  ⟨1, 1, 313, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 313).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2318 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2318 :=
  ⟨1, 1, 545, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 109).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2319 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2319 :=
  ⟨1, 2, 545, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 109).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2320 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2320 :=
  ⟨1, 1, 767, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 59).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2321 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2321 :=
  ⟨1, 1, 878, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2322 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2322 :=
  ⟨1, 2, 878, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2323 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2323 :=
  ⟨1, 3, 878, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2324 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2324 :=
  ⟨1, 5, 767, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 59).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2325 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2325 :=
  ⟨1, 1, 101, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2326 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2326 :=
  ⟨1, 2, 101, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 101).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2327 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2327 :=
  ⟨1, 1, 323, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2328 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2328 :=
  ⟨1, 1, 555, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2329 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2329 :=
  ⟨1, 2, 555, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2330 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2330 :=
  ⟨1, 1, 777, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2331 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2331 :=
  ⟨1, 2, 777, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2332 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2332 :=
  ⟨1, 3, 777, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2333 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2333 :=
  ⟨1, 6, 555, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2334 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2334 :=
  ⟨1, 1, 1111, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2335 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2335 :=
  ⟨1, 1, 111, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2336 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2336 :=
  ⟨1, 2, 111, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2337 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2337 :=
  ⟨1, 3, 111, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2338 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2338 :=
  ⟨1, 1, 565, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 113).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2339 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2339 :=
  ⟨1, 2, 565, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 113).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2340 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2340 :=
  ⟨1, 1, 787, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 787).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2341 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2341 :=
  ⟨1, 1, 898, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2342 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2342 :=
  ⟨1, 2, 898, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2343 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2343 :=
  ⟨1, 3, 898, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2344 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2344 :=
  ⟨1, 5, 787, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 787).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2345 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2345 :=
  ⟨1, 5, 898, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 449).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2346 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2346 :=
  ⟨1, 1, 353, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2347 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2347 :=
  ⟨1, 2, 353, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2348 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2348 :=
  ⟨1, 3, 353, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2349 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2349 :=
  ⟨1, 22, 555, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2350 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2350 :=
  ⟨1, 1, 797, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2351 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2351 :=
  ⟨1, 2, 797, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2352 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2352 :=
  ⟨1, 3, 797, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2353 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2353 :=
  ⟨1, 33, 878, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2354 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2354 :=
  ⟨1, 5, 797, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2355 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2355 :=
  ⟨1, 1, 131, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 131).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2356 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2356 :=
  ⟨1, 2, 131, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 131).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2357 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2357 :=
  ⟨1, 1, 353, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2358 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2358 :=
  ⟨1, 2, 353, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2359 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2359 :=
  ⟨1, 3, 353, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2360 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2360 :=
  ⟨1, 6, 131, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 131).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2361 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2361 :=
  ⟨1, 5, 353, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 353).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2362 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2362 :=
  ⟨1, 1, 919, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2363 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2363 :=
  ⟨1, 2, 919, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2364 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2364 :=
  ⟨1, 3, 919, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 919).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2365 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2365 :=
  ⟨1, 1, 141, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2366 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2366 :=
  ⟨1, 1, 373, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 373).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2367 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2367 :=
  ⟨1, 2, 373, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 373).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2368 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2368 :=
  ⟨1, 1, 595, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2369 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2369 :=
  ⟨1, 2, 595, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2370 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2370 :=
  ⟨1, 1, 707, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2371 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2371 :=
  ⟨1, 1, 818, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2372 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2372 :=
  ⟨1, 1, 929, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2373 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2373 :=
  ⟨1, 2, 929, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2374 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2374 :=
  ⟨1, 3, 929, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2375 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2375 :=
  ⟨1, 1, 151, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 151).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2376 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2376 :=
  ⟨1, 1, 383, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 383).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2377 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2377 :=
  ⟨1, 1, 373, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 373).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2378 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2378 :=
  ⟨1, 2, 373, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 373).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2379 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2379 :=
  ⟨1, 1, 606, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2380 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2380 :=
  ⟨1, 1, 717, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2381 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2381 :=
  ⟨1, 2, 717, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2382 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2382 :=
  ⟨1, 1, 939, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2383 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2383 :=
  ⟨1, 2, 939, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2384 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2384 :=
  ⟨1, 3, 939, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2385 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2385 :=
  ⟨1, 1, 161, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2386 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2386 :=
  ⟨1, 1, 393, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2387 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2387 :=
  ⟨1, 1, 383, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 383).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2388 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2388 :=
  ⟨1, 2, 383, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 383).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2389 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2389 :=
  ⟨1, 3, 383, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 383).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2390 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2390 :=
  ⟨1, 1, 727, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 727).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2391 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2391 :=
  ⟨1, 1, 838, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2392 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2392 :=
  ⟨1, 1, 949, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2393 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2393 :=
  ⟨1, 2, 949, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2394 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2394 :=
  ⟨1, 3, 949, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2395 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2395 :=
  ⟨1, 5, 838, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2396 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2396 :=
  ⟨1, 5, 949, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2397 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2397 :=
  ⟨1, 1, 393, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2398 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2398 :=
  ⟨1, 2, 393, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2399 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2399 :=
  ⟨1, 1, 626, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2400 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2400 :=
  ⟨1, 1, 737, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 67).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2401 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2401 :=
  ⟨1, 2, 737, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 67).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2402 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2402 :=
  ⟨1, 1, 959, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2403 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2403 :=
  ⟨1, 2, 959, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2404 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2404 :=
  ⟨1, 3, 959, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2405 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2405 :=
  ⟨1, 1, 181, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2406 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2406 :=
  ⟨1, 2, 181, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2407 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2407 :=
  ⟨1, 3, 181, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2408 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2408 :=
  ⟨1, 7, 959, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2409 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2409 :=
  ⟨1, 5, 181, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2410 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2410 :=
  ⟨1, 6, 181, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2411 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2411 :=
  ⟨1, 1, 858, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2412 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2412 :=
  ⟨1, 1, 969, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2413 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2413 :=
  ⟨1, 2, 969, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2414 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2414 :=
  ⟨1, 3, 969, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2415 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2415 :=
  ⟨1, 1, 191, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2416 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2416 :=
  ⟨1, 2, 191, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2417 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2417 :=
  ⟨1, 3, 191, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2418 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2418 :=
  ⟨1, 7, 969, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2419 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2419 :=
  ⟨1, 1, 646, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2420 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2420 :=
  ⟨1, 1, 757, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2421 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2421 :=
  ⟨1, 2, 757, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2422 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2422 :=
  ⟨1, 1, 979, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2423 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2423 :=
  ⟨1, 2, 979, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2424 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2424 :=
  ⟨1, 3, 979, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2425 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2425 :=
  ⟨1, 6, 757, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2426 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2426 :=
  ⟨1, 1, 202, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2427 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2427 :=
  ⟨1, 1, 434, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 31).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2428 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2428 :=
  ⟨1, 2, 434, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 31).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2429 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2429 :=
  ⟨1, 3, 434, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 31).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2430 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2430 :=
  ⟨1, 1, 767, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 59).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2431 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2431 :=
  ⟨1, 1, 878, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2432 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2432 :=
  ⟨1, 1, 989, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2433 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2433 :=
  ⟨1, 2, 989, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2434 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2434 :=
  ⟨1, 3, 989, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2435 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2435 :=
  ⟨1, 5, 878, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 439).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2436 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2436 :=
  ⟨1, 5, 989, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2437 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2437 :=
  ⟨1, 6, 989, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2438 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2438 :=
  ⟨1, 1, 434, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 31).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2439 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2439 :=
  ⟨1, 2, 434, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 31).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2440 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2440 :=
  ⟨1, 1, 777, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2441 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2441 :=
  ⟨1, 2, 777, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2442 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2442 :=
  ⟨1, 3, 777, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2443 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2443 :=
  ⟨1, 6, 434, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 31).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2444 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2444 :=
  ⟨1, 1, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2445 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2445 :=
  ⟨1, 2, 1001, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2446 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2446 :=
  ⟨1, 1, 222, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2447 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2447 :=
  ⟨1, 1, 454, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 227).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2448 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2448 :=
  ⟨1, 2, 454, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 227).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2449 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2449 :=
  ⟨1, 3, 454, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 227).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2450 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2450 :=
  ⟨1, 1, 787, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 787).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩

private theorem block_2301_2325 (n : ℕ) (hlo : 2301 ≤ n) (hhi : n ≤ 2325) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2301
  · exact exists_2302
  · exact exists_2303
  · exact exists_2304
  · exact exists_2305
  · exact exists_2306
  · exact exists_2307
  · exact exists_2308
  · exact exists_2309
  · exact exists_2310
  · exact exists_2311
  · exact exists_2312
  · exact exists_2313
  · exact exists_2314
  · exact exists_2315
  · exact exists_2316
  · exact exists_2317
  · exact exists_2318
  · exact exists_2319
  · exact exists_2320
  · exact exists_2321
  · exact exists_2322
  · exact exists_2323
  · exact exists_2324
  · exact exists_2325
private theorem block_2326_2350 (n : ℕ) (hlo : 2326 ≤ n) (hhi : n ≤ 2350) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2326
  · exact exists_2327
  · exact exists_2328
  · exact exists_2329
  · exact exists_2330
  · exact exists_2331
  · exact exists_2332
  · exact exists_2333
  · exact exists_2334
  · exact exists_2335
  · exact exists_2336
  · exact exists_2337
  · exact exists_2338
  · exact exists_2339
  · exact exists_2340
  · exact exists_2341
  · exact exists_2342
  · exact exists_2343
  · exact exists_2344
  · exact exists_2345
  · exact exists_2346
  · exact exists_2347
  · exact exists_2348
  · exact exists_2349
  · exact exists_2350
private theorem block_2351_2375 (n : ℕ) (hlo : 2351 ≤ n) (hhi : n ≤ 2375) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2351
  · exact exists_2352
  · exact exists_2353
  · exact exists_2354
  · exact exists_2355
  · exact exists_2356
  · exact exists_2357
  · exact exists_2358
  · exact exists_2359
  · exact exists_2360
  · exact exists_2361
  · exact exists_2362
  · exact exists_2363
  · exact exists_2364
  · exact exists_2365
  · exact exists_2366
  · exact exists_2367
  · exact exists_2368
  · exact exists_2369
  · exact exists_2370
  · exact exists_2371
  · exact exists_2372
  · exact exists_2373
  · exact exists_2374
  · exact exists_2375
private theorem block_2376_2400 (n : ℕ) (hlo : 2376 ≤ n) (hhi : n ≤ 2400) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2376
  · exact exists_2377
  · exact exists_2378
  · exact exists_2379
  · exact exists_2380
  · exact exists_2381
  · exact exists_2382
  · exact exists_2383
  · exact exists_2384
  · exact exists_2385
  · exact exists_2386
  · exact exists_2387
  · exact exists_2388
  · exact exists_2389
  · exact exists_2390
  · exact exists_2391
  · exact exists_2392
  · exact exists_2393
  · exact exists_2394
  · exact exists_2395
  · exact exists_2396
  · exact exists_2397
  · exact exists_2398
  · exact exists_2399
  · exact exists_2400
private theorem block_2401_2425 (n : ℕ) (hlo : 2401 ≤ n) (hhi : n ≤ 2425) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2401
  · exact exists_2402
  · exact exists_2403
  · exact exists_2404
  · exact exists_2405
  · exact exists_2406
  · exact exists_2407
  · exact exists_2408
  · exact exists_2409
  · exact exists_2410
  · exact exists_2411
  · exact exists_2412
  · exact exists_2413
  · exact exists_2414
  · exact exists_2415
  · exact exists_2416
  · exact exists_2417
  · exact exists_2418
  · exact exists_2419
  · exact exists_2420
  · exact exists_2421
  · exact exists_2422
  · exact exists_2423
  · exact exists_2424
  · exact exists_2425
private theorem block_2426_2450 (n : ℕ) (hlo : 2426 ≤ n) (hhi : n ≤ 2450) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2426
  · exact exists_2427
  · exact exists_2428
  · exact exists_2429
  · exact exists_2430
  · exact exists_2431
  · exact exists_2432
  · exact exists_2433
  · exact exists_2434
  · exact exists_2435
  · exact exists_2436
  · exact exists_2437
  · exact exists_2438
  · exact exists_2439
  · exact exists_2440
  · exact exists_2441
  · exact exists_2442
  · exact exists_2443
  · exact exists_2444
  · exact exists_2445
  · exact exists_2446
  · exact exists_2447
  · exact exists_2448
  · exact exists_2449
  · exact exists_2450

private theorem of_range (n : ℕ) (hlo : 2301 ≤ n) (hN : n ≤ 2450) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  rcases Nat.lt_or_ge n 2326 with h2326 | h2326
  · exact block_2301_2325 n hlo (Nat.lt_succ_iff.mp h2326)
  rcases Nat.lt_or_ge n 2351 with h2351 | h2351
  · exact block_2326_2350 n h2326 (Nat.lt_succ_iff.mp h2351)
  rcases Nat.lt_or_ge n 2376 with h2376 | h2376
  · exact block_2351_2375 n h2351 (Nat.lt_succ_iff.mp h2376)
  rcases Nat.lt_or_ge n 2401 with h2401 | h2401
  · exact block_2376_2400 n h2376 (Nat.lt_succ_iff.mp h2401)
  rcases Nat.lt_or_ge n 2426 with h2426 | h2426
  · exact block_2401_2425 n h2401 (Nat.lt_succ_iff.mp h2426)
  exact block_2426_2450 n h2426 hN

def H1 : Prop := ∀ n : ℕ, 2300 < n → n ≤ 2450 → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

def H2 : Prop := ∀ n : ℕ, 2450 < n → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2301 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282585_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a282585_R1_H2_R1_H2_R1_H2_R1
