import OMAStatements.S_mo_306279

open OMA.S_mo_306279

private theorem td0 : invS tdDen 0 = 1 := by
  rw [invS]
private theorem td1 : invS tdDen 1 = (1 / 2) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, tdDen, Nat.factorial, td0]
private theorem td2 : invS tdDen 2 = (1 / 12) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, tdDen, Nat.factorial, td0, td1]
private theorem td3 : invS tdDen 3 = 0 := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, tdDen, Nat.factorial, td0, td1, td2]
private theorem td4 : invS tdDen 4 = (-1 / 720) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, tdDen, Nat.factorial, td0, td1, td2, td3]
private theorem td5 : invS tdDen 5 = 0 := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, tdDen, Nat.factorial, td0, td1, td2, td3, td4]
private theorem td6 : invS tdDen 6 = (1 / 30240) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, tdDen, Nat.factorial, td0, td1, td2, td3, td4, td5]
private theorem td7 : invS tdDen 7 = 0 := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, tdDen, Nat.factorial, td0, td1, td2, td3, td4, td5, td6]
private theorem td8 : invS tdDen 8 = (-1 / 1209600) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, tdDen, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7]

private theorem ah0 : invS ahatDen 0 = 1 := by
  rw [invS]
private theorem ah1 : invS ahatDen 1 = 0 := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, ahatDen, Nat.factorial, ah0]
private theorem ah2 : invS ahatDen 2 = (-1 / 24) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, ahatDen, Nat.factorial, ah0, ah1]
private theorem ah3 : invS ahatDen 3 = 0 := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, ahatDen, Nat.factorial, ah0, ah1, ah2]
private theorem ah4 : invS ahatDen 4 = (7 / 5760) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, ahatDen, Nat.factorial, ah0, ah1, ah2, ah3]
private theorem ah5 : invS ahatDen 5 = 0 := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, ahatDen, Nat.factorial, ah0, ah1, ah2, ah3, ah4]
private theorem ah6 : invS ahatDen 6 = (-31 / 967680) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, ahatDen, Nat.factorial, ah0, ah1, ah2, ah3, ah4, ah5]
private theorem ah7 : invS ahatDen 7 = 0 := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, ahatDen, Nat.factorial, ah0, ah1, ah2, ah3, ah4, ah5, ah6]
private theorem ah8 : invS ahatDen 8 = (127 / 154828800) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, ahatDen, Nat.factorial, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7]

private theorem sh0 : invS sinhOverX 0 = 1 := by
  rw [invS]
private theorem sh1 : invS sinhOverX 1 = 0 := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, sinhOverX, Nat.factorial, sh0]
private theorem sh2 : invS sinhOverX 2 = (-1 / 6) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, sinhOverX, Nat.factorial, sh0, sh1]
private theorem sh3 : invS sinhOverX 3 = 0 := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, sinhOverX, Nat.factorial, sh0, sh1, sh2]
private theorem sh4 : invS sinhOverX 4 = (7 / 360) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, sinhOverX, Nat.factorial, sh0, sh1, sh2, sh3]
private theorem sh5 : invS sinhOverX 5 = 0 := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, sinhOverX, Nat.factorial, sh0, sh1, sh2, sh3, sh4]
private theorem sh6 : invS sinhOverX 6 = (-31 / 15120) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, sinhOverX, Nat.factorial, sh0, sh1, sh2, sh3, sh4, sh5]
private theorem sh7 : invS sinhOverX 7 = 0 := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, sinhOverX, Nat.factorial, sh0, sh1, sh2, sh3, sh4, sh5, sh6]
private theorem sh8 : invS sinhOverX 8 = (127 / 604800) := by
  rw [invS]
  norm_num [Fin.sum_univ_succ, sinhOverX, Nat.factorial, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7]

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_306279.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    interval_cases k <;> norm_num [Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8]
  · intro k hk
    interval_cases k <;> norm_num [Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8]
  · intro k hk
    interval_cases k <;> norm_num [Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8]
  · intro k hk
    interval_cases k <;> norm_num [Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8]
  · intro k hk hodd
    interval_cases k <;> norm_num [Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8] at *
  · norm_num [Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8]
  · norm_num [Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8]
  · norm_num [Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8]
  · intro x y
    dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [prod2, prod3, prod4, Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8] <;> ring
  · intro x y z
    dsimp only
    constructor
    · norm_num [prod2, prod3, prod4, Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8] <;> ring
    · intro h
      have hz : z = -(x + y) := by linarith
      subst z
      constructor <;> norm_num [prod2, prod3, prod4, Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8] <;> ring
  · intro w x y z
    dsimp only
    intro h
    have hz : z = -(w + x + y) := by linarith
    subst z
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [prod2, prod3, prod4, Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8] <;> ring
  · intro w x y z
    dsimp only
    refine ⟨?_, ?_, ?_, ⟨1, 0, 0, 0, ?_⟩⟩ <;> norm_num [prod2, prod3, prod4, Finset.sum_range_succ, tdS, ahatS, lS, mulCoeff, expS, tdDen, ahatDen, sinhOverX, coshS, Nat.factorial, td0, td1, td2, td3, td4, td5, td6, td7, td8, ah0, ah1, ah2, ah3, ah4, ah5, ah6, ah7, ah8, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8] <;> ring
