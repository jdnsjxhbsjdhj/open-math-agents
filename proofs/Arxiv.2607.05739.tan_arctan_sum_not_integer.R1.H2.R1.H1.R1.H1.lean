import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Exclusion of all fourteen even half-period crossings in the 128-bit range
2^65 < n <= 2^128 (k = 15..28), using two 130-bit split primes for a 75-digit
CRT slope lower bound and 43-digit certified logarithm bounds. -/

namespace OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H1

open Arxiv.«2607.05739» ArctanDeepPhase

private lemma prime_r2_1 : Nat.Prime 1361129467683753651824757334460071044037 := by
  apply from_witness 1361129467683753651824757334460071044037 36893488147419100494 2
    [2, 3, 11, 41, 659, 4817, 10463, 410491]
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

private lemma prime_r2_2 : Nat.Prime 1361129467683753647397538756769778988357 := by
  apply from_witness 1361129467683753647397538756769778988357 36893488147419100434 2
    [2, 3, 127, 13693, 817321, 4326169]
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

private lemma slope_large_r2 {n : ℕ} {m : ℤ} (hlo : 2^65 < n) (hhi : n ≤ 2^128)
    (hsigned : ∀ a p : ℕ, 1 ≤ a → a ≤ n → p.Prime → n+a < p → p ∣ 1+a^2 → (m : ZMod p) = (a : ZMod p)) :
    (10 : ℤ)^75 ≤ |m| := by
  have hm1 : (m : ZMod 1361129467683753651824757334460071044037) =
      (36893488147419100494 : ZMod 1361129467683753651824757334460071044037) :=
    hsigned 36893488147419100494 1361129467683753651824757334460071044037
      (by decide) (by omega) prime_r2_1 (by omega) (by decide)
  have hm2 : (m : ZMod 1361129467683753647397538756769778988357) =
      (36893488147419100434 : ZMod 1361129467683753647397538756769778988357) :=
    hsigned 36893488147419100434 1361129467683753647397538756769778988357
      (by decide) (by omega) prime_r2_2 (by omega) (by decide)
  exact crt_two_primes
    (R := 814271562050649493926246167849280038759264767491051630540142031864316777686532)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel))
    hm1 hm2 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private lemma excl_k15 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (15 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 216094931644354075590 468222494833793653790518966681453249912411092 (by decide +kernel)).2
    (log_b256_certified 216094931644354075591 468222494833793653790565242639542159910043255 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k16 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (16 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 5000586392683444083942 499638421369691586175146710195863184524414702 (by decide +kernel)).2
    (log_b256_certified 5000586392683444083943 499638421369691586175148709961333616431337341 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k17 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (17 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 115717032696746035207971 531054347905589518559774049220934093885346814 (by decide +kernel)).2
    (log_b256_certified 115717032696746035207972 531054347905589518559774135638635679843834310 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k18 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (18 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 2677772286012668764327834 562470274441487450944400491873041950592643436 (by decide +kernel)).2
    (log_b256_certified 2677772286012668764327835 562470274441487450944400495607489443471315033 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k19 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (19 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 61965505411193865680227662 593886200977385383329026926218664235237022210 (by decide +kernel)).2
    (log_b256_certified 61965505411193865680227663 593886200977385383329026926380044343954630325 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k20 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (20 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 1433924714555257815661323305 625302127513283315713653360072064176016092360 (by decide +kernel)).2
    (log_b256_certified 1433924714555257815661323306 625302127513283315713653360079038042843613757 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k21 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (21 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 33182011078068970778336238179 656718054049181248098279793910576351289317858 (by decide +kernel)).2
    (log_b256_certified 33182011078068970778336238180 656718054049181248098279793910877719400384800 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k22 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (22 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 767854719295070721658967028187 688133980585079180482906227743509444421939234 (by decide +kernel)).2
    (log_b256_certified 767854719295070721658967028188 688133980585079180482906227743522467718858188 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k23 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (23 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 17768690045836236666262037597005 719549907120977112867532661576316445308100418 (by decide +kernel)).2
    (log_b256_certified 17768690045836236666262037597006 719549907120977112867532661576317008095788998 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k24 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (24 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 411179794837820933526705294630926 750965833656875045252159095409111706557341567 (by decide +kernel)).2
    (log_b256_certified 411179794837820933526705294630927 750965833656875045252159095409111730877602741 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k25 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (25 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 9514985249151254181295949425130951 782381760192772977636785529241906755336714505 (by decide +kernel)).2
    (log_b256_certified 9514985249151254181295949425130952 782381760192772977636785529241906756387688283 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k26 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (26 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 220183349056037844981307390050320727 813797686728670910021411963074701784464532557 (by decide +kernel)).2
    (log_b256_certified 220183349056037844981307390050320728 813797686728670910021411963074701784509949252 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k27 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (27 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 5095195203361721173969097077611548482 845213613264568842406038396907496813326568167 (by decide +kernel)).2
    (log_b256_certified 5095195203361721173969097077611548483 845213613264568842406038396907496813328530800 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

private lemma excl_k28 {n : ℕ} (hn : 2^65 < n) (hc : |angleSum n - (28 : ℤ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ)) : False :=
  exclude_crossing (by decide) (by omega) (by omega : 2^65 ≤ n) (by decide)
    (log_b256_certified 117906346105004850501424373418712479847 876629539800466774790664830740291842168564746 (by decide +kernel)).2
    (log_b256_certified 117906346105004850501424373418712479848 876629539800466774790664830740291842168649559 (by decide +kernel)).1
    (by norm_num) (by norm_num) hc

theorem solve_H1 : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi m k hsigned x hxl hxu hm
  dsimp only [x] at hxl hxu
  have hmbig : (10 : ℤ)^75 ≤ |m| := slope_large_r2 hlo hhi hsigned
  have hm4 : 4 ≤ |m| := (by decide : (4 : ℤ) ≤ 10^75).trans hmbig
  have ⟨_, hclose⟩ := align_grid_even (by omega) hm hm4 hxl hxu
  have hmr : (10 : ℝ)^75 ≤ |(m : ℝ)| := by exact_mod_cast hmbig
  have hinv : 1 / |(m : ℝ)| ≤ (1 : ℝ) / 10^75 := one_div_le_one_div_of_le (by positivity) hmr
  have hclose' : |angleSum n - (k : ℝ) * Real.pi| ≤ ((1 / 10^75 : ℚ) : ℝ) := by
    push_cast; exact hclose.trans hinv
  have hlog_lo : Real.log ((2 : ℝ)^65) ≤ Real.log ((n : ℝ) + 1/2) := by
    apply Real.log_le_log (by positivity)
    have : (2^65 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo.le
    linarith
  have hlog_hi : Real.log ((n : ℝ) + 1/2) ≤ Real.log ((2 : ℝ)^129) := by
    apply Real.log_le_log (by positivity)
    have : (n : ℝ) ≤ (2^128 : ℝ) := by exact_mod_cast hhi
    linarith
  rw [Real.log_pow] at hlog_lo hlog_hi
  have hk_lo : 15 ≤ k := by
    by_contra hlt
    have hk14 : (k : ℝ) ≤ 14 := by exact_mod_cast (show k ≤ 14 by omega)
    have hpi_hi := Real.pi_lt_d4
    have hln2_lo := Real.log_two_gt_d9
    have hkpi : (k : ℝ) * Real.pi ≤ 14 * 3.1416 := by nlinarith only [hk14, hpi_hi, Real.pi_pos]
    linarith only [hlog_lo, hxu, hinv, hkpi, hln2_lo]
  have hk_hi : k ≤ 28 := by
    by_contra hgt
    have hk29 : (29 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 29 ≤ k by omega)
    have hpi_lo := Real.pi_gt_d4
    have hln2_hi := Real.log_two_lt_d9
    have hkpi : 29 * 3.1415 ≤ (k : ℝ) * Real.pi := by nlinarith only [hk29, hpi_lo]
    linarith only [hlog_hi, hxl, hinv, hkpi, hln2_hi]
  have hcases : k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨
      k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excl_k15 hlo hclose'
  · exact excl_k16 hlo hclose'
  · exact excl_k17 hlo hclose'
  · exact excl_k18 hlo hclose'
  · exact excl_k19 hlo hclose'
  · exact excl_k20 hlo hclose'
  · exact excl_k21 hlo hclose'
  · exact excl_k22 hlo hclose'
  · exact excl_k23 hlo hclose'
  · exact excl_k24 hlo hclose'
  · exact excl_k25 hlo hclose'
  · exact excl_k26 hlo hclose'
  · exact excl_k27 hlo hclose'
  · exact excl_k28 hlo hclose'

end OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H1.solve_H1
