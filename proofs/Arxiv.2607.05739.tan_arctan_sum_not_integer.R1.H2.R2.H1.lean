import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R2

/-!
# Proof of `Arxiv.2607.05739.tan_arctan_sum_not_integer.R1.H2.R2.H1`

We exclude all integer slopes `B n = A n * m` in the range `2 ^ 65 < n ≤ 2 ^ 128`.

## Proof Strategy
1. Certify two 130-bit smooth-Lucas primes `p₁ = 1 + k₁ ^ 2` and `p₂ = 1 + k₂ ^ 2` with
   `2 ^ 64 < k₁ < k₂ ≤ 2 ^ 65` and `2 ^ 128 + kᵢ < pᵢ` using `ArctanPhase45.prime_of_smooth_lucas`.
2. Applying `ArctanPhase45.two_prime_slope_bound` yields `|m| ≥ 10 ^ 39`, so
   `10 ^ 52 * |angleSum n - j * (π / 2)| ≤ 10 ^ 13` for the grid index `j` from
   `ArctanPhase45.close_to_grid_any`.
3. Using the certified 46-digit integer enclosure `ArctanPhase45.angleSum_int_bounds_gen`, we check
   the lower boundary (`j ≤ 28`), upper boundary (`j ≥ 57`), and all 28 half-turn crossings
   `29 ≤ j ≤ 56` with margin `M = 10 ^ 13`, reaching a contradiction.
-/

namespace Arxiv260705739H1Proof

open Arxiv.«2607.05739» ArctanPhase45

private lemma jump2_p1 : Nat.Prime 1096298624173274467001929166382839026277 := by
  apply prime_of_smooth_lucas 1096298624173274467001929166382839026277 33110400543836289674 2
    [2, 7, 11, 13] [1, 4, 12, 3]
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private lemma jump2_p2 : Nat.Prime 1259203374495980415364759579686428581157 := by
  apply prime_of_smooth_lucas 1259203374495980415364759579686428581157 35485255733839377466 12
    [2, 7, 11, 13] [1, 11, 1, 8]
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private lemma partB_gap {n : ℕ} (lo : 2 ^ 65 + 1 ≤ n) (hi : n ≤ 2 ^ 128) (j : ℤ) :
    ((10 ^ 13 : ℤ) : ℝ) < ((10 ^ 52 : ℕ) : ℝ) * |angleSum n - (j : ℝ) * (Real.pi / 2)| := by
  let S : ℕ := 10 ^ 52
  let M : ℤ := 10 ^ 13
  let angleB (N t : ℕ) : ℤ × ℤ :=
    let k := t.log2
    let pw := 2 ^ (k + 1)
    let p := 2 * t + 1 - pw
    let q := 2 * t + 1 + pw
    let st : ℕ × ℕ × ℕ × ℕ := Nat.rec ((S * p) / q, (S * p) / q + 1, 0, 0)
      (fun i acc =>
        let d := 2 * i + 1
        ((acc.1 * (p * p)) / (q * q), (acc.2.1 * (p * p)) / (q * q) + 1,
          acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) N
    let logLo := k * 6931471805599453094172321214581765680755001343602498 + 2 * st.2.2.1
    let logHi := k * 6931471805599453094172321214581765680755001343602621 + 2 * st.2.2.2 + 1
    ((logLo : ℤ) + 3016403204675331978875316577968965406598997739391374 +
      ((5 * S / (6 * (2 * t + 1) ^ 2) : ℕ) : ℤ) - ((S / (8 * t ^ 4) + 1 : ℕ) : ℤ),
     (logHi : ℤ) + 3016403204675331978875316577968965406598997740986476 +
      ((5 * S / (6 * (2 * t + 1) ^ 2) + 1 : ℕ) : ℤ) + ((S / (8 * t ^ 4) + 1 : ℕ) : ℤ))
  let chk (N : ℕ) (r : ℕ × ℕ) : Bool :=
    decide (1000000 ≤ r.2 ∧
      (angleB N r.2).2 + M < ((r.1 : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2 ∧
      ((r.1 : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 + M <
        (angleB N (r.2 + 1)).1)
  let rows1 : List (ℕ × ℕ) :=
    [(29, 44921722841775178678), (30, 216094931644354075590),
     (31, 1039519780816419085340), (32, 5000586392683444083942),
     (33, 24055207733566829618814), (34, 115717032696746035207971),
     (35, 556654168380124831052861), (36, 2677772286012668764327834),
     (37, 12881363013239825393513743), (38, 61965505411193865680227662)]
  let rows2 : List (ℕ × ℕ) :=
    [(39, 298083662180634192880412831), (40, 1433924714555257815661323305),
     (41, 6897862405375266079326623760), (42, 33182011078068970778336238179),
     (43, 159621313745992507335205957676), (44, 767854719295070721658967028187),
     (45, 3693747759036437076475016586834), (46, 17768690045836236666262037597005),
     (47, 85475881554879414018715402080139), (48, 411179794837820933526705294630926)]
  let rows3 : List (ℕ × ℕ) :=
    [(49, 1977971102577311464864453048908214), (50, 9514985249151254181295949425130951),
     (51, 45771621321261079199824261755465562), (52, 220183349056037844981307390050320727),
     (53, 1059187020299268766225369121377049124), (54, 5095195203361721173969097077611548482),
     (55, 24510321277374714789768894469822453568), (56, 117906346105004850501424373418712479847)]
  have hchk1 : rows1.all (chk 56) = true := by dsimp -iota only [rows1, chk, angleB, S, M]; decide +kernel
  have hchk2 : rows2.all (chk 56) = true := by dsimp -iota only [rows2, chk, angleB, S, M]; decide +kernel
  have hchk3 : rows3.all (chk 56) = true := by dsimp -iota only [rows3, chk, angleB, S, M]; decide +kernel
  have hlo_chk : ((28 : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 + M <
      (angleB 56 (2 ^ 65 + 1)).1 := by
    dsimp -iota only [angleB, S, M]; decide +kernel
  have hhi_chk : (angleB 56 (2 ^ 128)).2 + M <
      ((57 : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2 := by
    dsimp -iota only [angleB, S, M]; decide +kernel
  have aux (N : ℕ) (hN : N = 56)
      (hc1 : rows1.all (chk N) = true) (hc2 : rows2.all (chk N) = true)
      (hc3 : rows3.all (chk N) = true)
      (hlo : ((28 : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 + M <
        (angleB N (2 ^ 65 + 1)).1)
      (hhi : (angleB N (2 ^ 128)).2 + M <
        ((57 : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2) :
      ((10 ^ 13 : ℤ) : ℝ) < ((10 ^ 52 : ℕ) : ℝ) * |angleSum n - (j : ℝ) * (Real.pi / 2)| := by
    by_cases hj28 : j ≤ 28
    · exact lower_boundary_gap (angleSum_int_bounds_gen (n := 2 ^ 65 + 1) (by decide) hN).1 hlo lo hj28
    by_cases hj57 : 57 ≤ j
    · exact upper_boundary_gap (angleSum_int_bounds_gen (n := 2 ^ 128) (by decide) hN).2 hhi hi hj57
    have hjcast : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
      exact_mod_cast (show (j.toNat : ℤ) = j by omega)
    rw [← hjcast]
    have hmem : ∃ l, (j.toNat, l) ∈ rows1 ∨ (j.toNat, l) ∈ rows2 ∨ (j.toNat, l) ∈ rows3 := by
      have hjlo : 29 ≤ j.toNat := by omega
      have hjhi : j.toNat ≤ 56 := by omega
      interval_cases j.toNat
      · exact ⟨44921722841775178678, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨216094931644354075590, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨1039519780816419085340, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨5000586392683444083942, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨24055207733566829618814, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨115717032696746035207971, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨556654168380124831052861, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨2677772286012668764327834, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨12881363013239825393513743, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨61965505411193865680227662, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨298083662180634192880412831, Or.inr (Or.inl (by dsimp only [rows2]; decide))⟩
      · exact ⟨1433924714555257815661323305, Or.inr (Or.inl (by dsimp only [rows2]; decide))⟩
      · exact ⟨6897862405375266079326623760, Or.inr (Or.inl (by dsimp only [rows2]; decide))⟩
      · exact ⟨33182011078068970778336238179, Or.inr (Or.inl (by dsimp only [rows2]; decide))⟩
      · exact ⟨159621313745992507335205957676, Or.inr (Or.inl (by dsimp only [rows2]; decide))⟩
      · exact ⟨767854719295070721658967028187, Or.inr (Or.inl (by dsimp only [rows2]; decide))⟩
      · exact ⟨3693747759036437076475016586834, Or.inr (Or.inl (by dsimp only [rows2]; decide))⟩
      · exact ⟨17768690045836236666262037597005, Or.inr (Or.inl (by dsimp only [rows2]; decide))⟩
      · exact ⟨85475881554879414018715402080139, Or.inr (Or.inl (by dsimp only [rows2]; decide))⟩
      · exact ⟨411179794837820933526705294630926, Or.inr (Or.inl (by dsimp only [rows2]; decide))⟩
      · exact ⟨1977971102577311464864453048908214, Or.inr (Or.inr (by dsimp only [rows3]; decide))⟩
      · exact ⟨9514985249151254181295949425130951, Or.inr (Or.inr (by dsimp only [rows3]; decide))⟩
      · exact ⟨45771621321261079199824261755465562, Or.inr (Or.inr (by dsimp only [rows3]; decide))⟩
      · exact ⟨220183349056037844981307390050320727, Or.inr (Or.inr (by dsimp only [rows3]; decide))⟩
      · exact ⟨1059187020299268766225369121377049124, Or.inr (Or.inr (by dsimp only [rows3]; decide))⟩
      · exact ⟨5095195203361721173969097077611548482, Or.inr (Or.inr (by dsimp only [rows3]; decide))⟩
      · exact ⟨24510321277374714789768894469822453568, Or.inr (Or.inr (by dsimp only [rows3]; decide))⟩
      · exact ⟨117906346105004850501424373418712479847, Or.inr (Or.inr (by dsimp only [rows3]; decide))⟩
    obtain ⟨l, hl | hl | hl⟩ := hmem
    · obtain ⟨h1, h2, h3⟩ := of_decide_eq_true (List.all_eq_true.mp hc1 (j.toNat, l) hl)
      exact crossing_gap_of_bounds (angleSum_int_bounds_gen h1 hN).2
        (angleSum_int_bounds_gen (by omega : 1000000 ≤ l + 1) hN).1 h2 h3 n
    · obtain ⟨h1, h2, h3⟩ := of_decide_eq_true (List.all_eq_true.mp hc2 (j.toNat, l) hl)
      exact crossing_gap_of_bounds (angleSum_int_bounds_gen h1 hN).2
        (angleSum_int_bounds_gen (by omega : 1000000 ≤ l + 1) hN).1 h2 h3 n
    · obtain ⟨h1, h2, h3⟩ := of_decide_eq_true (List.all_eq_true.mp hc3 (j.toNat, l) hl)
      exact crossing_gap_of_bounds (angleSum_int_bounds_gen h1 hN).2
        (angleSum_int_bounds_gen (by omega : 1000000 ≤ l + 1) hN).1 h2 h3 n
  exact aux 56 rfl hchk1 hchk2 hchk3 hlo_chk hhi_chk

end Arxiv260705739H1Proof

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R2.H1 := by
  intro n lo hi _ m _ signed hm
  have h1 := signed 33110400543836289674 1096298624173274467001929166382839026277
    (by decide) (by omega) Arxiv260705739H1Proof.jump2_p1 (by omega) (by decide)
  have h2 := signed 35485255733839377466 1259203374495980415364759579686428581157
    (by decide) (by omega) Arxiv260705739H1Proof.jump2_p2 (by omega) (by decide)
  have hb := ArctanPhase45.two_prime_slope_bound (by decide) (by decide) h1 h2
  have hm_big : (10 ^ 39 : ℤ) ≤ |m| := by omega
  obtain ⟨j, hj⟩ := ArctanPhase45.close_to_grid_any hm
  have hSpos : (0 : ℝ) ≤ ((10 ^ 52 : ℕ) : ℝ) := by positivity
  have hmR : (10 ^ 39 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm_big
  have hinv : ((10 ^ 52 : ℕ) : ℝ) * (1 / |(m : ℝ)|) ≤ ((10 ^ 13 : ℤ) : ℝ) := by
    have hle : 1 / |(m : ℝ)| ≤ 1 / (10 ^ 39 : ℝ) := one_div_le_one_div_of_le (by positivity) hmR
    have hmul : ((10 ^ 52 : ℕ) : ℝ) * (1 / (10 ^ 39 : ℝ)) ≤ ((10 ^ 13 : ℤ) : ℝ) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left hle hSpos]
  have hbound : ((10 ^ 52 : ℕ) : ℝ) * |Arxiv.«2607.05739».angleSum n - (j : ℝ) * (Real.pi / 2)| ≤
      ((10 ^ 13 : ℤ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hj hSpos).trans hinv
  exact (not_lt_of_ge hbound) (Arxiv260705739H1Proof.partB_gap (by omega) hi j)
