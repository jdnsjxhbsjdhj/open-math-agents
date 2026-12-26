import OMAReductions.R_oeis_a217157_R1_H3_R1_H2_R1

/-!
# A217157: a decimal sieve for the endings 626, 681 and 746

At each lift only the new adjacent pair needs testing. A match in a power
of the residue transfers to every lift, provided both digits actually exist.
Of the 300000 possible eight-digit suffixes, only 146 survive this test.
For the least representatives of those 146 classes we also check higher digits
directly, so the remaining tasks concern only numbers with at least nine digits.

Credit: @qwe75983
-/

namespace OMA.R_oeis_a217157_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)
open OMA.R_oeis_a217157_R1_H3_R1 (digit_eq low_digit settled_sound)

/-- The 21 surviving suffixes ending in 626. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ^ 8 ≤ n →
    n % 10 ^ 8 ∈ ([2590626, 5090626, 15090626, 17590626, 21340626, 23840626, 27590626, 30090626,
      40090626, 42590626, 46340626, 52590626, 65090626, 67590626, 71340626, 73840626,
      80090626, 83840626, 90090626, 92590626, 96340626] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

/-- The 4 surviving suffixes ending in 681. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 8 ≤ n →
    n % 10 ^ 8 ∈ ([46903681, 57403681, 64303681, 74303681] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

/-- The 121 surviving suffixes ending in 746. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ^ 8 ≤ n →
    n % 10 ^ 8 ∈ ([135746, 2840746, 3010746, 3590746, 4260746, 5135746, 5800746, 6135746, 6340746,
      6385746, 7340746, 9090746, 9260746, 9840746, 10510746, 12050746, 12385746, 12635746,
      13590746, 13635746, 15340746, 15800746, 16090746, 16760746, 18300746, 18635746,
      19840746, 21340746, 21590746, 23010746, 23840746, 25135746, 26135746, 27840746,
      28010746, 28300746, 28590746, 29260746, 30135746, 30800746, 31340746, 31385746,
      32340746, 34090746, 34260746, 34840746, 36340746, 37050746, 37385746, 37635746,
      38590746, 38635746, 40340746, 40510746, 40800746, 41090746, 41760746, 43635746,
      46340746, 46590746, 47340746, 48010746, 50135746, 52840746, 53010746, 53590746,
      54260746, 56135746, 56340746, 56385746, 57340746, 59090746, 59260746, 59840746,
      60510746, 61340746, 62050746, 62385746, 62635746, 63590746, 63635746, 65340746,
      65800746, 68300746, 68635746, 69840746, 71340746, 71590746, 72340746, 73010746,
      73840746, 75135746, 76135746, 78010746, 78300746, 78590746, 79260746, 80135746,
      80800746, 81340746, 81385746, 82340746, 83840746, 84090746, 84260746, 84840746,
      86340746, 87050746, 87385746, 87635746, 90340746, 90510746, 90800746, 91090746,
      91760746, 93635746, 94840746, 96340746, 96590746, 97340746, 98010746] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

/-- Lift the possible remainders of a counterexample by one decimal place. -/
theorem lift_failure {n : ℕ}
    (fail : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k))
    (d : ℕ) (rs ss : List ℕ) (hr : n % 10 ^ (d + 1) ∈ rs)
    (check : (rs.all fun r => (List.range 10).all fun t =>
      let a := r + 10 ^ (d + 1) * t
      ((List.range 15).any fun j =>
        let z := a ^ (j + 1)
        decide (10 ^ (d + 1) ≤ z) && decide (z / 10 ^ d % 10 = z / 10 ^ (d + 1) % 10))
        || ss.contains a) = true) :
    n % 10 ^ (d + 2) ∈ ss := by
  have ht := List.all_eq_true.mp (List.all_eq_true.mp check _ hr)
    (n / 10 ^ (d + 1) % 10) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Bool.or_eq_true] at ht
  rcases ht with good | mem
  · obtain ⟨j, hj, h⟩ := List.any_eq_true.mp good
    rw [← Nat.mod_pow_succ] at h
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨hl, he⟩ := h
    have hl' := hl.trans (Nat.pow_le_pow_left (Nat.mod_le n _) _)
    have len : d + 1 < (Nat.digits 10 (n ^ (j + 1))).length := by
      rw [Nat.lt_digits_length_iff (by decide)]
      exact hl'
    have hp : n ^ (j + 1) % 10 ^ (d + 2) = (n % 10 ^ (d + 2)) ^ (j + 1) % 10 ^ (d + 2) :=
      Nat.pow_mod _ _ _
    exfalso
    refine fail ⟨j + 1, Nat.succ_pos _, List.mem_range.mp hj, d, len, ?_⟩
    rw [digit_eq _ _ (by omega), digit_eq _ _ len, low_digit _ _ _ d hp (by omega),
      low_digit _ _ _ (d + 1) hp (by omega)]
    exact he
  · rw [Nat.mod_pow_succ]
    exact List.contains_iff_mem.mp mem

/-- An exact check on the representatives for which eight low digits did not suffice. -/
theorem above_cutoff {n : ℕ}
    (fail : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k))
    (rs : List ℕ) (hr : n % 10 ^ 8 ∈ rs)
    (check : (rs.all fun r => (List.range 15).any fun j => (List.range 26).any fun i =>
      decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
        decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) = true) :
    10 ^ 8 ≤ n := by
  by_contra! h
  rw [Nat.mod_eq_of_lt h] at hr
  exact fail (settled_sound 27 n n (List.all_eq_true.mp check n hr) le_rfl rfl)

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a217157_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 n _ hr
  by_contra fail
  let rs4 := ([626, 746, 2746, 3681, 5626, 5746] : List ℕ)
  have h4 := lift_failure fail 2 _ rs4 hr (by decide +kernel)
  let rs5 := ([746, 3681, 5626, 10746, 15626, 15746, 20626, 25746, 30626, 35746, 40626, 40746, 45626,
      50746, 53681, 60746, 65626, 65746, 70626, 75746, 80626, 85746, 90626, 90746, 95626] : List ℕ)
  have h5 := lift_failure fail 3 _ rs5 h4 (by decide +kernel)
  let rs6 := ([10746, 15626, 15746, 25746, 40626, 50746, 90626, 90746, 135746, 140626, 150746,
      165626, 175746, 240626, 260746, 265626, 265746, 275746, 290626, 300746, 303681,
      340626, 340746, 365626, 385746, 390626, 400746, 403681, 415626, 425746, 490626,
      510746, 515626, 515746, 525746, 540626, 590626, 590746, 615626, 635746, 640626,
      650746, 675746, 740626, 760746, 765626, 765746, 790626, 800746, 840626, 840746,
      865626, 890626, 900746, 903681, 915626, 925746] : List ℕ)
  have h6 := lift_failure fail 4 _ rs6 h5 (by decide +kernel)
  let rs7 := ([90626, 135746, 340746, 510746, 800746, 1090746, 1340626, 1340746, 1385746, 1425746,
      1590746, 1760746, 2050746, 2303681, 2340746, 2385746, 2590626, 2635746, 2840746,
      3010746, 3590746, 3635746, 3840626, 3840746, 3925746, 4090746, 4260746, 4303681,
      4840746, 5090626, 5135746, 5340746, 5800746, 6090746, 6135746, 6340626, 6340746,
      6385746, 6425746, 6590746, 6760746, 6903681, 7050746, 7340746, 7385746, 7403681,
      7590626, 7635746, 7840746, 8010746, 8300746, 8590746, 8635746, 8925746, 9090746,
      9260746, 9840746] : List ℕ)
  have h7 := lift_failure fail 5 _ rs7 h6 (by decide +kernel)
  let rs8 := ([2590626, 5090626, 15090626, 17590626, 21340626, 23840626, 27590626, 30090626,
      40090626, 42590626, 46340626, 52590626, 65090626, 67590626, 71340626, 73840626,
      80090626, 83840626, 90090626, 92590626, 96340626] : List ℕ) ++
    ([46903681, 57403681, 64303681, 74303681] : List ℕ) ++
    ([135746, 2840746, 3010746, 3590746, 4260746, 5135746, 5800746, 6135746, 6340746,
      6385746, 7340746, 9090746, 9260746, 9840746, 10510746, 12050746, 12385746, 12635746,
      13590746, 13635746, 15340746, 15800746, 16090746, 16760746, 18300746, 18635746,
      19840746, 21340746, 21590746, 23010746, 23840746, 25135746, 26135746, 27840746,
      28010746, 28300746, 28590746, 29260746, 30135746, 30800746, 31340746, 31385746,
      32340746, 34090746, 34260746, 34840746, 36340746, 37050746, 37385746, 37635746,
      38590746, 38635746, 40340746, 40510746, 40800746, 41090746, 41760746, 43635746,
      46340746, 46590746, 47340746, 48010746, 50135746, 52840746, 53010746, 53590746,
      54260746, 56135746, 56340746, 56385746, 57340746, 59090746, 59260746, 59840746,
      60510746, 61340746, 62050746, 62385746, 62635746, 63590746, 63635746, 65340746,
      65800746, 68300746, 68635746, 69840746, 71340746, 71590746, 72340746, 73010746,
      73840746, 75135746, 76135746, 78010746, 78300746, 78590746, 79260746, 80135746,
      80800746, 81340746, 81385746, 82340746, 83840746, 84090746, 84260746, 84840746,
      86340746, 87050746, 87385746, 87635746, 90340746, 90510746, 90800746, 91090746,
      91760746, 93635746, 94840746, 96340746, 96590746, 97340746, 98010746] : List ℕ)
  have h8 := lift_failure fail 6 _ rs8 h7 (by decide +kernel)

  have hlarge := above_cutoff fail rs8 h8 (by decide +kernel)
  simp only [rs8, List.mem_append] at h8
  rcases h8 with (ha | hb) | hc
  · exact fail (h1 n hlarge ha)
  · exact fail (h2 n hlarge hb)
  · exact fail (h3 n hlarge hc)

end OMA.R_oeis_a217157_R1_H3_R1_H2_R1_H2_R1
