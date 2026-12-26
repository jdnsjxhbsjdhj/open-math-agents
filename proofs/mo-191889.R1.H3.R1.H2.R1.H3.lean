import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_191889_R1_H3_R1_H2_R1_H3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_809 {b x y : ℕ} (bound : b ≤ 16772796842) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 809 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 1), (4, 25), (7, 28), (7, 40), (31, 28), (31, 40), (40, 1), (40, 25)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 809 16772796842 29 5398 129552 (-759) 280 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-759) 280 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-759) 280 5398 5454 129552 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_857 {b x y : ℕ} (bound : b ≤ 16140511236) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 857 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 4), (1, 40), (25, 4), (25, 40), (28, 7), (28, 31), (40, 7), (40, 31)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 857 16140511236 30 5294 127056 (-825) 232 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-825) 232 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-825) 232 5294 5350 127056 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_881 {b x y : ℕ} (bound : b ≤ 15846033223) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 881 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 23), (0, 47), (9, 32), (9, 44), (17, 0), (17, 12), (17, 32), (17, 44), (20, 15), (20, 23), (20, 39), (20, 47), (32, 15), (32, 23), (32, 39), (32, 47), (33, 32), (33, 44), (36, 23), (36, 47), (41, 0), (41, 12), (41, 32), (41, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 881 15846033223 30 5246 125904 (-369) 800 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-369) 800 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(0, 2), (2, 0), (2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-369) 800 5246 5302 125904 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_929 {b x y : ℕ} (bound : b ≤ 15295394815) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 929 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 23), (8, 47), (17, 8), (17, 20), (41, 8), (41, 20), (44, 23), (44, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 929 15295394815 31 5154 123696 (-129) 920 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-129) 920 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-129) 920 5154 5210 123696 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_937 {b x y : ℕ} (bound : b ≤ 15208210224) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 937 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(23, 4), (23, 16), (32, 1), (32, 25), (44, 1), (44, 25), (47, 4), (47, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 937 15208210224 31 5140 123360 (-215) 912 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-215) 912 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-215) 912 5140 5196 123360 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_953 {b x y : ℕ} (bound : b ≤ 15037509014) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 953 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 17), (8, 41), (20, 17), (20, 41), (23, 8), (23, 44), (47, 8), (47, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 953 15037509014 31 5110 122640 (-615) 728 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-615) 728 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-615) 728 5110 5166 122640 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_977 {b x y : ℕ} (bound : b ≤ 14790225378) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 977 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 15), (8, 23), (8, 39), (8, 47), (9, 8), (9, 20), (12, 23), (12, 47), (17, 8), (17, 20), (17, 24), (17, 36), (24, 23), (24, 47), (33, 8), (33, 20), (41, 8), (41, 20), (41, 24), (41, 36), (44, 15), (44, 23), (44, 39), (44, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 977 14790225378 32 5068 121632 (-945) 248 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-945) 248 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(0, 2), (2, 0), (2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-945) 248 5068 5124 121632 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1009 {b x y : ℕ} (bound : b ≤ 14475838312) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1009 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 17), (4, 41), (7, 8), (7, 44), (31, 8), (31, 44), (40, 17), (40, 41)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1009 14475838312 32 5014 120336 (-559) 840 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-559) 840 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-559) 840 5014 5070 120336 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1033 {b x y : ℕ} (bound : b ≤ 14250746677) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1033 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(7, 20), (7, 32), (16, 17), (16, 41), (28, 17), (28, 41), (31, 20), (31, 32)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1033 14250746677 33 4976 119424 (-1015) 192 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1015) 192 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1015) 192 4976 5032 119424 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1049 {b x y : ℕ} (bound : b ≤ 14105468290) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1049 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 17), (0, 41), (12, 17), (12, 41), (15, 20), (15, 32), (23, 0), (23, 20), (23, 32), (23, 36), (32, 9), (32, 17), (32, 33), (32, 41), (39, 20), (39, 32), (44, 9), (44, 17), (44, 33), (44, 41), (47, 0), (47, 20), (47, 32), (47, 36)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1049 14105468290 33 4950 118800 (-999) 320 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-999) 320 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(0, 2), (2, 0), (2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-999) 320 4950 5006 118800 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

end OMA.P_mo_191889_R1_H3_R1_H2_R1_H3

set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R1.H3 := by
  intro b k x y _ _ _ _ klo khi kpr _ _ _ _ _ hc he cut
  have tab : ∀ i : Fin 241, (∀ p ∈ (809 + i.val).primeFactors, p % 8 = 1) →
      809 + i.val ∈ [809, 857, 881, 929, 937, 953, 977, 1009, 1033, 1049] := by decide +kernel
  have mem := tab ⟨k - 809, by omega⟩ (by simpa [show 809 + (k - 809) = k by omega] using kpr)
  rw [show 809 + (k - 809) = k by omega] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H3.no_cofactor_809 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 809) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H3.no_cofactor_857 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 857) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H3.no_cofactor_881 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 881) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H3.no_cofactor_929 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 929) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H3.no_cofactor_937 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 937) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H3.no_cofactor_953 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 953) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H3.no_cofactor_977 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 977) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H3.no_cofactor_1009 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1009) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H3.no_cofactor_1033 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1033) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H3.no_cofactor_1049 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1049) (by decide)) hc he
