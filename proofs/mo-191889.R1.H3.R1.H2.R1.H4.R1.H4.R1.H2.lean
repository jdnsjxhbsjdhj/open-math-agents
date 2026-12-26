import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2329 {b x y : ℕ} (bound : b ≤ 8288160935) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2329 ^ 2) : False := by
  let classes1 : List (ℤ × ℤ) := [(23, 4), (23, 16), (32, 1), (32, 25), (44, 1), (44, 25), (47, 4), (47, 16)]
  let classes2 : List (ℤ × ℤ) := [(0, 17), (0, 41), (7, 0), (7, 20), (7, 32), (7, 36), (12, 17), (12, 41), (15, 20), (15, 32), (16, 9), (16, 17), (16, 33), (16, 41), (28, 9), (28, 17), (28, 33), (28, 41), (31, 0), (31, 20), (31, 32), (31, 36), (39, 20), (39, 32)]
  let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_two 2329 8288160935 49 3794 91056 (-2279) 480 (-871) 2160 classes1 classes2
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2279) 480 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(2, 1)] classes1 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-871) 2160 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(0, 2), (1, 0), (1, 2)] classes2 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2279) 480 3794 3850 91056 256 16 classes1 primes (by decide) (by decide) (by decide)
    decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-871) 2160 3794 3850 91056 256 16 classes2 primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2377 {b x y : ℕ} (bound : b ≤ 8176203896) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2377 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 17), (4, 41), (7, 8), (7, 44), (31, 8), (31, 44), (40, 17), (40, 41)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2377 8176203896 49 3768 90432 (-1495) 1848 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1495) 1848 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1495) 1848 3768 3824 90432 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2393 {b x y : ℕ} (bound : b ≤ 8139718180) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2393 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 16), (1, 28), (4, 7), (4, 31), (16, 7), (16, 31), (25, 16), (25, 28)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2393 8139718180 49 3760 90240 (-345) 2368 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-345) 2368 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-345) 2368 3760 3816 90240 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2417 {b x y : ℕ} (bound : b ≤ 8085745495) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2417 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 15), (8, 23), (8, 39), (8, 47), (9, 8), (9, 20), (12, 23), (12, 47), (17, 8), (17, 20), (17, 24), (17, 36), (24, 23), (24, 47), (33, 8), (33, 20), (41, 8), (41, 20), (41, 24), (41, 36), (44, 15), (44, 23), (44, 39), (44, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2417 8085745495 50 3748 89952 (-2385) 392 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2385) 392 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(0, 2), (2, 0), (2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2385) 392 3748 3804 89952 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2441 {b x y : ℕ} (bound : b ≤ 8032658704) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2441 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(7, 4), (7, 16), (16, 1), (16, 25), (28, 1), (28, 25), (31, 4), (31, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2441 8032658704 50 3736 89664 (-759) 2320 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-759) 2320 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-759) 2320 3736 3792 89664 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2473 {b x y : ℕ} (bound : b ≤ 7963214671) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2473 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(23, 4), (23, 16), (32, 1), (32, 25), (44, 1), (44, 25), (47, 4), (47, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2473 7963214671 50 3720 89280 (-2135) 1248 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2135) 1248 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2135) 1248 3720 3776 89280 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2521 {b x y : ℕ} (bound : b ≤ 7861811089) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2521 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 1), (8, 9), (8, 25), (8, 33), (15, 28), (15, 40), (20, 1), (20, 9), (20, 25), (20, 33), (23, 12), (23, 24), (23, 28), (23, 40), (24, 1), (24, 25), (36, 1), (36, 25), (39, 28), (39, 40), (47, 12), (47, 24), (47, 28), (47, 40)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2521 7861811089 51 3696 88704 (-71) 2520 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-71) 2520 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 1), (2, 0), (2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-71) 2520 3696 3752 88704 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2593 {b x y : ℕ} (bound : b ≤ 7715596189) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2593 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(23, 4), (23, 16), (32, 1), (32, 25), (44, 1), (44, 25), (47, 4), (47, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2593 7715596189 51 3660 87840 (-2015) 1632 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2015) 1632 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2015) 1632 3660 3716 87840 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2609 {b x y : ℕ} (bound : b ≤ 7684019324) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2609 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 15), (8, 23), (8, 39), (8, 47), (9, 8), (9, 20), (12, 23), (12, 47), (17, 8), (17, 20), (17, 24), (17, 36), (24, 23), (24, 47), (33, 8), (33, 20), (41, 8), (41, 20), (41, 24), (41, 36), (44, 15), (44, 23), (44, 39), (44, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2609 7684019324 52 3654 87696 (-1809) 1880 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1809) 1880 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(0, 2), (2, 0), (2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1809) 1880 3654 3710 87696 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2617 {b x y : ℕ} (bound : b ≤ 7668351634) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2617 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 7), (8, 31), (17, 4), (17, 40), (41, 4), (41, 40), (44, 7), (44, 31)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2617 7668351634 52 3650 87600 (-2585) 408 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2585) 408 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2585) 408 3650 3706 87600 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2633 {b x y : ℕ} (bound : b ≤ 7637254476) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2633 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 23), (8, 47), (17, 8), (17, 20), (41, 8), (41, 20), (44, 23), (44, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2633 7637254476 52 3642 87408 (-1065) 2408 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1065) 2408 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1065) 2408 3642 3698 87408 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2657 {b x y : ℕ} (bound : b ≤ 7591194719) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2657 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(17, 32), (17, 44), (20, 23), (20, 47), (32, 23), (32, 47), (41, 32), (41, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2657 7591194719 52 3632 87168 (-2145) 1568 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2145) 1568 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2145) 1568 3632 3688 87168 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2689 {b x y : ℕ} (bound : b ≤ 7530849460) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2689 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(7, 20), (7, 32), (16, 17), (16, 41), (28, 17), (28, 41), (31, 20), (31, 32)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2689 7530849460 52 3616 86784 (-511) 2640 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-511) 2640 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-511) 2640 3616 3672 86784 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2713 {b x y : ℕ} (bound : b ≤ 7486370306) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2713 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 17), (4, 41), (7, 8), (7, 44), (31, 8), (31, 44), (40, 17), (40, 41)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2713 7486370306 53 3606 86544 (-2695) 312 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2695) 312 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2695) 312 3606 3662 86544 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

end OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2

set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro b k x y _ _ _ _ _ klo khi kpr _ _ _ _ _ hc he cut
  have tab : ∀ i : Fin 385, (∀ p ∈ (2329 + i.val).primeFactors, p % 8 = 1) →
      2329 + i.val ∈ [2329, 2377, 2393, 2417, 2441, 2473, 2521, 2593, 2609, 2617, 2633, 2657, 2689, 2713] := by decide +kernel
  have mem := tab ⟨k - 2329, by omega⟩ (by simpa [show 2329 + (k - 2329) = k by omega] using kpr)
  rw [show 2329 + (k - 2329) = k by omega] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2329 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2329) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2377 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2377) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2393 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2393) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2417 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2417) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2441 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2441) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2473 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2473) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2521 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2521) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2593 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2593) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2609 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2609) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2617 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2617) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2633 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2633) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2657 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2657) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2689 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2689) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2.no_cofactor_2713 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2713) (by decide)) hc he
