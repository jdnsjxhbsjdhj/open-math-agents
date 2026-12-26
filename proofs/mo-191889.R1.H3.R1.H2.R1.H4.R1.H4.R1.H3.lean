import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2729 {b x y : ℕ} (bound : b ≤ 7457080144) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2729 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 1), (4, 25), (7, 28), (7, 40), (31, 28), (31, 40), (40, 1), (40, 25)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2729 7457080144 53 3600 86400 (-2679) 520 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2679) 520 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2679) 520 3600 3656 86400 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2753 {b x y : ℕ} (bound : b ≤ 7413677559) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2753 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 9), (8, 17), (8, 33), (8, 41), (15, 8), (15, 44), (20, 9), (20, 17), (20, 33), (20, 41), (23, 8), (23, 12), (23, 24), (23, 44), (24, 17), (24, 41), (36, 17), (36, 41), (39, 8), (39, 44), (47, 8), (47, 12), (47, 24), (47, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2753 7413677559 53 3588 86112 (-2655) 728 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2655) 728 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 2), (2, 0), (2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2655) 728 3588 3644 86112 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2777 {b x y : ℕ} (bound : b ≤ 7370901053) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2777 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 17), (8, 41), (20, 17), (20, 41), (23, 8), (23, 44), (47, 8), (47, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2777 7370901053 53 3578 85872 (-1095) 2552 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1095) 2552 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1095) 2552 3578 3634 85872 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2801 {b x y : ℕ} (bound : b ≤ 7328736298) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2801 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 4), (1, 40), (25, 4), (25, 40), (28, 7), (28, 31), (40, 7), (40, 31)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2801 7328736298 53 3568 85632 (-2001) 1960 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2001) 1960 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2001) 1960 3568 3624 85632 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2833 {b x y : ℕ} (bound : b ≤ 7273444312) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2833 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(23, 4), (23, 16), (32, 1), (32, 25), (44, 1), (44, 25), (47, 4), (47, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2833 7273444312 54 3554 85296 (-1775) 2208 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1775) 2208 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1775) 2208 3554 3610 85296 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2857 {b x y : ℕ} (bound : b ≤ 7232653744) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2857 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(17, 16), (17, 28), (20, 7), (20, 31), (32, 7), (32, 31), (41, 16), (41, 28)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2857 7232653744 54 3544 85056 (-2345) 1632 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2345) 1632 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2345) 1632 3544 3600 85056 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2897 {b x y : ℕ} (bound : b ≤ 7165923556) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2897 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 1), (4, 25), (7, 28), (7, 40), (31, 28), (31, 40), (40, 1), (40, 25)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2897 7165923556 54 3528 84672 (-975) 2728 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-975) 2728 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-975) 2728 3528 3584 84672 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2953 {b x y : ℕ} (bound : b ≤ 7075039515) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2953 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 8), (1, 20), (25, 8), (25, 20), (28, 23), (28, 47), (40, 23), (40, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2953 7075039515 55 3506 84144 (-2665) 1272 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2665) 1272 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2665) 1272 3506 3562 84144 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2969 {b x y : ℕ} (bound : b ≤ 7049598277) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2969 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(23, 20), (23, 32), (32, 17), (32, 41), (44, 17), (44, 41), (47, 20), (47, 32)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2969 7049598277 55 3500 84000 (-231) 2960 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-231) 2960 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-231) 2960 3500 3556 84000 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2993 {b x y : ℕ} (bound : b ≤ 7011861941) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2993 ^ 2) : False := by
  let classes1 : List (ℤ × ℤ) := [(4, 1), (4, 25), (7, 28), (7, 40), (31, 28), (31, 40), (40, 1), (40, 25)]
  let classes2 : List (ℤ × ℤ) := [(1, 4), (1, 40), (25, 4), (25, 40), (28, 7), (28, 31), (40, 7), (40, 31)]
  let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_two 2993 7011861941 55 3490 83760 (-2415) 1768 (-1425) 2632 classes1 classes2
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2415) 1768 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 1)] classes1 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1425) 2632 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 1)] classes2 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2415) 1768 3490 3546 83760 256 16 classes1 primes (by decide) (by decide) (by decide)
    decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1425) 2632 3490 3546 83760 256 16 classes2 primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_3001 {b x y : ℕ} (bound : b ≤ 6999395019) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 3001 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 7), (8, 31), (17, 4), (17, 40), (41, 4), (41, 40), (44, 7), (44, 31)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 3001 6999395019 55 3486 83664 (-2201) 2040 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2201) 2040 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2201) 2040 3486 3542 83664 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_3041 {b x y : ℕ} (bound : b ≤ 6937881658) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 3041 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 23), (8, 47), (17, 8), (17, 20), (41, 8), (41, 20), (44, 23), (44, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 3041 6937881658 56 3472 83328 (-3009) 440 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-3009) 440 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-3009) 440 3472 3528 83328 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_3049 {b x y : ℕ} (bound : b ≤ 6925740551) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 3049 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 7), (0, 31), (9, 16), (9, 28), (17, 0), (17, 12), (17, 16), (17, 28), (20, 7), (20, 15), (20, 31), (20, 39), (32, 7), (32, 15), (32, 31), (32, 39), (33, 16), (33, 28), (36, 7), (36, 31), (41, 0), (41, 12), (41, 16), (41, 28)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 3049 6925740551 56 3468 83232 (-1001) 2880 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1001) 2880 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(0, 1), (2, 0), (2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1001) 2880 3468 3524 83232 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_3089 {b x y : ℕ} (bound : b ≤ 6865822352) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 3089 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 7), (0, 31), (1, 0), (1, 12), (1, 16), (1, 28), (4, 7), (4, 15), (4, 31), (4, 39), (9, 16), (9, 28), (16, 7), (16, 15), (16, 31), (16, 39), (25, 0), (25, 12), (25, 16), (25, 28), (33, 16), (33, 28), (36, 7), (36, 31)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 3089 6865822352 56 3454 82896 (-2961) 880 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2961) 880 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(0, 1), (1, 0), (1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2961) 880 3454 3510 82896 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_3121 {b x y : ℕ} (bound : b ≤ 6818811035) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 3121 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(7, 20), (7, 32), (16, 17), (16, 41), (28, 17), (28, 41), (31, 20), (31, 32)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 3121 6818811035 56 3442 82608 (-79) 3120 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-79) 3120 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-79) 3120 3442 3498 82608 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_3137 {b x y : ℕ} (bound : b ≤ 6795605439) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 3137 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(7, 4), (7, 16), (16, 1), (16, 25), (28, 1), (28, 25), (31, 4), (31, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 3137 6795605439 57 3436 82464 (-3135) 112 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-3135) 112 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-3135) 112 3436 3492 82464 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_3169 {b x y : ℕ} (bound : b ≤ 6749780888) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 3169 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 8), (1, 20), (25, 8), (25, 20), (28, 23), (28, 47), (40, 23), (40, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 3169 6749780888 57 3424 82176 (-2881) 1320 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2881) 1320 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2881) 1320 3424 3480 82176 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_3209 {b x y : ℕ} (bound : b ≤ 6693573291) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 3209 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 23), (8, 47), (17, 8), (17, 20), (41, 8), (41, 20), (44, 23), (44, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 3209 6693573291 57 3410 81840 (-2409) 2120 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2409) 2120 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 9, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 7, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2409) 2120 3410 3466 81840 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

end OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3

set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro b k x y _ _ _ _ _ klo khi kpr _ _ _ _ _ hc he cut
  have tab : ∀ i : Fin 481, (∀ p ∈ (2729 + i.val).primeFactors, p % 8 = 1) →
      2729 + i.val ∈ [2729, 2753, 2777, 2801, 2833, 2857, 2897, 2953, 2969, 2993, 3001, 3041, 3049, 3089, 3121, 3137, 3169, 3209] := by decide +kernel
  have mem := tab ⟨k - 2729, by omega⟩ (by simpa [show 2729 + (k - 2729) = k by omega] using kpr)
  rw [show 2729 + (k - 2729) = k by omega] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_2729 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2729) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_2753 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2753) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_2777 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2777) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_2801 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2801) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_2833 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2833) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_2857 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2857) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_2897 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2897) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_2953 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2953) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_2969 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2969) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_2993 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2993) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_3001 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 3001) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_3041 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 3041) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_3049 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 3049) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_3089 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 3089) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_3121 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 3121) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_3137 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 3137) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_3169 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 3169) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.no_cofactor_3209 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 3209) (by decide)) hc he
