import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1721 {b x y : ℕ} (bound : b ≤ 10140294951) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1721 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(7, 4), (7, 16), (16, 1), (16, 25), (28, 1), (28, 25), (31, 4), (31, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1721 10140294951 42 4196 100704 (-1479) 880 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1479) 880 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1479) 880 4196 4252 100704 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1753 {b x y : ℕ} (bound : b ≤ 10016512954) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1753 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 17), (0, 41), (7, 0), (7, 20), (7, 32), (7, 36), (12, 17), (12, 41), (15, 20), (15, 32), (16, 9), (16, 17), (16, 33), (16, 41), (28, 9), (28, 17), (28, 33), (28, 41), (31, 0), (31, 20), (31, 32), (31, 36), (39, 20), (39, 32)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1753 10016512954 42 4172 100128 (-295) 1728 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-295) 1728 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(0, 2), (1, 0), (1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-295) 1728 4172 4228 100128 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1777 {b x y : ℕ} (bound : b ≤ 9926120640) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1777 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(17, 16), (17, 28), (20, 7), (20, 31), (32, 7), (32, 31), (41, 16), (41, 28)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1777 9926120640 43 4152 99648 (-1265) 1248 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1265) 1248 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1265) 1248 4152 4208 99648 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1801 {b x y : ℕ} (bound : b ≤ 9837740424) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1801 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 32), (1, 44), (4, 23), (4, 47), (16, 23), (16, 47), (25, 32), (25, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1801 9837740424 43 4134 99216 (-649) 1680 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-649) 1680 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-649) 1680 4134 4190 99216 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1873 {b x y : ℕ} (bound : b ≤ 9583981855) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1873 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 7), (8, 31), (17, 4), (17, 40), (41, 4), (41, 40), (44, 7), (44, 31)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1873 9583981855 44 4080 97920 (-305) 1848 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-305) 1848 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-305) 1848 4080 4136 97920 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1889 {b x y : ℕ} (bound : b ≤ 9529787043) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1889 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(7, 4), (7, 16), (16, 1), (16, 25), (28, 1), (28, 25), (31, 4), (31, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1889 9529787043 44 4068 97632 (-1311) 1360 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1311) 1360 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1311) 1360 4068 4124 97632 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1913 {b x y : ℕ} (bound : b ≤ 9449913961) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1913 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 16), (1, 28), (4, 7), (4, 31), (16, 7), (16, 31), (25, 16), (25, 28)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1913 9449913961 44 4052 97248 (-1785) 688 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1785) 688 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1785) 688 4052 4108 97248 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1921 {b x y : ℕ} (bound : b ≤ 9423659621) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1921 ^ 2) : False := by
  let classes1 : List (ℤ × ℤ) := [(8, 7), (8, 31), (17, 4), (17, 40), (41, 4), (41, 40), (44, 7), (44, 31)]
  let classes2 : List (ℤ × ℤ) := [(8, 1), (8, 9), (8, 25), (8, 33), (15, 28), (15, 40), (20, 1), (20, 9), (20, 25), (20, 33), (23, 12), (23, 24), (23, 28), (23, 40), (24, 1), (24, 25), (36, 1), (36, 25), (39, 28), (39, 40), (47, 12), (47, 24), (47, 28), (47, 40)]
  let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_two 1921 9423659621 44 4046 97104 (-1121) 1560 (-671) 1800 classes1 classes2
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1121) 1560 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 1)] classes1 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-671) 1800 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 1), (2, 0), (2, 1)] classes2 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1121) 1560 4046 4102 97104 256 16 classes1 primes (by decide) (by decide) (by decide)
    decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-671) 1800 4046 4102 97104 256 16 classes2 primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1993 {b x y : ℕ} (bound : b ≤ 9195308451) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1993 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 8), (1, 20), (25, 8), (25, 20), (28, 23), (28, 47), (40, 23), (40, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1993 9195308451 45 3996 95904 (-1705) 1032 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1705) 1032 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1705) 1032 3996 4052 95904 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2017 {b x y : ℕ} (bound : b ≤ 9122220568) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2017 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 9), (4, 17), (4, 33), (4, 41), (7, 8), (7, 12), (7, 24), (7, 44), (15, 8), (15, 44), (24, 17), (24, 41), (31, 8), (31, 12), (31, 24), (31, 44), (36, 17), (36, 41), (39, 8), (39, 44), (40, 9), (40, 17), (40, 33), (40, 41)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2017 9122220568 45 3980 95520 (-1855) 792 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1855) 792 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 2), (1, 0), (1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1855) 792 3980 4036 95520 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2081 {b x y : ℕ} (bound : b ≤ 8934215990) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2081 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 23), (8, 47), (17, 8), (17, 20), (41, 8), (41, 20), (44, 23), (44, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2081 8934215990 46 3940 94560 (-1281) 1640 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1281) 1640 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1281) 1640 3940 3996 94560 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2089 {b x y : ℕ} (bound : b ≤ 8911391856) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2089 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 7), (0, 31), (9, 16), (9, 28), (17, 0), (17, 12), (17, 16), (17, 28), (20, 7), (20, 15), (20, 31), (20, 39), (32, 7), (32, 15), (32, 31), (32, 39), (33, 16), (33, 28), (36, 7), (36, 31), (41, 0), (41, 12), (41, 16), (41, 28)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2089 8911391856 46 3934 94416 (-1961) 720 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1961) 720 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(0, 1), (2, 0), (2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1961) 720 3934 3990 94416 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2113 {b x y : ℕ} (bound : b ≤ 8843784873) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2113 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(17, 16), (17, 28), (20, 7), (20, 31), (32, 7), (32, 31), (41, 16), (41, 28)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2113 8843784873 46 3920 94080 (-65) 2112 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-65) 2112 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-65) 2112 3920 3976 94080 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_2129 {b x y : ℕ} (bound : b ≤ 8799420261) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2129 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 1), (0, 25), (7, 0), (7, 4), (7, 16), (7, 36), (12, 1), (12, 25), (15, 4), (15, 16), (16, 1), (16, 9), (16, 25), (16, 33), (28, 1), (28, 9), (28, 25), (28, 33), (31, 0), (31, 4), (31, 16), (31, 36), (39, 4), (39, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2129 8799420261 47 3910 93840 (-1071) 1840 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1071) 1840 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(0, 1), (1, 0), (1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1071) 1840 3910 3966 93840 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

end OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3

set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro b k x y _ _ _ _ _ klo khi kpr _ _ _ _ _ hc he cut
  have tab : ∀ i : Fin 409, (∀ p ∈ (1721 + i.val).primeFactors, p % 8 = 1) →
      1721 + i.val ∈ [1721, 1753, 1777, 1801, 1873, 1889, 1913, 1921, 1993, 2017, 2081, 2089, 2113, 2129] := by decide +kernel
  have mem := tab ⟨k - 1721, by omega⟩ (by simpa [show 1721 + (k - 1721) = k by omega] using kpr)
  rw [show 1721 + (k - 1721) = k by omega] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_1721 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1721) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_1753 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1753) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_1777 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1777) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_1801 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1801) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_1873 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1873) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_1889 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1889) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_1913 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1913) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_1921 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1921) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_1993 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1993) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_2017 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2017) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_2081 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2081) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_2089 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2089) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_2113 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2113) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H3.no_cofactor_2129 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2129) (by decide)) hc he
