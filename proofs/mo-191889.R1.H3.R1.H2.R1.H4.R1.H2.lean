import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1481 {b x y : ℕ} (bound : b ≤ 11208163615) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1481 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 16), (1, 28), (4, 7), (4, 31), (16, 7), (16, 31), (25, 16), (25, 28)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1481 11208163615 39 4412 105888 (-969) 1120 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-969) 1120 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-969) 1120 4412 4468 105888 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1489 {b x y : ℕ} (bound : b ≤ 11167981930) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1489 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 7), (8, 31), (17, 4), (17, 40), (41, 4), (41, 40), (44, 7), (44, 31)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1489 11167981930 39 4404 105696 (-689) 1320 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-689) 1320 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-689) 1320 4404 4460 105696 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1513 {b x y : ℕ} (bound : b ≤ 11049565883) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1513 ^ 2) : False := by
  let classes1 : List (ℤ × ℤ) := [(1, 8), (1, 20), (25, 8), (25, 20), (28, 23), (28, 47), (40, 23), (40, 47)]
  let classes2 : List (ℤ × ℤ) := [(4, 9), (4, 17), (4, 33), (4, 41), (7, 8), (7, 12), (7, 24), (7, 44), (15, 8), (15, 44), (24, 17), (24, 41), (31, 8), (31, 12), (31, 24), (31, 44), (36, 17), (36, 41), (39, 8), (39, 44), (40, 9), (40, 17), (40, 33), (40, 41)]
  let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_two 1513 11049565883 39 4380 105120 (-1225) 888 (-55) 1512 classes1 classes2
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1225) 888 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 2)] classes1 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-55) 1512 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 2), (1, 0), (1, 2)] classes2 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1225) 888 4380 4436 105120 256 16 classes1 primes (by decide) (by decide) (by decide)
    decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-55) 1512 4380 4436 105120 256 16 classes2 primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1553 {b x y : ℕ} (bound : b ≤ 10859009105) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1553 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 17), (0, 41), (12, 17), (12, 41), (15, 20), (15, 32), (23, 0), (23, 20), (23, 32), (23, 36), (32, 9), (32, 17), (32, 33), (32, 41), (39, 20), (39, 32), (44, 9), (44, 17), (44, 33), (44, 41), (47, 0), (47, 20), (47, 32), (47, 36)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1553 10859009105 40 4342 104208 (-495) 1472 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-495) 1472 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(0, 2), (2, 0), (2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-495) 1472 4342 4398 104208 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1601 {b x y : ℕ} (bound : b ≤ 10640865321) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1601 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(23, 20), (23, 32), (32, 17), (32, 41), (44, 17), (44, 41), (47, 20), (47, 32)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1601 10640865321 41 4300 103200 (-1599) 80 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1599) 80 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1599) 80 4300 4356 103200 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1609 {b x y : ℕ} (bound : b ≤ 10605564878) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1609 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(7, 20), (7, 32), (16, 17), (16, 41), (28, 17), (28, 41), (31, 20), (31, 32)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1609 10605564878 41 4292 103008 (-1591) 240 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1591) 240 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1591) 240 4292 4348 103008 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1649 {b x y : ℕ} (bound : b ≤ 10433356904) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1649 ^ 2) : False := by
  let classes1 : List (ℤ × ℤ) := [(23, 20), (23, 32), (32, 17), (32, 41), (44, 17), (44, 41), (47, 20), (47, 32)]
  let classes2 : List (ℤ × ℤ) := [(7, 4), (7, 16), (16, 1), (16, 25), (28, 1), (28, 25), (31, 4), (31, 16)]
  let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_two 1649 10433356904 41 4256 102144 (-1551) 560 (-399) 1600 classes1 classes2
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1551) 560 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(2, 2)] classes1 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-399) 1600 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(1, 1)] classes2 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1551) 560 4256 4312 102144 256 16 classes1 primes (by decide) (by decide) (by decide)
    decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-399) 1600 4256 4312 102144 256 16 classes2 primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1657 {b x y : ℕ} (bound : b ≤ 10399748310) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1657 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 1), (8, 9), (8, 25), (8, 33), (15, 28), (15, 40), (20, 1), (20, 9), (20, 25), (20, 33), (23, 12), (23, 24), (23, 28), (23, 40), (24, 1), (24, 25), (36, 1), (36, 25), (39, 28), (39, 40), (47, 12), (47, 24), (47, 28), (47, 40)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1657 10399748310 41 4250 102000 (-935) 1368 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-935) 1368 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 1), (2, 0), (2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-935) 1368 4250 4306 102000 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1681 {b x y : ℕ} (bound : b ≤ 10300524959) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1681 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 17), (0, 41), (7, 0), (7, 20), (7, 32), (7, 36), (12, 17), (12, 41), (15, 20), (15, 32), (16, 9), (16, 17), (16, 33), (16, 41), (28, 9), (28, 17), (28, 33), (28, 41), (31, 0), (31, 20), (31, 32), (31, 36), (39, 20), (39, 32)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1681 10300524959 42 4230 101520 (-1519) 720 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1519) 720 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(0, 2), (1, 0), (1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1519) 720 4230 4286 101520 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1697 {b x y : ℕ} (bound : b ≤ 10235677790) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1697 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 4), (1, 24), (1, 36), (1, 40), (9, 4), (9, 40), (12, 7), (12, 31), (24, 7), (24, 31), (25, 4), (25, 24), (25, 36), (25, 40), (28, 7), (28, 15), (28, 31), (28, 39), (33, 4), (33, 40), (40, 7), (40, 15), (40, 31), (40, 39)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1697 10235677790 42 4216 101184 (-1665) 328 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1665) 328 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(0, 1), (1, 0), (1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1665) 328 4216 4272 101184 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

end OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2

set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro b k x y _ _ _ _ _ klo khi kpr _ _ _ _ _ hc he cut
  have tab : ∀ i : Fin 217, (∀ p ∈ (1481 + i.val).primeFactors, p % 8 = 1) →
      1481 + i.val ∈ [1481, 1489, 1513, 1553, 1601, 1609, 1649, 1657, 1681, 1697] := by decide +kernel
  have mem := tab ⟨k - 1481, by omega⟩ (by simpa [show 1481 + (k - 1481) = k by omega] using kpr)
  rw [show 1481 + (k - 1481) = k by omega] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2.no_cofactor_1481 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1481) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2.no_cofactor_1489 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1489) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2.no_cofactor_1513 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1513) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2.no_cofactor_1553 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1553) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2.no_cofactor_1601 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1601) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2.no_cofactor_1609 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1609) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2.no_cofactor_1649 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1649) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2.no_cofactor_1657 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1657) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2.no_cofactor_1681 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1681) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H2.no_cofactor_1697 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1697) (by decide)) hc he
