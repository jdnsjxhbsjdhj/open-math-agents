import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1241 {b x y : ℕ} (bound : b ≤ 12610238874) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1241 ^ 2) : False := by
  let classes1 : List (ℤ × ℤ) := [(1, 4), (1, 40), (25, 4), (25, 40), (28, 7), (28, 31), (40, 7), (40, 31)]
  let classes2 : List (ℤ × ℤ) := [(8, 15), (8, 23), (8, 39), (8, 47), (9, 8), (9, 20), (12, 23), (12, 47), (17, 8), (17, 20), (17, 24), (17, 36), (24, 23), (24, 47), (33, 8), (33, 20), (41, 8), (41, 20), (41, 24), (41, 36), (44, 15), (44, 23), (44, 39), (44, 47)]
  let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_two 1241 12610238874 36 4680 112320 (-1209) 280 (-441) 1160 classes1 classes2
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1209) 280 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 1)] classes1 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-441) 1160 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(0, 2), (2, 0), (2, 2)] classes2 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1209) 280 4680 4736 112320 256 16 classes1 primes (by decide) (by decide) (by decide)
    decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-441) 1160 4680 4736 112320 256 16 classes2 primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1249 {b x y : ℕ} (bound : b ≤ 12556334464) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1249 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(7, 20), (7, 32), (16, 17), (16, 41), (28, 17), (28, 41), (31, 20), (31, 32)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1249 12556334464 36 4670 112080 (-799) 960 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-799) 960 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-799) 960 4670 4726 112080 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1289 {b x y : ℕ} (bound : b ≤ 12295208265) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1289 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 23), (0, 47), (9, 32), (9, 44), (17, 0), (17, 12), (17, 32), (17, 44), (20, 15), (20, 23), (20, 39), (20, 47), (32, 15), (32, 23), (32, 39), (32, 47), (33, 32), (33, 44), (36, 23), (36, 47), (41, 0), (41, 12), (41, 32), (41, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1289 12295208265 36 4622 110928 (-1161) 560 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1161) 560 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(0, 2), (2, 0), (2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1161) 560 4622 4678 110928 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1297 {b x y : ℕ} (bound : b ≤ 12244597593) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1297 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 1), (8, 9), (8, 25), (8, 33), (15, 28), (15, 40), (20, 1), (20, 9), (20, 25), (20, 33), (23, 12), (23, 24), (23, 28), (23, 40), (24, 1), (24, 25), (36, 1), (36, 25), (39, 28), (39, 40), (47, 12), (47, 24), (47, 28), (47, 40)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1297 12244597593 37 4612 110688 (-1295) 72 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1295) 72 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 1), (2, 0), (2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1295) 72 4612 4668 110688 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1321 {b x y : ℕ} (bound : b ≤ 12095837842) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1321 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 1), (8, 9), (8, 25), (8, 33), (15, 28), (15, 40), (20, 1), (20, 9), (20, 25), (20, 33), (23, 12), (23, 24), (23, 28), (23, 40), (24, 1), (24, 25), (36, 1), (36, 25), (39, 28), (39, 40), (47, 12), (47, 24), (47, 28), (47, 40)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1321 12095837842 37 4584 110016 (-1271) 360 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1271) 360 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 1), (2, 0), (2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1271) 360 4584 4640 110016 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1361 {b x y : ℕ} (bound : b ≤ 11857662480) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1361 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 4), (1, 40), (25, 4), (25, 40), (28, 7), (28, 31), (40, 7), (40, 31)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1361 11857662480 37 4538 108912 (-561) 1240 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-561) 1240 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-561) 1240 4538 4594 108912 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1409 {b x y : ℕ} (bound : b ≤ 11586808760) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1409 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 17), (8, 41), (20, 17), (20, 41), (23, 8), (23, 44), (47, 8), (47, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1409 11586808760 38 4486 107664 (-159) 1400 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-159) 1400 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-159) 1400 4486 4542 107664 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_1433 {b x y : ℕ} (bound : b ≤ 11457073718) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1433 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 7), (0, 31), (1, 0), (1, 12), (1, 16), (1, 28), (4, 7), (4, 15), (4, 31), (4, 39), (9, 16), (9, 28), (16, 7), (16, 15), (16, 31), (16, 39), (25, 0), (25, 12), (25, 16), (25, 28), (33, 16), (33, 28), (36, 7), (36, 31)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1433 11457073718 38 4460 107040 (-1305) 592 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1305) 592 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(0, 1), (1, 0), (1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1305) 592 4460 4516 107040 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

end OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H1

set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro b k x y _ _ _ _ _ klo khi kpr _ _ _ _ _ hc he cut
  have tab : ∀ i : Fin 193, (∀ p ∈ (1241 + i.val).primeFactors, p % 8 = 1) →
      1241 + i.val ∈ [1241, 1249, 1289, 1297, 1321, 1361, 1409, 1433] := by decide +kernel
  have mem := tab ⟨k - 1241, by omega⟩ (by simpa [show 1241 + (k - 1241) = k by omega] using kpr)
  rw [show 1241 + (k - 1241) = k by omega] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H1.no_cofactor_1241 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1241) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H1.no_cofactor_1249 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1249) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H1.no_cofactor_1289 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1289) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H1.no_cofactor_1297 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1297) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H1.no_cofactor_1321 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1321) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H1.no_cofactor_1361 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1361) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H1.no_cofactor_1409 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1409) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H4_R1_H1.no_cofactor_1433 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1433) (by decide)) hc he
