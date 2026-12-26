import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_191889_R1_H3_R1_H2_R1_H1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_433 {b x y : ℕ} (bound : b ≤ 25443639690) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 433 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 8), (1, 20), (25, 8), (25, 20), (28, 23), (28, 47), (40, 23), (40, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 433 25443639690 21 6648 159552 (-145) 408 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-145) 408 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 10, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 8, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-145) 408 6648 6704 159552 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_449 {b x y : ℕ} (bound : b ≤ 24835539988) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 449 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 1), (4, 9), (4, 25), (4, 33), (7, 12), (7, 24), (7, 28), (7, 40), (15, 28), (15, 40), (24, 1), (24, 25), (31, 12), (31, 24), (31, 28), (31, 40), (36, 1), (36, 25), (39, 28), (39, 40), (40, 1), (40, 9), (40, 25), (40, 33)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 449 24835539988 22 6568 157632 (-351) 280 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-351) 280 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 1), (1, 0), (1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 8, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-351) 280 6568 6624 157632 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_457 {b x y : ℕ} (bound : b ≤ 24544849173) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 457 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 7), (8, 31), (17, 4), (17, 40), (41, 4), (41, 40), (44, 7), (44, 31)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 457 24544849173 22 6528 156672 (-425) 168 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-425) 168 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 8, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-425) 168 6528 6584 156672 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_521 {b x y : ℕ} (bound : b ≤ 22491203008) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 521 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 9), (8, 17), (8, 33), (8, 41), (15, 8), (15, 44), (20, 9), (20, 17), (20, 33), (20, 41), (23, 8), (23, 12), (23, 24), (23, 44), (24, 17), (24, 41), (36, 17), (36, 41), (39, 8), (39, 44), (47, 8), (47, 12), (47, 24), (47, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 521 22491203008 23 6250 150000 (-279) 440 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-279) 440 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 2), (2, 0), (2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 8, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-279) 440 6250 6306 150000 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_569 {b x y : ℕ} (bound : b ≤ 21207834396) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 569 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 1), (4, 25), (7, 28), (7, 40), (31, 28), (31, 40), (40, 1), (40, 25)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 569 21207834396 24 6068 145632 (-231) 520 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-231) 520 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 8, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-231) 520 6068 6124 145632 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_577 {b x y : ℕ} (bound : b ≤ 21011350089) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 577 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(23, 4), (23, 16), (32, 1), (32, 25), (44, 1), (44, 25), (47, 4), (47, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 577 21011350089 25 6040 144960 (-575) 48 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-575) 48 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 8, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-575) 48 6040 6096 144960 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

end OMA.P_mo_191889_R1_H3_R1_H2_R1_H1

set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R1.H1 := by
  intro b k x y _ _ _ _ klo khi kpr _ _ _ _ _ hc he cut
  have tab : ∀ i : Fin 145, (∀ p ∈ (433 + i.val).primeFactors, p % 8 = 1) →
      433 + i.val ∈ [433, 449, 457, 521, 569, 577] := by decide +kernel
  have mem := tab ⟨k - 433, by omega⟩ (by simpa [show 433 + (k - 433) = k by omega] using kpr)
  rw [show 433 + (k - 433) = k by omega] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H1.no_cofactor_433 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 433) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H1.no_cofactor_449 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 449) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H1.no_cofactor_457 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 457) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H1.no_cofactor_521 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 521) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H1.no_cofactor_569 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 569) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H1.no_cofactor_577 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 577) (by decide)) hc he
