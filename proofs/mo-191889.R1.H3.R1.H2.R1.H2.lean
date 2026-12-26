import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_191889_R1_H3_R1_H2_R1_H2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_593 {b x y : ℕ} (bound : b ≤ 20631685335) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 593 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(17, 32), (17, 44), (20, 23), (20, 47), (32, 23), (32, 47), (41, 32), (41, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 593 20631685335 25 5986 143664 (-465) 368 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-465) 368 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 8, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-465) 368 5986 6042 143664 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_601 {b x y : ℕ} (bound : b ≤ 20448189116) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 601 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(23, 4), (23, 16), (32, 1), (32, 25), (44, 1), (44, 25), (47, 4), (47, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 601 20448189116 25 5960 143040 (-551) 240 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-551) 240 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-551) 240 5960 6016 143040 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_617 {b x y : ℕ} (bound : b ≤ 20093136061) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 617 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(17, 32), (17, 44), (20, 23), (20, 47), (32, 23), (32, 47), (41, 32), (41, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 617 20093136061 25 5908 141792 (-105) 608 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-105) 608 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-105) 608 5908 5964 141792 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_641 {b x y : ℕ} (bound : b ≤ 19588408310) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 641 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 23), (8, 47), (17, 8), (17, 20), (41, 8), (41, 20), (44, 23), (44, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 641 19588408310 26 5832 139968 (-609) 200 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-609) 200 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-609) 200 5832 5888 139968 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_673 {b x y : ℕ} (bound : b ≤ 18962450420) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 673 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 8), (1, 20), (25, 8), (25, 20), (28, 23), (28, 47), (40, 23), (40, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 673 18962450420 26 5738 137712 (-385) 552 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-385) 552 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-385) 552 5738 5794 137712 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_697 {b x y : ℕ} (bound : b ≤ 18524620330) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 697 ^ 2) : False := by
  let classes1 : List (ℤ × ℤ) := [(17, 16), (17, 28), (20, 7), (20, 31), (32, 7), (32, 31), (41, 16), (41, 28)]
  let classes2 : List (ℤ × ℤ) := [(23, 4), (23, 16), (32, 1), (32, 25), (44, 1), (44, 25), (47, 4), (47, 16)]
  let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_two 697 18524620330 27 5672 136128 (-185) 672 (-455) 528 classes1 classes2
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-185) 672 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(2, 1)] classes1 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-455) 528 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(2, 1)] classes2 <;> decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-185) 672 5672 5728 136128 256 16 classes1 primes (by decide) (by decide) (by decide)
    decide +kernel
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-455) 528 5672 5728 136128 256 16 classes2 primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_761 {b x y : ℕ} (bound : b ≤ 17470877955) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 761 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 1), (4, 25), (7, 28), (7, 40), (31, 28), (31, 40), (40, 1), (40, 25)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 761 17470877955 28 5508 132192 (-39) 760 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-39) 760 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-39) 760 5508 5564 132192 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem no_cofactor_769 {b x y : ℕ} (bound : b ≤ 17349499120) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 769 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 8), (1, 20), (25, 8), (25, 20), (28, 23), (28, 47), (40, 23), (40, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 769 17349499120 28 5490 131760 (-481) 600 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-481) 600 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-481) 600 5490 5546 131760 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

end OMA.P_mo_191889_R1_H3_R1_H2_R1_H2

set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R1.H2 := by
  intro b k x y _ _ _ _ klo khi kpr _ _ _ _ _ hc he cut
  have tab : ∀ i : Fin 177, (∀ p ∈ (593 + i.val).primeFactors, p % 8 = 1) →
      593 + i.val ∈ [593, 601, 617, 641, 673, 697, 761, 769] := by decide +kernel
  have mem := tab ⟨k - 593, by omega⟩ (by simpa [show 593 + (k - 593) = k by omega] using kpr)
  rw [show 593 + (k - 593) = k by omega] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H2.no_cofactor_593 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 593) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H2.no_cofactor_601 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 601) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H2.no_cofactor_617 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 617) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H2.no_cofactor_641 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 641) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H2.no_cofactor_673 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 673) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H2.no_cofactor_697 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 697) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H2.no_cofactor_761 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 761) (by decide)) hc he
  · exact OMA.P_mo_191889_R1_H3_R1_H2_R1_H2.no_cofactor_769 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 769) (by decide)) hc he
