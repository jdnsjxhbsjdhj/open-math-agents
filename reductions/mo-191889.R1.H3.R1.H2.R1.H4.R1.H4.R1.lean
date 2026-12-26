import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Cofactor tail (k >= 2137) and four-prime divisor split.

We exclude the next six cofactors (2137, 2153, 2161, 2273, 2281, 2297) using
the bit-parallel Gaussian grid sieve from the ancestor reduction, reducing the
squarefree norm bound from 8777445730 to 8288160935.

We then split the remaining space (k >= 2329, b <= 8288160935, omega(b) <= 4) into
four disjoint hypotheses:
- H1: omega(b) = 4 with every 3-prime divisor b / p >= 1520416 (all k >= 2329)
- H2: 2329 <= k <= 2713 with omega(b) <= 3 or some 3-prime divisor b / p < 1520416
- H3: 2729 <= k <= 3209 with omega(b) <= 3 or some 3-prime divisor b / p < 1520416
- H4: 3217 <= k (b <= 6682471684) with omega(b) <= 3 or some 3-prime divisor b / p < 1520416
-/

namespace OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1

/-- Four-prime norms whose 3-prime divisors all satisfy d >= 1520416 (for all k >= 2329). -/
def H1 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 8288160935 → b.primeFactors.card = 4 →
    (∀ p ∈ b.primeFactors, 1520416 ≤ b / p) →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → 2329 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- Cofactors 2329 through 2713 after eliminating large 4-prime divisors. -/
def H2 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 8288160935 →
    (b.primeFactors.card ≤ 3 ∨ ∃ p ∈ b.primeFactors, b / p < 1520416) →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → 2329 ≤ k → k ≤ 2713 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- Cofactors 2729 through 3209 after eliminating large 4-prime divisors. -/
def H3 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 7457080144 →
    (b.primeFactors.card ≤ 3 ∨ ∃ p ∈ b.primeFactors, b / p < 1520416) →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → 2729 ≤ k → k ≤ 3209 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- Remaining cofactors at least 3217 after eliminating large 4-prime divisors. -/
def H4 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 6682471684 →
    (b.primeFactors.card ≤ 3 ∨ ∃ p ∈ b.primeFactors, b / p < 1520416) →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → 3217 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

section Cofactors2137To2297

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_2137 {b x y : ℕ} (bound : b ≤ 8777445730) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2137 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 1), (8, 9), (8, 25), (8, 33), (15, 28), (15, 40), (20, 1), (20, 9), (20, 25), (20, 33), (23, 12), (23, 24), (23, 28), (23, 40), (24, 1), (24, 25), (36, 1), (36, 25), (39, 28), (39, 40), (47, 12), (47, 24), (47, 28), (47, 40)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2137 8777445730 47 3904 93696 (-455) 2088 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-455) 2088 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 1), (2, 0), (2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-455) 2088 3904 3960 93696 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_2153 {b x y : ℕ} (bound : b ≤ 8733905351) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2153 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 15), (8, 23), (8, 39), (8, 47), (9, 8), (9, 20), (12, 23), (12, 47), (17, 8), (17, 20), (17, 24), (17, 36), (24, 23), (24, 47), (33, 8), (33, 20), (41, 8), (41, 20), (41, 24), (41, 36), (44, 15), (44, 23), (44, 39), (44, 47)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2153 8733905351 47 3894 93456 (-585) 2072 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-585) 2072 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(0, 2), (2, 0), (2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-585) 2072 3894 3950 93456 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_2161 {b x y : ℕ} (bound : b ≤ 8712336811) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2161 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 17), (4, 41), (7, 8), (7, 44), (31, 8), (31, 44), (40, 17), (40, 41)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2161 8712336811 47 3890 93360 (-1711) 1320 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1711) 1320 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1711) 1320 3890 3946 93360 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_2273 {b x y : ℕ} (bound : b ≤ 8423738515) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2273 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(17, 32), (17, 44), (20, 23), (20, 47), (32, 23), (32, 47), (41, 32), (41, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2273 8423738515 48 3826 91824 (-2145) 752 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-2145) 752 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-2145) 752 3826 3882 91824 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_2281 {b x y : ℕ} (bound : b ≤ 8404030971) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2281 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 7), (0, 31), (9, 16), (9, 28), (17, 0), (17, 12), (17, 16), (17, 28), (20, 7), (20, 15), (20, 31), (20, 39), (32, 7), (32, 15), (32, 31), (32, 39), (33, 16), (33, 28), (36, 7), (36, 31), (41, 0), (41, 12), (41, 16), (41, 28)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2281 8404030971 48 3820 91680 (-1769) 1440 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1769) 1440 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(0, 1), (2, 0), (2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1769) 1440 3820 3876 91680 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_2297 {b x y : ℕ} (bound : b ≤ 8364959404) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 2297 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 1), (4, 9), (4, 25), (4, 33), (7, 12), (7, 24), (7, 28), (7, 40), (15, 28), (15, 40), (24, 1), (24, 25), (31, 12), (31, 24), (31, 28), (31, 40), (36, 1), (36, 25), (39, 28), (39, 40), (40, 1), (40, 9), (40, 25), (40, 33)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 2297 8364959404 48 3812 91488 (-1575) 1672 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1575) 1672 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(0, 1), (1, 0), (1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 8, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 7, 4), (37, 27, 7, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1575) 1672 3812 3868 91488 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

end Cofactors2137To2297

set_option maxRecDepth 16000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 b k x y blo _ hcard4 sq bpr k2137 kpr filters tri hx hxy hy hc he cut
  by_cases hlt0 : k < 2329
  · have tab : ∀ i : Fin 192, (∀ p ∈ (2137 + i.val).primeFactors, p % 8 = 1) →
        2137 + i.val ∈ [2137, 2153, 2161, 2273, 2281, 2297] := by decide +kernel
    have mem := tab ⟨k - 2137, by omega⟩ (by simpa [show 2137 + (k - 2137) = k by omega] using kpr)
    rw [show 2137 + (k - 2137) = k by omega] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_cofactor_2137 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2137) (by decide)) hc he
    · exact no_cofactor_2153 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2153) (by decide)) hc he
    · exact no_cofactor_2161 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2161) (by decide)) hc he
    · exact no_cofactor_2273 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2273) (by decide)) hc he
    · exact no_cofactor_2281 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2281) (by decide)) hc he
    · exact no_cofactor_2297 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 2297) (by decide)) hc he
  have hb2329 : b ≤ 8288160935 :=
    OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (show 2329 ≤ k by omega) (by decide)
  by_cases hw4 : b.primeFactors.card = 4 ∧ ∀ p ∈ b.primeFactors, 1520416 ≤ b / p
  · exact h1 b k x y blo hb2329 hw4.1 hw4.2 sq bpr (by omega) kpr filters tri hx hxy hy hc he cut
  have hstruct : b.primeFactors.card ≤ 3 ∨ ∃ p ∈ b.primeFactors, b / p < 1520416 := by
    by_cases hc4 : b.primeFactors.card = 4
    · right
      have hnot : ¬ ∀ p ∈ b.primeFactors, 1520416 ≤ b / p := fun hall => hw4 ⟨hc4, hall⟩
      push_neg at hnot
      exact hnot
    · left; omega
  by_cases hlt1 : k < 2729
  · have kle : k ≤ 2713 := by
      by_contra! hgt
      have gap : ∀ i : Fin 15, ¬ (∀ p ∈ (2714 + i.val).primeFactors, p % 8 = 1) := by decide +kernel
      exact gap ⟨k - 2714, by omega⟩ (by simpa [show 2714 + (k - 2714) = k by omega] using kpr)
    exact h2 b k x y blo hb2329 hstruct sq bpr (by omega) kle kpr filters tri hx hxy hy hc he cut
  by_cases hlt2 : k < 3217
  · have kle : k ≤ 3209 := by
      by_contra! hgt
      have gap : ∀ i : Fin 7, ¬ (∀ p ∈ (3210 + i.val).primeFactors, p % 8 = 1) := by decide +kernel
      exact gap ⟨k - 3210, by omega⟩ (by simpa [show 3210 + (k - 3210) = k by omega] using kpr)
    exact h3 b k x y blo (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (show 2729 ≤ k by omega) (by decide))
      hstruct sq bpr (by omega) kle kpr filters tri hx hxy hy hc he cut
  exact h4 b k x y blo (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (show 3217 ≤ k by omega) (by decide))
    hstruct sq bpr (by omega) kpr filters tri hx hxy hy hc he cut

end OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1
