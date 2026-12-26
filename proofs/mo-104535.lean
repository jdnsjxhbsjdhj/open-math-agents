import OMAStatements.S_mo_104535

open OMA.S_mo_104535 Finset

theorem A {R : Type} [CommRing R] (a b : R) (r : ℕ) :
    ∑ j ∈ range (r + 1 + 1), a ^ j * b ^ (r + 1 - j) = b * ∑ j ∈ range (r + 1), a ^ j * b ^ (r - j) + a ^ (r + 1) := by
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [show r + 1 - j = r - j + 1 by have := mem_range.1 hj; omega, pow_succ]
  ring

theorem B {R : Type} [CommRing R] (a b : R) : ∀ r, heckeSeq (a + b) (a * b) r = ∑ j ∈ range (r + 1), a ^ j * b ^ (r - j)
  | 0 => by simp [heckeSeq]
  | 1 => by simp [heckeSeq, sum_range_succ, add_comm]
  | r + 2 => by
    rw [heckeSeq, B a b (r + 1), B a b r, A a b (r + 1), A]
    ring

theorem C (t q : ℤ) : ∀ r, q ∣ heckeSeq t q r - t ^ r
  | 0 => by simp [heckeSeq]
  | 1 => by simp [heckeSeq]
  | r + 2 => by
    obtain ⟨u, hu⟩ := C t q (r + 1)
    exact ⟨t * u - heckeSeq t q r, by rw [heckeSeq]; linear_combination t * hu⟩

theorem OMA.solution : type_of% @OMA.S_mo_104535.main := by
  refine ⟨fun R _ => B, C, fun t q r s => ?_, fun p m hp hm t ht r hr => ht (Int.Prime.dvd_pow' hp ((dvd_sub_right hr).1 ((dvd_pow_self _ (by omega)).trans (C t _ r))))⟩
  obtain ⟨u, hu⟩ := C t q (r + s)
  obtain ⟨v, hv⟩ := C t q r
  obtain ⟨w, hw⟩ := C t q s
  exact ⟨u - v * heckeSeq t q s - t ^ r * w, by linear_combination hu - heckeSeq t q s * hv - t ^ r * hw⟩
