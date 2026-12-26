import OMAStatements.S_mo_285112

open OMA.S_mo_285112

theorem OMA.solution : type_of% @OMA.S_mo_285112.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    refine ⟨?_, ?_, ?_⟩
    · rw [HahnSeries.single_mul_single]
      simp [HahnSeries.single_zero_one]
    · intro n
      simp [formalRes, HahnSeries.coeff_single, eq_comm]
    · intro f
      simp [formalDerivCoeff]
  · intro d b
    constructor
    · simp only [kunnethDisc, Finset.sum_add_distrib]
      have h1 : ∑ m ∈ Finset.range (d + 2), (if hm : m ≤ d then b ⟨m, by omega⟩ else 0) =
          ∑ i : Fin (d + 1), b i := by
        rw [Finset.sum_range_succ, dif_neg (by omega), add_zero]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.isLt
        simp [hi]
      have h2 : ∑ m ∈ Finset.range (d + 2), (if hm : 1 ≤ m ∧ m - 1 ≤ d then b ⟨m - 1, by omega⟩ else 0) =
          ∑ i : Fin (d + 1), b i := by
        rw [Finset.sum_range_succ', dif_neg (by omega), add_zero]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.isLt
        simp [hi]
      rw [h1, h2, two_mul]
    · simp only [kunnethDisc, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (fun m => (-1 : ℤ) ^ m * (if hm : m ≤ d then b ⟨m, by omega⟩ else 0)),
          Finset.sum_range_succ' (fun m => (-1 : ℤ) ^ m * (if hm : 1 ≤ m ∧ m - 1 ≤ d then b ⟨m - 1, by omega⟩ else 0))]
      simp only [show ¬(d + 1 ≤ d) by omega, ↓reduceDIte, mul_zero, add_zero,
        show ¬(1 ≤ 0 ∧ 0 - 1 ≤ d) by omega]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmd : m ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      have h1 : m ≤ d := hmd
      have h2 : 1 ≤ m + 1 ∧ m + 1 - 1 ≤ d := by omega
      simp [h1, h2, pow_succ]
  · simp [kunnethDisc]
