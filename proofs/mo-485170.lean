import OMAStatements.S_mo_485170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_485170.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d i hle
    constructor
    · rw [Int.modEq_iff_dvd]
      refine ⟨(i : ℤ) - (d : ℤ), ?_⟩
      omega
    · omega
  · intro m i hi b hsupp heq
    let j0 : Fin (m + 1) := ⟨i, by omega⟩
    let j1 : Fin (m + 1) := ⟨i + 1, by omega⟩
    have hne : j0 ≠ j1 := by
      intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
    have hsum : (∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val * (b j : ℤ)) =
        ∑ j ∈ ({j0, j1} : Finset (Fin (m + 1))), (-1 : ℤ) ^ j.val * (b j : ℤ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : j.val ≠ i := fun h ↦ hj.1 (Fin.ext h)
      have h2 : j.val ≠ i + 1 := fun h ↦ hj.2 (Fin.ext h)
      rw [hsupp j h1 h2]; simp
    rw [hsum, Finset.sum_pair hne]
    dsimp [j0, j1]
    rw [show b ⟨i, by omega⟩ = b ⟨i + 1, by omega⟩ from heq, pow_succ]
    ring
  · refine ⟨fun n ↦ (Nat.even_mul_succ_self n).two_dvd, rfl, rfl, ?_⟩
    intro R _ A
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
