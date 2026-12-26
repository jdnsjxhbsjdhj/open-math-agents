import OMAStatements.S_mo_135743
import Mathlib

open OMA.S_mo_135743

theorem OMA.solution : type_of% @OMA.S_mo_135743.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Filtration stability of homotopy defect, cocycles, and parametrix
    intro R _ M _ _ F d P hd hP
    refine ⟨?_, ?_, ?_⟩
    · intro k v hv
      have h1 : d (P v) ∈ F k := hd k (P v) (hP k v hv)
      have h2 : P (d v) ∈ F k := hP k (d v) (hd k v hv)
      exact (F k).sub_mem hv ((F k).add_mem h1 h2)
    · intro hdd k v hv
      refine ⟨hd k v hv, ?_⟩
      exact LinearMap.congr_fun hdd v
    · intro hhtpy k v hv hdv
      refine ⟨hP k v hv, ?_⟩
      have heq := LinearMap.congr_fun hhtpy v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hdv, map_zero,
        add_zero] at heq
      exact heq
  · -- (2) Annihilator filtration antitonicity and intertwining stability
    intro R _ L M N _ _ _ _ _ _ μ S₁ S₂ T Q
    refine ⟨fun hle a ha b hb => ha b (hle hb), fun hint a ha b hb => ?_⟩
    rw [hint b hb a, ha b hb, map_zero]
  · -- (3) 2x2 lower-triangular block inverse
    intro K _ a c d ha hd
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [low2] <;> field_simp [ha, hd] <;> ring
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [low2] <;> field_simp [ha, hd] <;> ring
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [low2] at hij ⊢
  · -- (4) n x n lower-triangular matrix closure
    intro R _ n A B
    refine ⟨?_, fun hA hB => ⟨?_, ?_⟩⟩
    · intro i j hij
      have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
      simp [Matrix.one_apply, hne]
    · intro i j hij
      simp [Matrix.add_apply, hA i j hij, hB i j hij]
    · intro i j hij
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i.val < k.val
      · simp [hA i k hik]
      · have hkj : k.val < j.val := by omega
        simp [hB k j hkj]
