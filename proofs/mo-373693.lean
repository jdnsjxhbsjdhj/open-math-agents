import OMAStatements.S_mo_373693
import Mathlib

open OMA.S_mo_373693

theorem OMA.solution : type_of% @OMA.S_mo_373693.main := by
  have hpow : ∀ (m k : ℕ) (i j : Fin m), (jordanShift m ^ k) i j = if j.val = i.val + k then 1 else 0 := by
    intro m k
    induction k with
    | zero =>
      intro i j; simp only [pow_zero, Matrix.one_apply, add_zero]
      by_cases hij : i = j
      · subst hij; simp
      · have : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        simp [hij, this]
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      by_cases hlt : i.val + k < m
      · rw [Finset.sum_eq_single ⟨i.val + k, hlt⟩]
        · rw [ih i ⟨i.val + k, hlt⟩]; simp only [↓reduceIte, one_mul, jordanShift, Matrix.of_apply]
          by_cases hj : j.val = i.val + (k + 1)
          · simp [hj, Nat.add_assoc]
          · have : j.val ≠ i.val + k + 1 := by omega
            simp [hj, this]
        · intro l _ hl
          rw [ih i l]
          have : l.val ≠ i.val + k := fun h => hl (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hne : j.val ≠ i.val + (k + 1) := by omega
        simp only [hne, ↓reduceIte]
        exact Finset.sum_eq_zero fun l _ => by
          rw [ih i l]
          have : l.val ≠ i.val + k := by omega
          simp [this]
  refine ⟨?_, hpow, ?_, ?_⟩
  · -- (1) Weight filtration W_0 <= W_1, gr_2 ~= gr_0, invariant cycles = ker N
    intro V _ _ N hN2
    have hle : LinearMap.range N ≤ LinearMap.ker N := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      exact congr_arg (fun f : V →ₗ[ℝ] V => f v) hN2
    refine ⟨hle, ⟨N.quotKerEquivRange⟩, fun v => ?_⟩
    rw [LinearMap.mem_ker]
    exact ⟨fun h => by simpa using h, fun h => by rw [h, add_zero]⟩
  · -- (2) Sharp nilpotency index of Jordan shift J_m
    intro m
    refine ⟨?_, fun hm h0 => ?_⟩
    · ext i j; rw [hpow m m i j]
      have : j.val ≠ i.val + m := by omega
      simp [this]
    · have h := congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨m - 1, by omega⟩
      rw [hpow m (m - 1) ⟨0, by omega⟩ ⟨m - 1, by omega⟩] at h
      simp at h
  · -- (3) SNC inclusion-exclusion for 2 and 3 finite sets
    intro α _ A B C
    have h2 : ∀ (X Y : Finset α), ((X ∪ Y).card : ℤ) = (X.card : ℤ) + (Y.card : ℤ) - ((X ∩ Y).card : ℤ) :=
      fun X Y => by
        have := Finset.card_union_add_card_inter X Y
        omega
    refine ⟨h2 A B, ?_⟩
    have h1 := h2 (A ∪ B) C
    have h3 := h2 A B
    have hdist : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
    have h4 := h2 (A ∩ C) (B ∩ C)
    have hinter : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
      ext x; simp only [Finset.mem_inter]; tauto
    rw [hdist] at h1
    rw [hinter] at h4
    omega
