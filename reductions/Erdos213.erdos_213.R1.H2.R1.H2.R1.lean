import OMAReductions.R_Erdos213_erdos_213_R1_H2_R1

/-!
Reduce the construction to a search over integers. The quadratic form
x² + D y² allows a common irrational height scale. Strict triangle and
Ptolemy inequalities detect degeneracies using only the distance table.
-/

namespace OMA.R_Erdos213_erdos_213_R1_H2_R1_H2_R1

/-- Geometric lemma. A collinear triple attains triangle equality, and
four points in cyclic order attain Ptolemy equality. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)) (d : Fin n → Fin n → ℕ),
    Function.Injective p → (∀ i j : Fin n, dist (p i) (p j) = (d i j : ℝ)) →
    ((∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      d i k < d i j + d j k) ∧
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      d i k * d j l < d i j * d k l + d i l * d j k)) →
    EuclideanGeometry.NonTrilinear (Set.range p) ∧
    (∀ Q : Set (EuclideanSpace ℝ (Fin 2)), Q ⊆ Set.range p ∧ Q.ncard = 4 →
      ¬ EuclideanGeometry.Cospherical Q)

/-- Diophantine core. Seek simultaneous square values of a positive
binary quadratic form on differences, with strict inequalities on their roots. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∃ (D : ℕ) (x y : Fin n → ℤ) (d : Fin n → Fin n → ℕ),
    0 < D ∧ (∀ i j : Fin n, i ≠ j → 0 < d i j) ∧
    (∀ i j : Fin n, (x i - x j)^2 + (D : ℤ) * (y i - y j)^2 = (d i j : ℤ)^2) ∧
    (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      d i k < d i j + d j k) ∧
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      d i k * d j l < d i j * d k l + d i l * d j k)

theorem main : H1 → H2 → OMA.R_Erdos213_erdos_213_R1_H2_R1.H2 := by
  intro geom arith n hn
  obtain ⟨D, x, y, d, _, pos, sq, ht, hp⟩ := arith n hn
  let p : Fin n → EuclideanSpace ℝ (Fin 2) :=
    fun i => !₂[(x i : ℝ), Real.sqrt D * (y i : ℝ)]
  have hd (i j : Fin n) : dist (p i) (p j) = (d i j : ℝ) := by
    have h : dist (p i) (p j) ^ 2 = (d i j : ℝ)^2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist (x i : ℝ) (x j : ℝ) ^ 2 +
        dist (Real.sqrt D * (y i : ℝ)) (Real.sqrt D * (y j : ℝ)) ^ 2 = _
      rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, ← mul_sub, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg D)]
      exact_mod_cast sq i j
    exact (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg _)).mp h
  have inj : Function.Injective p := by
    intro i j hij
    by_contra ne
    have h : 0 < dist (p i) (p j) := by
      rw [hd]
      exact_mod_cast pos i j ne
    simp [hij] at h
  obtain ⟨tri, circ⟩ := geom n p d inj hd ⟨ht, hp⟩
  refine ⟨Set.range p, Set.finite_range p, ?_, tri, circ, ?_⟩
  · rw [Set.ncard_range_of_injective inj, Nat.card_fin]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact ⟨(d i j : ℤ), by simp [hd]⟩

end OMA.R_Erdos213_erdos_213_R1_H2_R1_H2_R1
