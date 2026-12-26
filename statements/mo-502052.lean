import Mathlib

/- Reduction of the embedding question to an open embedding U into R^6. The map G sends
(u, z) in R^6 x S^1 to (u_0, ..., u_4, exp(u_5) z) in R^7; it is smooth, injective on
R^6 x S^1 with a smooth inverse H on the open set W where (y_5, y_6) is nonzero, and W is
exactly its image. Composing with the inverse stereographic projection S, a diffeomorphism of
R^7 onto S^7 minus the north pole with smooth inverse T, gives: for every open U in R^6 the
product U x S^1 is diffeomorphic to an open subset of the round sphere S^7. -/
namespace OMA.S_mo_502052

/-- The unit circle in R^2. -/
def circ : Set (Fin 2 → ℝ) := {z | z 0 ^ 2 + z 1 ^ 2 = 1}

/-- The unit sphere S^7 in R^8. -/
def sph : Set (Fin 8 → ℝ) := {x | ∑ i, x i ^ 2 = 1}

/-- The open subset of R^7 where the last two coordinates do not both vanish. -/
def W : Set (Fin 7 → ℝ) := {y | y 5 ^ 2 + y 6 ^ 2 ≠ 0}

/-- The embedding of R^6 x S^1 into R^7. -/
noncomputable def G (p : (Fin 6 → ℝ) × (Fin 2 → ℝ)) : Fin 7 → ℝ :=
  ![p.1 0, p.1 1, p.1 2, p.1 3, p.1 4, Real.exp (p.1 5) * p.2 0, Real.exp (p.1 5) * p.2 1]

/-- Its inverse on W. -/
noncomputable def H (y : Fin 7 → ℝ) : (Fin 6 → ℝ) × (Fin 2 → ℝ) :=
  (![y 0, y 1, y 2, y 3, y 4, Real.log (y 5 ^ 2 + y 6 ^ 2) / 2],
    ![y 5 / Real.sqrt (y 5 ^ 2 + y 6 ^ 2), y 6 / Real.sqrt (y 5 ^ 2 + y 6 ^ 2)])

/-- Inverse stereographic projection from R^7 to S^7. -/
noncomputable def S (y : Fin 7 → ℝ) : Fin 8 → ℝ :=
  Fin.snoc (fun i => 2 * y i / (1 + ∑ j, y j ^ 2)) ((∑ j, y j ^ 2 - 1) / (∑ j, y j ^ 2 + 1))

/-- Stereographic projection from the north pole. -/
noncomputable def T (x : Fin 8 → ℝ) : Fin 7 → ℝ :=
  fun i => x (Fin.castSucc i) / (1 - x (Fin.last 7))

theorem main :
    (∀ p : (Fin 6 → ℝ) × (Fin 2 → ℝ), p.2 ∈ circ → G p ∈ W ∧ H (G p) = p) ∧
    (∀ y ∈ W, (H y).2 ∈ circ ∧ G (H y) = y) ∧
    IsOpen W ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H W ∧
    (∀ y, S y ∈ sph ∧ S y (Fin.last 7) ≠ 1 ∧ T (S y) = y) ∧
    (∀ x ∈ sph, x (Fin.last 7) ≠ 1 → S (T x) = x) ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T {x | x (Fin.last 7) ≠ 1} ∧
    (∀ U : Set (Fin 6 → ℝ), IsOpen U → ∃ O : Set (Fin 8 → ℝ), IsOpen O ∧
      ∀ x, (x ∈ O ∧ x ∈ sph) ↔
        ∃ p : (Fin 6 → ℝ) × (Fin 2 → ℝ), p.1 ∈ U ∧ p.2 ∈ circ ∧ S (G p) = x) := by
  sorry

end OMA.S_mo_502052
