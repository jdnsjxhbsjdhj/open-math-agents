import OMAStatements.S_mo_259468
import Mathlib

open OMA.S_mo_259468 in
theorem OMA_Helpers.killing (X Y : gl2) :
    killingForm ℂ gl2 X Y = 4 * (X * Y).trace - 2 * (X.trace * Y.trace) := by
  rw [killingForm_apply_apply,
    LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin 2) (Fin 2))]
  simp [Matrix.trace, Fintype.sum_prod_type, LinearMap.toMatrix_apply,
    Matrix.stdBasis_eq_single, Matrix.mul_apply, LieRing.of_associative_ring_bracket,
    Matrix.single, Matrix.stdBasis, Fin.sum_univ_two]
  ring

open OMA.S_mo_259468 in
theorem OMA_Helpers.forms (B : LinearMap.BilinForm ℂ gl2)
    (h : ∀ x y z : gl2, B (x * y - y * x) z = B x (y * z - z * y))
    (s : ∀ x y : gl2, B x y = B y x) :
    ∃ a b : ℂ, ∀ X Y : gl2, B X Y = a * (X * Y).trace + b * (X.trace * Y.trace) := by
  obtain ⟨E, hE⟩ : ∃ E : Fin 2 → Fin 2 → gl2, E = fun i j => Matrix.single i j 1 := ⟨_, rfl⟩
  have hm : ∀ i j k l, E i j * E k l = if j = k then E i l else 0 := by
    intro i j k l
    subst hE
    split_ifs with hjk
    · subst hjk; simp
    · simp [hjk]
  have hX : ∀ X : gl2, X = X 0 0 • E 0 0 + X 0 1 • E 0 1 + X 1 0 • E 1 0 + X 1 1 • E 1 1 := by
    intro X
    subst hE
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  have h1 := h (E 0 0) (E 0 1) (E 0 1)
  have h2 := h (E 1 1) (E 1 0) (E 1 0)
  have h3 := h (E 0 0) (E 0 1) (E 0 0)
  have h4 := h (E 1 1) (E 1 0) (E 1 1)
  have h5 := h (E 1 1) (E 0 1) (E 1 1)
  have h6 := h (E 0 0) (E 1 0) (E 0 0)
  have h7 := h (E 0 1) (E 1 0) (E 0 0)
  have h8 := h (E 0 1) (E 1 0) (E 1 1)
  have s1 := s (E 0 0) (E 0 1)
  have s2 := s (E 0 0) (E 1 0)
  have s3 := s (E 0 0) (E 1 1)
  have s4 := s (E 0 1) (E 1 0)
  have s5 := s (E 0 1) (E 1 1)
  have s6 := s (E 1 0) (E 1 1)
  simp [hm] at h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨B (E 0 1) (E 1 0), B (E 0 0) (E 1 1), fun X Y => ?_⟩
  have e1 : B (E 0 1) (E 0 0) = 0 := by grind
  have e2 : B (E 1 0) (E 0 0) = 0 := by grind
  have e3 : B (E 0 1) (E 1 1) = 0 := by grind
  have e4 : B (E 1 0) (E 1 1) = 0 := by grind
  have e5 : B (E 0 0) (E 0 0) = B (E 0 1) (E 1 0) + B (E 0 0) (E 1 1) := by grind
  have e6 : B (E 1 1) (E 1 1) = B (E 0 1) (E 1 0) + B (E 0 0) (E 1 1) := by grind
  conv_lhs => rw [hX X, hX Y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h1, h2, s1, s2, ← s3, ← s4, ← s5, ← s6, e1, e2, e3, e4, e5, e6,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_259468.main := by
  refine ⟨OMA_Helpers.killing, OMA_Helpers.forms, ?_, ?_, ?_, ?_⟩
  · intro a b x y z
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]
    ring
  · intro a b
    constructor
    · intro h
      have := h (Matrix.single 0 0 1)
      simp [Matrix.trace, Matrix.single] at this
      linear_combination this
    · intro h Y
      simp only [one_mul, Matrix.trace_one, Fintype.card_fin]
      push_cast
      linear_combination Y.trace * h
  · intro Y
    rw [OMA_Helpers.killing]
    simp only [one_mul, Matrix.trace_one, Fintype.card_fin]
    push_cast
    ring
  · intro X Y hX hY
    rw [OMA_Helpers.killing, hX, hY]
    ring
