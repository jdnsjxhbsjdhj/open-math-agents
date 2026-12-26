import OMAStatements.S_mo_361635
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_361635 Matrix

lemma reidx {m : ℕ} (c : Equiv.Perm (Fin m)) (f : Equiv.Perm (Fin m) → ℂ) :
    ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * f (σ * c)
      = ((Equiv.Perm.sign c : ℤ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * f σ := by
  rw [← Equiv.sum_comp (Equiv.mulRight c)
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) * f σ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign c) with h | h <;>
    simp [Equiv.Perm.sign_mul, h]

lemma trA4_zero {n : ℕ} (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ) : trA4 A = 0 := by
  have h := reidx (finRotate 4)
    (fun σ => (A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)).trace)
  have hs : Equiv.Perm.sign (finRotate 4) = -1 := by decide
  have e0 : finRotate 4 0 = 1 := by decide
  have e1 : finRotate 4 1 = 2 := by decide
  have e2 : finRotate 4 2 = 3 := by decide
  have e3 : finRotate 4 3 = 0 := by decide
  simp only [Equiv.Perm.mul_apply, hs, e0, e1, e2, e3] at h
  have h2 : ∀ σ : Equiv.Perm (Fin 4), (A (σ 1) * A (σ 2) * A (σ 3) * A (σ 0)).trace
      = (A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)).trace := fun σ => by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [h2] at h
  unfold trA4
  push_cast at h
  linear_combination h / 2

lemma dCS_eq {n : ℕ} (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (DA : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (DDA : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (H : ∀ k i j, DDA k i j = DDA i k j) : dCS A DA DDA = trF2 A DA := by
  have h4 := trA4_zero A
  -- second derivative term
  have hD := reidx (Equiv.swap (0 : Fin 4) 2)
    (fun σ => (A (σ 1) * DDA (σ 0) (σ 2) (σ 3)).trace)
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 2) = -1 := by decide
  have s0 : Equiv.swap (0 : Fin 4) 2 0 = 2 := by decide
  have s1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have s2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
  have s3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  simp only [Equiv.Perm.mul_apply, hs, s0, s1, s2, s3] at hD
  simp only [fun σ : Equiv.Perm (Fin 4) => H (σ 2) (σ 0) (σ 3)] at hD
  -- cubic terms
  let c : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  have c0 : c 0 = 0 := by decide
  have c1 : c 1 = 2 := by decide
  have c2 : c 2 = 3 := by decide
  have c3 : c 3 = 1 := by decide
  have cs : Equiv.Perm.sign c = 1 := by decide
  let d : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have d0 : d 0 = 2 := by decide
  have d1 : d 1 = 3 := by decide
  have d2 : d 2 = 0 := by decide
  have d3 : d 3 = 1 := by decide
  have ds : Equiv.Perm.sign d = 1 := by decide
  have h1 := reidx c (fun σ => (DA (σ 0) (σ 1) * A (σ 2) * A (σ 3)).trace)
  have h2 := reidx c (fun σ => (DA (σ 0) (σ 2) * A (σ 3) * A (σ 1)).trace)
  have h3 := reidx d (fun σ => (DA (σ 0) (σ 1) * A (σ 2) * A (σ 3)).trace)
  simp only [Equiv.Perm.mul_apply, cs, c0, c1, c2, c3] at h1 h2
  simp only [Equiv.Perm.mul_apply, ds, d0, d1, d2, d3] at h3
  have t1 : ∀ σ : Equiv.Perm (Fin 4), (A (σ 1) * DA (σ 0) (σ 2) * A (σ 3)).trace
      = (DA (σ 0) (σ 2) * A (σ 3) * A (σ 1)).trace := fun σ => by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have t2 : ∀ σ : Equiv.Perm (Fin 4), (A (σ 1) * A (σ 2) * DA (σ 0) (σ 3)).trace
      = (DA (σ 0) (σ 3) * A (σ 1) * A (σ 2)).trace := fun σ => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have t3 : ∀ σ : Equiv.Perm (Fin 4), (A (σ 0) * A (σ 1) * DA (σ 2) (σ 3)).trace
      = (DA (σ 2) (σ 3) * A (σ 0) * A (σ 1)).trace := fun σ => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  unfold trA4 at h4
  unfold dCS trF2
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, t1, t2, t3, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ (2 / 3 : ℂ), ← Finset.mul_sum]
  push_cast at hD h1 h2 h3
  linear_combination hD / (-2) * (-1) + (2 / 3) * h1 + (2 / 3) * (h1 + h2) - h3 - h4

lemma cs3_eq {n : ℕ} (θ : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (Dθ : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (H : ∀ i j, Dθ i j - Dθ j i = -(θ i * θ j - θ j * θ i)) :
    cs3 θ Dθ = -(1 / 3 : ℂ) * wzw3 θ := by
  have hs : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  have s0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have s2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have h := reidx (Equiv.swap (1 : Fin 3) 2)
    (fun σ => (θ (σ 0) * (Dθ (σ 1) (σ 2) + θ (σ 1) * θ (σ 2))).trace)
  simp only [Equiv.Perm.mul_apply, hs, s0, s1, s2] at h
  have e : ∀ i j, Dθ i j + θ i * θ j = Dθ j i + θ j * θ i := fun i j => by
    have := H i j
    rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel
  simp only [fun σ : Equiv.Perm (Fin 3) => e (σ 2) (σ 1)] at h
  unfold cs3 wzw3
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ (2 / 3 : ℂ), ← Finset.mul_sum] at h ⊢
  push_cast at h
  linear_combination h / 2

lemma wzw : wzw3 su2Basis = 12 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
    {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  unfold wzw3
  rw [hu]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp [Equiv.swap_apply_def, su2Basis, Matrix.trace_fin_two, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap]
  norm_num

end OMA_Helpers

open OMA.S_mo_361635 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_361635.main := by
  intro n A DA DDA θ Dθ g α
  refine ⟨trA4_zero A, dCS_eq A DA DDA, cs3_eq θ Dθ, ?_, ⟨?_, ?_, wzw, ?_⟩, ?_⟩
  · unfold trF2
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    generalize DA (σ 0) (σ 1) + A (σ 0) * A (σ 1) = X
    generalize DA (σ 2) (σ 3) + A (σ 2) * A (σ 3) = Y
    have hg : g.1 * g⁻¹.1 = 1 := g.mul_inv
    have : g⁻¹.1 * X * g.1 * (g⁻¹.1 * Y * g.1) = g⁻¹.1 * (X * Y * g.1) := by
      calc _ = g⁻¹.1 * X * (g.1 * g⁻¹.1) * Y * g.1 := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hg]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, hg, Matrix.mul_one]
  · intro a
    fin_cases a <;> refine ⟨?_, ?_⟩ <;>
      first
      | (ext i j; fin_cases i <;> fin_cases j <;> simp [su2Basis])
      | simp [su2Basis, Matrix.trace_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [su2Basis]
  · rw [wzw]; ring
  · constructor
    · intro h
      have h1 := h 1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, ?_⟩
      have hp := Complex.two_pi_I_ne_zero
      have : (α : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hp
        push_cast at hk
        linear_combination hk
      exact_mod_cast this
    · rintro ⟨k, rfl⟩ m
      rw [Complex.exp_eq_one_iff]
      exact ⟨k * m, by push_cast; ring⟩
