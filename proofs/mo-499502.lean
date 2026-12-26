import OMAStatements.S_mo_499502
import Mathlib

namespace OMA.P_mo_499502

open OMA.S_mo_499502

lemma hopf_pullback (x u v : Fin 4 → ℝ)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1)
    (hu : x 0 * u 0 + x 1 * u 1 + x 2 * u 2 + x 3 * u 3 = 0)
    (hv : x 0 * v 0 + x 1 * v 1 + x 2 * v 2 + x 3 * v 3 = 0) :
    s2Area (hopfMap x) (dHopf x u) (dHopf x v) = -2 * hopfDAlpha u v := by
  have hident : s2Area (hopfMap x) (dHopf x u) (dHopf x v) =
      -4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 *
        (u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2) +
      4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) *
        ((x 0 * u 0 + x 1 * u 1 + x 2 * u 2 + x 3 * u 3) *
          (x 0 * v 1 - x 1 * v 0 + x 2 * v 3 - x 3 * v 2) -
         (x 0 * v 0 + x 1 * v 1 + x 2 * v 2 + x 3 * v 3) *
          (x 0 * u 1 - x 1 * u 0 + x 2 * u 3 - x 3 * u 2)) := by
    simp only [s2Area, hopfMap, dHopf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hident, hx, hu, hv]
  unfold hopfDAlpha; ring

lemma alpha_wedge_det (x u v w : Fin 4 → ℝ) :
    alphaWedgeDAlpha x u v w = 2 * (Matrix.of ![x, u, v, w]).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.det_fin_three,
    alphaWedgeDAlpha, hopfAlpha, hopfDAlpha]
  have hs0 : (Fin.succAbove (0 : Fin 4) 0 : Fin 4) = 1 := by decide
  have hs1 : (Fin.succAbove (0 : Fin 4) 1 : Fin 4) = 2 := by decide
  have hs2 : (Fin.succAbove (0 : Fin 4) 2 : Fin 4) = 3 := by decide
  have ht0 : (Fin.succAbove (1 : Fin 4) 0 : Fin 4) = 0 := by decide
  have ht1 : (Fin.succAbove (1 : Fin 4) 1 : Fin 4) = 2 := by decide
  have ht2 : (Fin.succAbove (1 : Fin 4) 2 : Fin 4) = 3 := by decide
  have hu0 : (Fin.succAbove (2 : Fin 4) 0 : Fin 4) = 0 := by decide
  have hu1 : (Fin.succAbove (2 : Fin 4) 1 : Fin 4) = 1 := by decide
  have hu2 : (Fin.succAbove (2 : Fin 4) 2 : Fin 4) = 3 := by decide
  have hv0 : (Fin.succAbove (3 : Fin 4) 0 : Fin 4) = 0 := by decide
  have hv1 : (Fin.succAbove (3 : Fin 4) 1 : Fin 4) = 1 := by decide
  have hv2 : (Fin.succAbove (3 : Fin 4) 2 : Fin 4) = 2 := by decide
  have hv3 : (3 : Fin 4).val = 3 := rfl
  have hf0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have hf1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
  have hf2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  simp only [hs0, hs1, hs2, ht0, ht1, ht2, hu0, hu1, hu2, hv0, hv1, hv2, hf0, hf1, hf2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, hv3]
  ring

lemma bezout3 (c₁ c₂ c₃ z : ℤ) :
    (∃ m₁ m₂ m₃ : ℤ, z = 2 * (m₁ * c₁ + m₂ * c₂ + m₃ * c₃)) ↔
      (2 * (Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) : ℤ)) ∣ z := by
  set g23 : ℕ := Nat.gcd c₂.natAbs c₃.natAbs
  set g : ℕ := Nat.gcd c₁.natAbs g23
  constructor
  · rintro ⟨m₁, m₂, m₃, rfl⟩
    have hd1 : (g : ℤ) ∣ c₁ := by
      exact_mod_cast (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left c₁.natAbs g23))
    have hd2 : (g : ℤ) ∣ c₂ := by
      exact_mod_cast (Int.ofNat_dvd_left.mpr
        ((Nat.gcd_dvd_right c₁.natAbs g23).trans (Nat.gcd_dvd_left c₂.natAbs c₃.natAbs)))
    have hd3 : (g : ℤ) ∣ c₃ := by
      exact_mod_cast (Int.ofNat_dvd_left.mpr
        ((Nat.gcd_dvd_right c₁.natAbs g23).trans (Nat.gcd_dvd_right c₂.natAbs c₃.natAbs)))
    exact mul_dvd_mul_left 2 (dvd_add (dvd_add (dvd_mul_of_dvd_right hd1 _)
      (dvd_mul_of_dvd_right hd2 _)) (dvd_mul_of_dvd_right hd3 _))
  · rintro ⟨q, rfl⟩
    have hbez23 : (g23 : ℤ) = (c₂.natAbs : ℤ) * Nat.gcdA c₂.natAbs c₃.natAbs +
        (c₃.natAbs : ℤ) * Nat.gcdB c₂.natAbs c₃.natAbs := Nat.gcd_eq_gcd_ab _ _
    have hbez1 : (g : ℤ) = (c₁.natAbs : ℤ) * Nat.gcdA c₁.natAbs g23 +
        (g23 : ℤ) * Nat.gcdB c₁.natAbs g23 := Nat.gcd_eq_gcd_ab _ _
    have hs1' : ∃ s : ℤ, (c₁.natAbs : ℤ) = s * c₁ := by
      rcases Int.natAbs_eq c₁ with h | h
      · exact ⟨1, by omega⟩
      · exact ⟨-1, by omega⟩
    have hs2 : ∃ s : ℤ, (c₂.natAbs : ℤ) = s * c₂ := by
      rcases Int.natAbs_eq c₂ with h | h
      · exact ⟨1, by omega⟩
      · exact ⟨-1, by omega⟩
    have hs3 : ∃ s : ℤ, (c₃.natAbs : ℤ) = s * c₃ := by
      rcases Int.natAbs_eq c₃ with h | h
      · exact ⟨1, by omega⟩
      · exact ⟨-1, by omega⟩
    rcases hs1' with ⟨s1, hs1eq⟩
    rcases hs2 with ⟨s2, hs2eq⟩
    rcases hs3 with ⟨s3, hs3eq⟩
    refine ⟨q * Nat.gcdA c₁.natAbs g23 * s1,
      q * Nat.gcdB c₁.natAbs g23 * Nat.gcdA c₂.natAbs c₃.natAbs * s2,
      q * Nat.gcdB c₁.natAbs g23 * Nat.gcdB c₂.natAbs c₃.natAbs * s3, ?_⟩
    have hg : (g : ℤ) =
        Nat.gcdA c₁.natAbs g23 * s1 * c₁ +
        Nat.gcdB c₁.natAbs g23 * Nat.gcdA c₂.natAbs c₃.natAbs * s2 * c₂ +
        Nat.gcdB c₁.natAbs g23 * Nat.gcdB c₂.natAbs c₃.natAbs * s3 * c₃ := by
      rw [hbez1, hbez23, hs1eq, hs2eq, hs3eq]; ring
    rw [hg]; ring

end OMA.P_mo_499502

open OMA.P_mo_499502 OMA.S_mo_499502 in
theorem OMA.solution : type_of% @OMA.S_mo_499502.main := by
  intro x u v w c₁ c₂ c₃ z
  refine ⟨?_, hopf_pullback x u v, alpha_wedge_det x u v w, ?_, bezout3 c₁ c₂ c₃ z, ?_, ?_, ?_⟩
  · simp [hopfMap]; ring
  · have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  · rintro rfl rfl rfl; simp
  · intro hor
    have hpos : 0 < Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) := by
      apply Nat.pos_of_ne_zero
      intro hz
      have h1 : c₁.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hz).1
      have h23 : Nat.gcd c₂.natAbs c₃.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hz).2
      have h2 : c₂.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h23).1
      have h3 : c₃.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h23).2
      rcases hor with h | h | h <;> exact h (Int.natAbs_eq_zero.mp (by assumption))
    omega
  · intro η dφ ω; ring
