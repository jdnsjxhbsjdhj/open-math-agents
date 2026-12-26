import OMAReductions.R_optimal_qutrit_projective_simulability_R1
import Mathlib

-- Credit: @longvvy

open Matrix OMA.S_optimal_qutrit_projective_simulability
open scoped ComplexOrder

-- Cut the sorted spectrum at each of the four gaps, including the two endpoints.
private lemma spectralCuts (μ : Fin 3 → ℝ) (lo : ∀ i, 0 ≤ μ i) (hi : ∀ i, μ i ≤ 1) :
    ∃ (p : Fin 4 → ℝ) (q : Fin 4 → Fin 3 → ℂ),
      (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
      (∀ l, star (q l) = q l ∧ q l * q l = q l) ∧
      (fun i => (μ i : ℂ)) = ∑ l, (p l : ℂ) • q l := by
  let σ := Tuple.sort μ
  let x := μ ∘ σ
  have hx : Monotone x := Tuple.monotone_sort μ
  let p : Fin 4 → ℝ := ![x 0, x 1 - x 0, x 2 - x 1, 1 - x 2]
  let q (l : Fin 4) (i : Fin 3) : ℂ := if l.val ≤ (σ.symm i).val then 1 else 0
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩
  · intro l
    fin_cases l
    · exact lo (σ 0)
    · exact sub_nonneg.mpr (hx (show (0 : Fin 3) ≤ 1 by decide))
    · exact sub_nonneg.mpr (hx (show (1 : Fin 3) ≤ 2 by decide))
    · exact sub_nonneg.mpr (hi (σ 2))
  · simp [p, Fin.sum_univ_four]
  · intro l
    constructor <;> funext i <;> by_cases h : l.val ≤ (σ.symm i).val <;> simp [q, h]
  · funext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [Fin.sum_univ_four, show p 2 = x 2 - x 1 from rfl]
    fin_cases j <;> norm_num [q, p, x]
    rfl

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

-- The complementary effect is positive in the same eigenbasis.
private lemma eigenvalueUpper {A : Mat3} (h : A.IsHermitian) (hc : (1 - A).PosSemidef)
    (i : Fin 3) : h.eigenvalues i ≤ 1 := by
  have hd : (Unitary.conjStarAlgAut ℂ _ (star h.eigenvectorUnitary) (1 - A)).PosSemidef := by
    rw [Unitary.conjStarAlgAut_star_apply]
    exact hc.conjTranspose_mul_mul_same _
  rw [map_sub, map_one, h.conjStarAlgAut_star_eigenvectorUnitary] at hd
  have hi := hd.diag_nonneg (i := i)
  rw [Matrix.sub_apply, one_apply_eq, diagonal_apply_eq, Function.comp_apply] at hi
  change (0 : ℂ) ≤ 1 - (h.eigenvalues i : ℂ) at hi
  exact_mod_cast sub_nonneg.mp hi

theorem OMA.solution : OMA.R_optimal_qutrit_projective_simulability_R1.H1 := by
  intro E hE hsum
  rw [Fin.sum_univ_two] at hsum
  let M (a : Fin 2) : Mat3 :=
    (c : ℂ) • E a + ((1 - c : ℝ) : ℂ) • (((E a).trace / 3) • (1 : Mat3))
  have hM (a : Fin 2) : (M a).PosSemidef := by
    have hcos := Real.cos_pos_of_mem_Ioo (x := Real.pi / 9)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hc : 0 ≤ c := by unfold c; linarith
    have hc' : 0 ≤ 1 - c := by unfold c; linarith [Real.cos_le_one (Real.pi / 9)]
    have ht : 0 ≤ (E a).trace / 3 := by
      obtain ⟨r, hr, he⟩ := RCLike.nonneg_iff_exists_ofReal.mp (hE a).trace_nonneg
      rw [← he]
      simpa using (Complex.zero_le_real.mpr (div_nonneg hr (by norm_num : (0 : ℝ) ≤ 3)))
    exact ((hE a).smul (Complex.zero_le_real.mpr hc)).add
      ((PosSemidef.one.smul ht).smul (Complex.zero_le_real.mpr hc'))
  have hcomp : M 1 = 1 - M 0 := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    unfold M
    have htr : (1 : Mat3).trace / 3 = 1 := by simp [Matrix.trace_one]
    rw [add_add_add_comm, ← smul_add, hsum, ← smul_add, ← add_smul, ← add_div,
      ← trace_add, hsum, htr, one_smul, ← add_smul]
    simp
  have h := (hM 0).isHermitian
  obtain ⟨p, q, hp, hp1, hq, hmix⟩ := spectralCuts h.eigenvalues (hM 0).eigenvalues_nonneg
    (eigenvalueUpper h (hcomp ▸ hM 1))
  let D : (Fin 3 → ℂ) →⋆ₐ[ℂ] Mat3 :=
    { diagonalAlgHom ℂ with map_star' := fun v => (diagonal_conjTranspose v).symm }
  let F := (Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary).toStarAlgHom.comp D
  let Q (l : Fin 4) := F (q l)
  have hstar (l) : (Q l)ᴴ = Q l := by
    unfold Q
    rw [← star_eq_conjTranspose, ← map_star, (hq l).1]
  have hsq (l) : Q l * Q l = Q l := by
    unfold Q
    rw [← map_mul, (hq l).2]
  have hzero : M 0 = ∑ l, (p l : ℂ) • Q l := by
    calc
      M 0 = F (fun i => (h.eigenvalues i : ℂ)) := h.spectral_theorem
      _ = _ := by rw [hmix, map_sum]; simp only [map_smul, Q]
  refine ⟨4, p, ![Q, fun l => 1 - Q l], by decide, hp, hp1, ?_, ?_, ?_, ?_⟩
  · intro a l
    fin_cases a <;> simp [hstar, hsq, sub_mul, mul_sub]
  · intro a b l hab
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | simp [sub_mul, mul_sub, hsq]
  · intro l
    simp [Fin.sum_univ_two]
  · intro a
    fin_cases a
    · exact hzero
    · change M 1 = ∑ l, (p l : ℂ) • (1 - Q l)
      rw [hcomp, hzero]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum,
        hp1, Complex.ofReal_one, one_smul]
