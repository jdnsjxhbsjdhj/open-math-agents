import OMAReductions.R_mo_515444_R2

-- Step mo-515444.R2.H1: hypothesis H1 of reduction mo-515444.R2
-- Credit: @survexman
-- H1 := Irreducible (OMA.S_mo_515444.shiftedPascal 5).charpoly

open Polynomial

namespace OMA.Sol_mo_515444_R2_H1

noncomputable def f2 : (ZMod 2)[X] := X^5 + X^4 + X^3 + X + 1

lemma f2_coeff (P : (ZMod 2)[X]) (h : P = f2) :
    P.coeff 0 = 1 ∧ P.coeff 1 = 1 ∧ P.coeff 2 = 0 ∧ P.coeff 3 = 1 ∧ P.coeff 4 = 1 := by
  subst h
  simp [f2, coeff_X, coeff_one, coeff_X_pow]

lemma key2 (u v : ℕ → ZMod 2) :
    (X^3 + ∑ i ∈ Finset.range 3, C (u i) * X^i) * (X^2 + ∑ i ∈ Finset.range 2, C (v i) * X^i)
      ≠ f2 := by
  intro h
  have e : (X^3 + ∑ i ∈ Finset.range 3, C (u i) * X^i) * (X^2 + ∑ i ∈ Finset.range 2, C (v i) * X^i)
      = X^5 + C (u 2 + v 1) * X^4 + C (u 1 + u 2 * v 1 + v 0) * X^3
        + C (u 0 + u 1 * v 1 + u 2 * v 0) * X^2 + C (u 0 * v 1 + u 1 * v 0) * X + C (u 0 * v 0) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_mul]
    ring
  rw [e] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := f2_coeff _ h
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  revert h0 h1 h2 h3 h4
  generalize u 0 = a; generalize u 1 = b; generalize u 2 = c
  generalize v 0 = d; generalize v 1 = e
  revert a b c d e
  decide

lemma key1 (u v : ℕ → ZMod 2) :
    (X^4 + ∑ i ∈ Finset.range 4, C (u i) * X^i) * (X^1 + ∑ i ∈ Finset.range 1, C (v i) * X^i)
      ≠ f2 := by
  intro h
  have e : (X^4 + ∑ i ∈ Finset.range 4, C (u i) * X^i) * (X^1 + ∑ i ∈ Finset.range 1, C (v i) * X^i)
      = X^5 + C (u 3 + v 0) * X^4 + C (u 2 + u 3 * v 0) * X^3
        + C (u 1 + u 2 * v 0) * X^2 + C (u 0 + u 1 * v 0) * X + C (u 0 * v 0) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_mul]
    ring
  rw [e] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := f2_coeff _ h
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  revert h0 h1 h2 h3 h4
  generalize u 0 = a; generalize u 1 = b; generalize u 2 = c
  generalize u 3 = d; generalize v 0 = e
  revert a b c d e
  decide

lemma f2_monic : f2.Monic := by unfold f2; monicity!

lemma f2_deg : f2.natDegree = 5 := by unfold f2; compute_degree!

lemma f2_irr : Irreducible f2 := by
  rw [f2_monic.irreducible_iff_natDegree']
  refine ⟨fun h => by simpa [f2_deg] using congrArg natDegree h, fun f g hf hg hfg hd => ?_⟩
  rw [f2_deg] at hd
  have hdeg : f.natDegree + g.natDegree = 5 := by
    rw [← hf.natDegree_mul hg, hfg, f2_deg]
  simp only [Finset.mem_Ioc] at hd
  have hd' : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rw [hf.as_sum, hg.as_sum] at hfg
  rcases hd' with h1 | h2
  · have : f.natDegree = 4 := by omega
    rw [this, h1] at hfg
    exact key1 _ _ hfg
  · have : f.natDegree = 3 := by omega
    rw [this, h2] at hfg
    exact key2 _ _ hfg

def PZ : Matrix (Fin 5) (Fin 5) ℤ := fun i j => ((i.val + 1).choose j.val : ℤ)

lemma cm : PZ.charmatrix = !![X - C 1, -C 1, 0, 0, 0;
    -C 1, X - C 2, -C 1, 0, 0;
    -C 1, -C 3, X - C 3, -C 1, 0;
    -C 1, -C 4, -C 6, X - C 4, -C 1;
    -C 1, -C 5, -C 10, -C 10, X - C 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PZ, Nat.choose]

lemma cp : PZ.charpoly = X^5 - 15*X^4 + 65*X^3 - 90*X^2 + 31*X - 1 := by
  rw [Matrix.charpoly, cm]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

lemma cp_map : PZ.charpoly.map (Int.castRingHom (ZMod 2)) = f2 := by
  rw [cp]

  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, f2]
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
  have : (X^5 - 15*X^4 + 65*X^3 - 90*X^2 + 31*X - 1 : (ZMod 2)[X]) = X^5 + X^4 + X^3 + X + 1 := by
    linear_combination (-8 * X^4 + 32 * X^3 - 45 * X^2 + 15 * X - 1) * h2
  rw [this]

lemma PZ_map : OMA.S_mo_515444.shiftedPascal 5 = PZ.map (Int.castRingHom ℚ) := by
  ext i j
  simp [OMA.S_mo_515444.shiftedPascal, PZ]

end OMA.Sol_mo_515444_R2_H1

open OMA.Sol_mo_515444_R2_H1 in
theorem OMA.solution : OMA.R_mo_515444_R2.H1 := by
  unfold OMA.R_mo_515444_R2.H1
  have hmon : PZ.charpoly.Monic := Matrix.charpoly_monic _
  have hZ : Irreducible PZ.charpoly := by
    apply hmon.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    rw [cp_map]
    exact f2_irr
  rw [PZ_map, Matrix.charpoly_map]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp hZ
