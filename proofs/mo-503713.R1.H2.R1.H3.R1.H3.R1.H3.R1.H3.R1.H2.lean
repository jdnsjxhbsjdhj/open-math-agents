import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-503713.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-503713.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @remuonageru
-- Source: the interpolation construction in reduction #373339.

open Polynomial Finset PretzelQuadShift PretzelAnchor

namespace AnchorLift

/-- Subtract the base polynomial before reflecting, so that each summand
already has the required degree bound. -/
lemma degree_bound (n : ℕ) (f : ℤ[X]) (hf : f.IsMonicOfDegree (2 * n + 1)) :
    (f - f.comp (-1 - X) - (2 * X + 1) * X ^ n * (X + 1) ^ n).natDegree ≤ 2 * n := by
  let g : ℤ[X] := f - X ^ n * (X + 1) ^ (n + 1)
  have hg : g.natDegree ≤ 2 * n :=
    Nat.le_of_lt_succ (hf.natDegree_sub_lt (by omega) ⟨base_poly_natDegree n, base_poly_monic n⟩)
  have eq : f - f.comp (-1 - X) - (2 * X + 1) * X ^ n * (X + 1) ^ n =
      g - g.comp (-1 - X) := by
    dsimp [g]
    rw [sub_comp, base_poly_comp_shift]
    ring
  rw [eq]
  refine (natDegree_sub_le _ _).trans (max_le hg ?_)
  rwa [natDegree_comp, neg_one_sub_X_natDegree, mul_one]

/-- Both groups of factors change sign under reflection. Their combined
cardinality is odd. -/
lemma reflect (n : ℕ) (a : Fin n → ℤ) (y : Fin (n+1) → ℤ) (x : ℤ) :
    (∏ i, (-1 - x - a i)) * (∏ j, (-1 - x - (-1 - y j))) =
      -(∏ j, (x - y j)) * (∏ i, (x + a i + 1)) := by
  have e₁ (i : Fin n) : -1 - x - a i = -(x + a i + 1) := by ring
  have e₂ (j : Fin (n+1)) : -1 - x - (-1 - y j) = -(x - y j) := by ring
  simp only [e₁, e₂, Finset.prod_neg, card_univ, Fintype.card_fin]
  have sign : (-1 : ℤ) ^ n * (-1) ^ (n+1) = -1 := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul]
    norm_num
  rw [mul_mul_mul_comm, sign]
  ring

end AnchorLift

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n a H ha hm hd hneg hs he
  obtain ⟨y, hy⟩ := monic_splits_over_int (n+1) H hm hd hs
  let b : Fin (n+1) → ℤ := fun j => -1 - y j
  let f : ℤ[X] := (∏ i, (X - C (a i))) * ∏ j, (X - C (b j))
  have hf : f.IsMonicOfDegree (2 * n + 1) := by
    have hA : (∏ i, (X - C (a i))).IsMonicOfDegree n :=
      ⟨by simp only [natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin], monic_prod_X_sub_C a univ⟩
    have hB : (∏ j, (X - C (b j))).IsMonicOfDegree (n+1) :=
      ⟨by simp only [natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin], monic_prod_X_sub_C b univ⟩
    rw [show 2 * n + 1 = n + (n+1) by omega]
    exact hA.mul hB
  have refl (x : ℤ) : f.eval (-1 - x) = -H.eval x * (∏ i, (x + a i + 1)) := by
    rw [hy]
    simp only [f, b, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
    exact AnchorLift.reflect n a y x
  refine ⟨f, hf.monic, hf.natDegree_eq, ?_, ?_, AnchorLift.degree_bound n f hf, ?_⟩
  · have h0 := refl (-1)
    rw [sub_self] at h0
    rw [h0]
    refine mul_ne_zero (neg_ne_zero.mpr hneg) (Finset.prod_ne_zero_iff.mpr ?_)
    intro i _
    simpa only [show -1 + a i + 1 = a i by ring] using ha i
  · simp only [f, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C]
    exact (Splits.prod fun i _ => Splits.X_sub_C _).mul
      (Splits.prod fun j _ => Splits.X_sub_C _)
  · intro i
    have hz : f.eval (a i) = 0 := by
      dsimp [f]
      rw [eval_mul, eval_prod, prod_eq_zero (mem_univ i) (by simp), zero_mul]
    simp only [eval_sub, eval_comp, eval_neg, eval_one, eval_X, eval_mul,
      eval_pow, eval_add, eval_ofNat, hz, refl]
    rw [← mul_prod_erase _ _ (mem_univ i)]
    have hai := he i
    rw [mul_pow] at hai
    linear_combination (2 * a i + 1) * hai
