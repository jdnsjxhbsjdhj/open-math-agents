import OMAStatements.S_mo_321163
import Mathlib

namespace OMA_Helpers

lemma grad_ineq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {df : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hd : HasFDerivAt f df x) (y : EuclideanSpace ℝ (Fin n)) :
    df (y - x) ≤ f y - f x := by
  have h1 : ConvexOn ℝ Set.univ (f ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] _)) := by
    simpa using hf.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] _)
  have h2 : HasDerivAt (f ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] _)) (df (y - x)) 0 := by
    have h3 : HasDerivAt (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] _) (y - x) (0 : ℝ) :=
      AffineMap.hasDerivAt_lineMap
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h3
    simpa using hd
  have h4 := h1.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) one_pos h2
  simpa [slope_def_field] using h4

end OMA_Helpers

open OMA.S_mo_321163 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_321163.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m k f a b g xs l u hl hu hmax hmin
    simp only [lagrangian] at hmax hmin
    have hc : ∀ i, inner ℝ (a i) xs - b i ≤ 0 := by
      intro i
      have h := hmax (l + Pi.single i 1) u (fun i' => add_nonneg (hl i') (by
        by_cases h : i' = i
        · subst h; simp
        · simp [h])) hu
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      linarith
    have hd : ∀ j, g j xs ≤ 0 := by
      intro j
      have h := hmax l (u + Pi.single j 1) hl (fun i' => add_nonneg (hu i') (by
        by_cases h : i' = j
        · subst h; simp
        · simp [h]))
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      linarith
    have h0 := hmax 0 0 (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have n1 : ∀ i ∈ Finset.univ, l i * (inner ℝ (a i) xs - b i) ≤ 0 :=
      fun i _ => mul_nonpos_of_nonneg_of_nonpos (hl i) (hc i)
    have n2 : ∀ j ∈ Finset.univ, u j * g j xs ≤ 0 :=
      fun j _ => mul_nonpos_of_nonneg_of_nonpos (hu j) (hd j)
    have s1 := Finset.sum_nonpos n1
    have s2 := Finset.sum_nonpos n2
    refine ⟨⟨fun i => by linarith [hc i], hd⟩, fun i => ?_, fun j => ?_, fun x hx => ?_⟩
    · exact (Finset.sum_eq_zero_iff_of_nonpos n1).1 (by linarith) i (Finset.mem_univ i)
    · exact (Finset.sum_eq_zero_iff_of_nonpos n2).1 (by linarith) j (Finset.mem_univ j)
    · have h := hmin x
      have t1 : ∑ i, l i * (inner ℝ (a i) x - b i) ≤ 0 := Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hl i) (by linarith [hx.1 i])
      have t2 : ∑ j, u j * g j x ≤ 0 := Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hu j) (hx.2 j)
      linarith
  · intro n m k f a b g xs df dg l u hf hg hdf hdg hfeas hl hu hcl hcu hst
    have e : lagrangian f a b g xs l u = f xs := by simp [lagrangian, hcl, hcu]
    have key : ∀ x, lagrangian f a b g xs l u ≤ lagrangian f a b g x l u := by
      intro x
      rw [e]
      simp only [lagrangian]
      have h := hst (x - xs)
      have h1 := grad_ineq hf hdf x
      have h2 : ∑ i, l i * inner ℝ (a i) (x - xs) = ∑ i, l i * (inner ℝ (a i) x - b i) :=
        Finset.sum_congr rfl fun i _ => by
          rw [inner_sub_right]; linarith [hcl i]
      have h3 : ∑ j, u j * dg j (x - xs) ≤ ∑ j, u j * g j x :=
        Finset.sum_le_sum fun j _ => by
          have := mul_le_mul_of_nonneg_left (grad_ineq (hg j) (hdg j) x) (hu j)
          linarith [hcu j]
      linarith
    refine ⟨fun x hx => ?_, key, e⟩
    have h := key x
    rw [e] at h
    simp only [lagrangian] at h
    have t1 : ∑ i, l i * (inner ℝ (a i) x - b i) ≤ 0 := Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hl i) (by linarith [hx.1 i])
    have t2 : ∑ j, u j * g j x ≤ 0 := Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hu j) (hx.2 j)
    linarith
  · intro n m k f a b g xs df dg t ht hf hg hdf hdg hs hst x hx
    have h := hst (x - xs)
    have h1 := mul_le_mul_of_nonneg_left (grad_ineq hf hdf x) ht.le
    have h2 : ∑ i, (b i - inner ℝ (a i) xs)⁻¹ * inner ℝ (a i) (x - xs) ≤ ∑ _i : Fin m, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => by
        have hp : 0 < b i - inner ℝ (a i) xs := by linarith [hs.1 i]
        rw [inv_mul_le_iff₀ hp, inner_sub_right]
        linarith [hx.1 i]
    have h3 : ∑ j, (-g j xs)⁻¹ * dg j (x - xs) ≤ ∑ _j : Fin k, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => by
        have hp : 0 < -g j xs := by linarith [hs.2 j]
        rw [inv_mul_le_iff₀ hp]
        linarith [hx.2 j, grad_ineq (hg j) (hdg j) x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2 h3
    rw [le_div_iff₀ ht]
    linarith
