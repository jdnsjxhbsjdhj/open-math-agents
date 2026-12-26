import OMAStatements.S_mo_159255

open OMA.S_mo_159255

namespace OMA.P159255

open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

theorem scale (m : ℕ) (Q : MvPolynomial (Fin n) K) (hQ : Q.IsHomogeneous m) (i : Fin n) :
    chart i Q = X i ^ m * dehom i Q := by
  have h1 : (fun j : Fin n => (if j = i then X i else X i * X j : MvPolynomial (Fin n) K)) =
      fun j => X i * (if j = i then 1 else X j) := by
    funext j
    split_ifs <;> simp
  unfold chart dehom
  rw [h1, aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h2 : ∑ j, s j = m := by
    have h3 := hQ (mem_support_iff.1 hs)
    rw [← h3, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  simp only [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h2]
  ring

theorem eval_dehom (i : Fin n) (y : Fin n → K) (Q : MvPolynomial (Fin n) K) :
    eval y (dehom i Q) = eval (fun j => if j = i then 1 else y j) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [dehom]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, eval_X]
    congr 1
    unfold dehom
    rw [aeval_X]
    split_ifs <;> simp

theorem eval_chart (i : Fin n) (y : Fin n → K) (Q : MvPolynomial (Fin n) K) :
    eval y (chart i Q) = eval (fun j => if j = i then y i else y i * y j) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [chart]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, eval_X]
    congr 1
    unfold chart
    rw [aeval_X]
    split_ifs <;> simp

theorem pderiv_dehom (i j : Fin n) (hj : j ≠ i) (Q : MvPolynomial (Fin n) K) :
    pderiv j (dehom i Q) = dehom i (pderiv j Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [dehom]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    have h1 : pderiv j (dehom i (X k : MvPolynomial (Fin n) K)) = dehom i (pderiv j (X k)) := by
      unfold dehom
      rw [aeval_X, pderiv_X]
      by_cases hk : k = i
      · subst hk
        have h2 : (Pi.single j 1 : Fin n → MvPolynomial (Fin n) K) k = 0 := Pi.single_eq_of_ne (Ne.symm hj) _
        rw [if_pos rfl, pderiv_one]
        first
          | rw [h2, map_zero]
          | simp [hj, Ne.symm hj]
      · rw [if_neg hk, pderiv_X]
        by_cases hkj : k = j
        · subst hkj
          simp
        · simp [Pi.single_apply, hkj, Ne.symm hkj]
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp, h1]

theorem split (d : ℕ) (F : MvPolynomial (Fin n) K) (hF : ∀ k < d, homogeneousComponent k F = 0) (i : Fin n) :
    ∃ H, chart i F = X i ^ d * (dehom i (homogeneousComponent d F) + X i * H) := by
  refine ⟨∑ k ∈ Finset.range (F.totalDegree + 1),
    if d < k then X i ^ (k - d - 1) * dehom i (homogeneousComponent k F) else 0, ?_⟩
  have h1 : ∀ k, chart i (homogeneousComponent k F) =
      (if k = d then X i ^ d * dehom i (homogeneousComponent d F) else 0) +
        X i ^ d * (X i * if d < k then X i ^ (k - d - 1) * dehom i (homogeneousComponent k F) else 0) := by
    intro k
    rcases lt_trichotomy k d with h | h | h
    · rw [hF k h, map_zero, if_neg h.ne, if_neg (by omega)]
      ring
    · subst h
      rw [if_pos rfl, if_neg (lt_irrefl _), scale k _ (homogeneousComponent_isHomogeneous k F)]
      ring
    · rw [if_neg h.ne', if_pos h, scale k _ (homogeneousComponent_isHomogeneous k F)]
      have h2 : k = d + 1 + (k - d - 1) := by omega
      conv_lhs => rw [h2, pow_add, pow_add, pow_one]
      rw [← h2]
      ring
  conv_lhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_eq', mul_add]
  congr 1
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using h), map_zero, mul_zero]

theorem blow (d : ℕ) (F : MvPolynomial (Fin n) K) (hF : ∀ k < d, homogeneousComponent k F = 0) (i : Fin n) :
    ∃ G : MvPolynomial (Fin n) K, chart i F = X i ^ d * G ∧
        (∀ x : Fin n → K, x i ≠ 0 → (eval x F = 0 ↔ eval (fun j => if j = i then x i else x j / x i) G = 0)) ∧
        (∀ y : Fin n → K, y i = 0 → eval y G = eval y (dehom i (homogeneousComponent d F))) ∧
        (SmoothCone (homogeneousComponent d F) →
          ∀ y : Fin n → K, y i = 0 → eval y G = 0 → ∃ j, j ≠ i ∧ eval y (pderiv j G) ≠ 0) := by
  obtain ⟨H, hH⟩ := split d F hF i
  have h0 : ∀ y : Fin n → K, y i = 0 → eval y (dehom i (homogeneousComponent d F) + X i * H) =
      eval y (dehom i (homogeneousComponent d F)) := by
    intro y hy
    rw [map_add, map_mul, eval_X, hy, zero_mul, add_zero]
  refine ⟨_, hH, ?_, h0, ?_⟩
  · intro x hx
    have h1 := congrArg (eval (fun j => if j = i then x i else x j / x i)) hH
    rw [eval_chart, map_mul, map_pow, eval_X] at h1
    have h2 : (fun j => if j = i then (if i = i then x i else x i / x i) else
        (if i = i then x i else x i / x i) * (if j = i then x i else x j / x i)) = x := by
      funext j
      rw [if_pos rfl]
      by_cases hj : j = i
      · rw [if_pos hj, hj]
      · rw [if_neg hj, if_neg hj]
        field_simp
    rw [h2, if_pos rfl] at h1
    rw [h1]
    exact ⟨fun h => (mul_eq_zero.1 h).resolve_left (pow_ne_zero d hx), fun h => by rw [h, mul_zero]⟩
  · intro hQ y hy hG
    rw [h0 y hy, eval_dehom] at hG
    have hx : (fun j => if j = i then 1 else y j) ≠ (0 : Fin n → K) := by
      intro h
      have := congrFun h i
      simp at this
    obtain ⟨j, hj⟩ := hQ _ hx hG
    have h3 : ∃ j, j ≠ i ∧ eval (fun j => if j = i then 1 else y j) (pderiv j (homogeneousComponent d F)) ≠ 0 := by
      by_contra hne
      push Not at hne
      have h4 := congrArg (eval (fun j => if j = i then 1 else y j))
        (homogeneousComponent_isHomogeneous d F).sum_X_mul_pderiv
      rw [map_sum, map_nsmul, hG, smul_zero, Finset.sum_eq_single i] at h4
      · rw [map_mul, eval_X, if_pos rfl, one_mul] at h4
        by_cases hji : j = i
        · exact hj (hji ▸ h4)
        · exact hj (hne j hji)
      · intro k _ hk
        rw [map_mul, hne k hk, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    obtain ⟨k, hk, hk'⟩ := h3
    refine ⟨k, hk, ?_⟩
    have h5 : pderiv k (X i : MvPolynomial (Fin n) K) = 0 := pderiv_X_of_ne (Ne.symm hk)
    rw [map_add, pderiv_mul, h5, zero_mul, zero_add, map_add, map_mul, eval_X, hy, zero_mul, add_zero,
      pderiv_dehom i k hk, eval_dehom]
    exact hk'

end OMA.P159255

theorem OMA.solution : type_of% @OMA.S_mo_159255.main :=
  ⟨fun _ _ _ m Q hQ i => OMA.P159255.scale m Q hQ i, fun _ _ _ d F hF i => OMA.P159255.blow d F hF i⟩
