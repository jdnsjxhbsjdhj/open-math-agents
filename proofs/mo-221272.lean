import OMAStatements.S_mo_221272

/-!
Restrictions of symmetric polynomials to a circle, torsion in the tensor product, and reflections.
-/

namespace OMA.S_mo_221272

open Polynomial

variable {n : ℕ} (a : Fin n → ℤ)

lemma res_map {R T : Type} [CommRing R] [Algebra ℚ R] [CommRing T] [Algebra ℚ T] (f : R →ₐ[ℚ] T)
    (z : R) (σ : MvPolynomial (Fin n) ℚ) : f (res a z σ) = res a (f z) σ := by
  unfold res
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp

lemma res_psum {R : Type} [CommRing R] [Algebra ℚ R] (z : R) (k : ℕ) :
    res a z (MvPolynomial.psum (Fin n) ℚ k) = ((∑ i, a i ^ k : ℤ) : R) * z ^ k := by
  simp [res, MvPolynomial.psum, mul_pow, Finset.sum_mul]

lemma psum_sym (k : ℕ) : (MvPolynomial.psum (Fin n) ℚ k).IsSymmetric :=
  MvPolynomial.psum_isSymmetric _ _ k

lemma coeff_zero_res (σ : MvPolynomial (Fin n) ℚ) :
    (res a (X : ℚ[X]) σ).coeff 0 = MvPolynomial.constantCoeff σ := by
  induction σ using MvPolynomial.induction_on with
  | C c => simp [res]
  | add p q hp hq => simp only [res, map_add, coeff_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    have : res a (X : ℚ[X]) (p * MvPolynomial.X i) = res a X p * (a i : ℚ[X]) * X := by
      simp [res, mul_assoc]
    rw [this, mul_coeff_zero, coeff_X_zero]; simp

lemma coeff_one_res (σ : MvPolynomial (Fin n) ℚ) :
    (res a (X : ℚ[X]) σ).coeff 1 = ∑ i, (a i : ℚ) * MvPolynomial.coeff (Finsupp.single i 1) σ := by
  induction σ using MvPolynomial.induction_on with
  | C c =>
    have h : ∀ i : Fin n, (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := fun i h => by
      have := congrArg (fun f => f i) h
      simp at this
    simp [res, MvPolynomial.coeff_C, h, coeff_C]
  | add p q hp hq =>
    have : res a (X : ℚ[X]) (p + q) = res a X p + res a X q := by simp [res]
    rw [this, coeff_add, hp, hq, ← Finset.sum_add_distrib]
    simp [mul_add]
  | mul_X p i hp =>
    have : res a (X : ℚ[X]) (p * MvPolynomial.X i) = C (a i : ℚ) * (res a X p * X) := by
      simp [res]; ring
    rw [this, coeff_C_mul, coeff_mul_X, coeff_zero_res, Finset.sum_eq_single i]
    · rw [MvPolynomial.coeff_mul_X']
      simp [MvPolynomial.constantCoeff_eq]
    · intro j _ hj
      rw [MvPolynomial.coeff_mul_X', if_neg, mul_zero]
      simpa [Finsupp.single_apply] using fun h : i = j => hj h.symm
    · simp

/-- For weights of sum zero the restriction of a symmetric polynomial has no linear term. -/
lemma dvd_res (h0 : ∑ i, a i = 0) (σ : MvPolynomial (Fin n) ℚ) (hσ : σ.IsSymmetric) :
    (X : ℚ[X]) ^ 2 ∣ res a X σ - C (MvPolynomial.constantCoeff σ) := by
  rw [X_pow_dvd_iff]
  intro d hd
  interval_cases d
  · rw [coeff_sub, coeff_zero_res, coeff_C_zero, sub_self]
  · rw [coeff_sub, coeff_one_res, coeff_C_succ, sub_zero]
    rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨j⟩⟩
    · simp
    · have hc : ∀ i, MvPolynomial.coeff (Finsupp.single i 1) σ =
          MvPolynomial.coeff (Finsupp.single j 1) σ := by
        intro i
        have h1 := MvPolynomial.coeff_rename_mapDomain (Equiv.swap i j) (Equiv.injective _) σ
          (Finsupp.single i 1)
        rw [hσ (Equiv.swap i j), Finsupp.mapDomain_single, Equiv.swap_apply_left] at h1
        exact h1.symm
      simp only [hc]
      rw [← Finset.sum_mul]
      have : ∑ i, (a i : ℚ) = 0 := by exact_mod_cast h0
      rw [this, zero_mul]

lemma sq_pos' (ha : a ≠ 0) : (∑ i, a i ^ 2) ≠ 0 := by
  intro h
  apply ha
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).1 h i (Finset.mem_univ i)
  simpa using this

lemma K_eq (ha : a ≠ 0) (h0 : ∑ i, a i = 0) : K a = Ideal.span {(X : ℚ[X]) ^ 2} := by
  apply le_antisymm
  · unfold K
    rw [Ideal.span_le]
    rintro _ ⟨σ, hσ, hc, rfl⟩
    have := dvd_res a h0 σ hσ
    rw [hc, C_0, sub_zero] at this
    exact Ideal.mem_span_singleton.2 this
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h1 : res a (X : ℚ[X]) (MvPolynomial.psum (Fin n) ℚ 2) ∈ K a :=
      Ideal.subset_span ⟨_, psum_sym 2, by simp [MvPolynomial.psum], rfl⟩
    rw [res_psum] at h1
    have h2 := (K a).mul_mem_left (C (((∑ i, a i ^ 2 : ℤ) : ℚ)⁻¹)) h1
    have h3 : ((∑ i, a i ^ 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast sq_pos' a ha
    have h4 : (C (((∑ i, a i ^ 2 : ℤ) : ℚ)⁻¹) : ℚ[X]) * (((∑ i, a i ^ 2 : ℤ) : ℚ[X]) * X ^ 2) =
        X ^ 2 := by
      have : ((∑ i, a i ^ 2 : ℤ) : ℚ[X]) = C ((∑ i, a i ^ 2 : ℤ) : ℚ) := by simp
      rw [this, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h3, C_1, one_mul]
    rw [h4] at h2
    exact h2

/-- Nonzero power sums put the difference of powers into J. -/
lemma pow_mem_J (k : ℕ) (hk : ∑ i, a i ^ k ≠ 0) :
    (C X : ℚ[X][X]) ^ k - X ^ k ∈ J a := by
  have h1 : res a (C X : ℚ[X][X]) (MvPolynomial.psum (Fin n) ℚ k) -
      res a (X : ℚ[X][X]) (MvPolynomial.psum (Fin n) ℚ k) ∈ J a :=
    Ideal.subset_span ⟨_, psum_sym k, rfl⟩
  rw [res_psum, res_psum] at h1
  have h2 := (J a).mul_mem_left (C (C (((∑ i, a i ^ k : ℤ) : ℚ)⁻¹))) h1
  have h3 : ((∑ i, a i ^ k : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hk
  have h5 : ((∑ i, a i ^ k : ℤ) : ℚ[X][X]) = C (C ((∑ i, a i ^ k : ℤ) : ℚ)) := by
    rw [map_intCast, map_intCast]
  rw [h5, ← mul_sub, ← mul_assoc, ← C_mul, ← C_mul, inv_mul_cancel₀ h3, C_1, C_1, one_mul] at h2
  exact h2

/-- The class s - t is not in J. -/
lemma not_mem_J (h0 : ∑ i, a i = 0) : (C X - X : ℚ[X][X]) ∉ J a := by
  intro h
  let φ : ℚ[X][X] →ₐ[ℚ] ℚ[X] := (aeval (R := ℚ[X]) (X : ℚ[X])).restrictScalars ℚ |>.comp
    (mapAlgHom ((Algebra.ofId ℚ ℚ[X]).comp (aeval (0 : ℚ))))
  have hs : φ (C X) = 0 := by simp [φ]
  have ht : φ X = X := by simp [φ]
  have hJ : J a ≤ (Ideal.span {(X : ℚ[X]) ^ 2}).comap φ := by
    unfold J
    rw [Ideal.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, res_map, res_map, hs, ht]
    have h1 : res a (0 : ℚ[X]) σ = C (MvPolynomial.constantCoeff σ) := by
      simp [res, MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq]
    rw [h1, ← neg_sub]
    exact neg_mem (Ideal.mem_span_singleton.2 (dvd_res a h0 σ hσ))
  have h2 := hJ h
  rw [Ideal.mem_comap, map_sub, hs, ht, Ideal.mem_span_singleton, X_pow_dvd_iff] at h2
  have := h2 1 (by norm_num)
  simp at this

/-- If all odd power sums vanish, some permutation sends a to -a. -/
lemma reflect (h : ∀ m : ℕ, ∑ i, a i ^ (2 * m + 1) = 0) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, a (π i) = - a i := by
  classical
  have poly : ∀ g : ℤ[X], ∑ i, a i * g.eval (a i ^ 2) = 0 := by
    intro g
    simp only [eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have : ∀ i, a i * (g.coeff m * (a i ^ 2) ^ m) = g.coeff m * a i ^ (2 * m + 1) := by
      intro i; rw [← pow_mul]; ring
    simp only [this]
    rw [← Finset.mul_sum, h m, mul_zero]
  have card : ∀ c : ℤ, Fintype.card {i // a i = c} = Fintype.card {i // - a i = c} := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp
    have h1 := poly (∏ b ∈ (Finset.univ.image fun i => a i ^ 2).erase (c ^ 2), (X - C b))
    set P : ℤ := (∏ b ∈ (Finset.univ.image fun i => a i ^ 2).erase (c ^ 2), (X - C b)).eval (c ^ 2)
      with hP
    have hP0 : P ≠ 0 := by
      rw [hP, eval_prod, Finset.prod_ne_zero_iff]
      intro b hb
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm
    have h2 : ∀ i, a i * (∏ b ∈ (Finset.univ.image fun i => a i ^ 2).erase (c ^ 2),
        (X - C b)).eval (a i ^ 2) =
        (if a i = c then c * P else 0) - (if - a i = c then c * P else 0) := by
      intro i
      by_cases h3 : a i ^ 2 = c ^ 2
      · rw [h3, ← hP]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
        · rw [h4, if_pos rfl, if_neg (by omega), sub_zero]
        · rw [h4, if_neg (by omega), if_pos (by omega)]; ring
      · have h5 : a i ≠ c := fun h => h3 (by rw [h])
        have h6 : - a i ≠ c := fun h => h3 (by rw [← h]; ring)
        rw [if_neg h5, if_neg h6, eval_prod, Finset.prod_eq_zero (i := a i ^ 2)]
        · simp
        · exact Finset.mem_erase.2 ⟨h3, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        · simp
    simp only [h2] at h1
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← sub_mul] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases mul_eq_zero.1 h1 with h7 | h7
    · omega
    · exact absurd h7 (mul_ne_zero hc hP0)
  refine ⟨Equiv.ofFiberEquiv (f := a) (g := fun i => - a i)
    (fun c => Fintype.equivOfCardEq (card c)), fun i => ?_⟩
  have := Equiv.ofFiberEquiv_map (f := a) (g := fun i => - a i)
    (fun c => Fintype.equivOfCardEq (card c)) i
  have h2 : - a ((Equiv.ofFiberEquiv (f := a) (g := fun i => - a i)
    (fun c => Fintype.equivOfCardEq (card c))) i) = a i := this
  linarith

/-- For reflected weights every relation is a multiple of t^2 - s^2. -/
lemma J_refl (ha : a ≠ 0) (hr : ∃ π : Equiv.Perm (Fin n), ∀ i, a (π i) = - a i) :
    J a = Ideal.span {(X : ℚ[X][X]) ^ 2 - (C X) ^ 2} := by
  apply le_antisymm
  · unfold J
    rw [Ideal.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨π, hπ⟩ := hr
    set f := res a (X : ℚ[X]) σ with hf
    have hneg : res a (-X : ℚ[X]) σ = f := by
      rw [hf]
      conv_lhs => rw [res, ← hσ π, MvPolynomial.aeval_rename]
      unfold res
      congr 2
      ext i : 1
      simp [hπ]
    have hodd : ∀ m, f.coeff (2 * m + 1) = 0 := by
      intro m
      have h1 : f.comp (C (-1) * X) = f := by
        have h2 := res_map a (aeval (C (-1) * X : ℚ[X])) (X : ℚ[X]) σ
        rw [aeval_X, show (C (-1) * X : ℚ[X]) = -X by simp, hneg, ← hf] at h2
        rw [comp_eq_aeval, show (C (-1) * X : ℚ[X]) = -X by simp]
        exact h2
      have h3 := congrArg (fun p => p.coeff (2 * m + 1)) h1
      have h4 : f.coeff (2 * m + 1) * (-1) ^ (2 * m + 1) = f.coeff (2 * m + 1) := by
        rw [← comp_C_mul_X_coeff]; exact h3
      rw [pow_succ, pow_mul] at h4
      norm_num at h4
      linarith
    have hz : ∀ z : ℚ[X][X], res a z σ = ∑ k ∈ Finset.range (f.natDegree + 1),
        (C (C (f.coeff k)) : ℚ[X][X]) * z ^ k := by
      intro z
      have h2 := res_map a (aeval z) (X : ℚ[X]) σ
      rw [aeval_X, ← hf] at h2
      rw [← h2, aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def]
      rfl
    rw [SetLike.mem_coe, hz, hz, ← Finset.sum_sub_distrib]
    refine sum_mem fun k _ => ?_
    rw [← mul_sub]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · refine Ideal.mul_mem_left _ _ ?_
      rw [pow_mul, pow_mul, Ideal.mem_span_singleton, ← dvd_neg, neg_sub]
      exact sub_dvd_pow_sub_pow _ _ m
    · rw [hodd m]; simp
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← neg_sub]
    exact neg_mem (pow_mem_J a 2 (sq_pos' a ha))

lemma cancel (p : ℚ[X][X]) (h : C X * p ∈ Ideal.span {(X : ℚ[X][X]) ^ 2 - (C X) ^ 2}) :
    p ∈ Ideal.span {(X : ℚ[X][X]) ^ 2 - (C X) ^ 2} := by
  have hm : ((X : ℚ[X][X]) ^ 2 - (C X) ^ 2).Monic := by
    rw [← C_pow]; exact monic_X_pow_sub_C _ (by norm_num)
  rw [Ideal.mem_span_singleton, ← modByMonic_eq_zero_iff_dvd hm] at h ⊢
  rw [← smul_eq_C_mul, smul_modByMonic] at h
  exact (smul_eq_zero.1 h).resolve_left X_ne_zero

lemma torsion (ha : a ≠ 0) (hr : ¬ ∃ π : Equiv.Perm (Fin n), ∀ i, a (π i) = - a i) :
    ∃ m : ℕ, (C X : ℚ[X][X]) ^ m * (C X - X) ∈ J a := by
  have h1 : ∃ m : ℕ, ∑ i, a i ^ (2 * m + 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hr (reflect a hcon)
  obtain ⟨m, hm⟩ := h1
  refine ⟨2 * m, ?_⟩
  have h2 := pow_mem_J a _ hm
  have h3 := pow_mem_J a 2 (sq_pos' a ha)
  have h4 : (C X : ℚ[X][X]) ^ (2 * m) - X ^ (2 * m) ∈ J a := by
    rw [pow_mul, pow_mul]
    exact Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ m) h3
  have e : (C X : ℚ[X][X]) ^ (2 * m) * (C X - X) =
      ((C X) ^ (2 * m + 1) - X ^ (2 * m + 1)) - X * ((C X) ^ (2 * m) - X ^ (2 * m)) := by ring
  rw [e]
  exact sub_mem h2 (Ideal.mul_mem_left _ _ h4)

end OMA.S_mo_221272

open OMA.S_mo_221272 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_221272.main := by
  refine ⟨?_, ?_, by simp [Fin.sum_univ_three], by decide⟩
  · intro n a ha h0
    refine ⟨K_eq a ha h0, ⟨?_, ?_⟩, J_refl a ha, fun hr => ⟨not_mem_J a h0, torsion a ha hr⟩⟩
    · intro hc
      by_contra hr
      obtain ⟨m, hm⟩ := torsion a ha hr
      apply not_mem_J a h0
      induction m with
      | zero => simpa using hm
      | succ m ih => exact ih (hc _ (by rw [← mul_assoc, ← pow_succ']; exact hm))
    · intro hr p hp
      rw [J_refl a ha hr] at hp ⊢
      exact cancel p hp
  · intro h
    have := congrFun h 0
    simp at this
