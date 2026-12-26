import OMAStatements.S_mo_226185

open OMA.S_mo_226185

namespace OMA.P226185

open MvPolynomial

/-! ### Iterated derivatives -/

theorem D_zero (i : Fin 2) (f : Obs) : D i 0 f = f := rfl

theorem D_succ (i : Fin 2) (k : ℕ) (f : Obs) : D i (k + 1) f = pderiv i (D i k f) := Function.iterate_succ_apply' _ _ _

theorem D_succ' (i : Fin 2) (k : ℕ) (f : Obs) : D i (k + 1) f = D i k (pderiv i f) := Function.iterate_succ_apply _ _ _

theorem D_add (i : Fin 2) (k : ℕ) (f g : Obs) : D i k (f + g) = D i k f + D i k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D_succ, D_succ, D_succ, ih, map_add]

theorem D_smul (i : Fin 2) (k : ℕ) (c : ℂ) (f : Obs) : D i k (c • f) = c • D i k f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D_succ, D_succ, ih, Derivation.map_smul]

theorem D_z (i : Fin 2) (k : ℕ) : D i k 0 = 0 := by
  have := D_smul i k 0 0
  rwa [zero_smul, zero_smul] at this

theorem D_one (i : Fin 2) (k : ℕ) : D i (k + 1) 1 = 0 := by
  rw [D_succ', pderiv_one, D_z]

theorem pd_comm (i j : Fin 2) (f : Obs) : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    rcases eq_or_ne i j with rfl | h
    · rfl
    · simp only [pderiv_monomial]
      have e1 : (u - Finsupp.single j 1 : Fin 2 →₀ ℕ) i = u i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, Nat.sub_zero]
      have e2 : (u - Finsupp.single i 1 : Fin 2 →₀ ℕ) j = u j := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h.symm, Nat.sub_zero]
      rw [e1, e2, tsub_right_comm, mul_right_comm]
  | add p q hp hq => simp only [map_add, hp, hq]

theorem D_pd (i j : Fin 2) (k : ℕ) (f : Obs) : pderiv i (D j k f) = D j k (pderiv i f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D_succ, D_succ, pd_comm, ih]

theorem D_D (i j : Fin 2) (k l : ℕ) (f : Obs) : D i k (D j l f) = D j l (D i k f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D_succ, D_succ, ih, D_pd]

theorem D_X_mul (i : Fin 2) (k : ℕ) (f : Obs) :
    D i k (X i * f) = X i * D i k f + (k : ℂ) • D i (k - 1) f := by
  induction k with
  | zero => simp [D_zero]
  | succ k ih =>
    rw [D_succ, ih, map_add, pderiv_mul, pderiv_X_self, one_mul, Derivation.map_smul, ← D_succ, Nat.add_sub_cancel]
    rcases k with _ | k
    · simp [D_zero, add_comm]
    · rw [← D_succ, Nat.add_sub_cancel]
      push_cast
      module

theorem D_X_mul_ne (i j : Fin 2) (h : j ≠ i) (k : ℕ) (f : Obs) : D i k (X j * f) = X j * D i k f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D_succ, ih, pderiv_mul, pderiv_X_of_ne h, zero_mul, zero_add, ← D_succ]

theorem D_mono (i : Fin 2) (k : ℕ) : ∀ (s : Fin 2 →₀ ℕ) (c : ℂ), s i < k → D i k (monomial s c) = 0 := by
  induction k with
  | zero => intro s c h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro s c h
    rw [D_succ', pderiv_monomial]
    rcases Nat.eq_zero_or_pos (s i) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero, monomial_zero, D_z]
    · refine ih _ _ ?_
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega

theorem D_sum (i : Fin 2) (k : ℕ) {ι : Type} (s : Finset ι) (F : ι → Obs) :
    D i k (∑ x ∈ s, F x) = ∑ x ∈ s, D i k (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, D_z]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D_add, ih]

theorem D_big (i : Fin 2) (k : ℕ) (f : Obs) (h : f.totalDegree < k) : D i k f = 0 := by
  conv_lhs => rw [f.as_sum]
  rw [D_sum]
  refine Finset.sum_eq_zero (fun s hs => D_mono i k s _ ?_)
  have h1 := le_totalDegree hs
  have h2 : s i ≤ s.sum fun _ e => e := by
    by_cases h3 : i ∈ s.support
    · exact Finset.single_le_sum (f := fun x => s x) (fun _ _ => Nat.zero_le _) h3
    · rw [Finsupp.notMem_support_iff.1 h3]
      exact Nat.zero_le _
  omega

/-! ### The product with any large cutoff -/

/-- the double sum with cutoffs M and N -/
noncomputable def T (ħ : ℝ) (M N : ℕ) (f g : Obs) : Obs :=
  ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range N, coef ħ j k • (D 0 j (D 1 k f) * D 1 j (D 0 k g))

theorem T_grow (ħ : ℝ) (M N M' N' : ℕ) (f g : Obs) (h1 : f.totalDegree < M) (h2 : f.totalDegree < N) (h3 : M ≤ M')
    (h4 : N ≤ N') : T ħ M N f g = T ħ M' N' f g := by
  unfold T
  have e1 : ∀ j k, N ≤ k → D 0 j (D 1 k f) = 0 := by
    intro j k hk
    rw [D_big 1 k f (by omega), D_z]
  have e2 : ∀ j k, M ≤ j → D 0 j (D 1 k f) = 0 := by
    intro j k hk
    rw [D_D, D_big 0 j f (by omega), D_z]
  rw [← Finset.sum_subset (Finset.range_mono h3)]
  · refine Finset.sum_congr rfl (fun j _ => Finset.sum_subset (Finset.range_mono h4) (fun k _ hk => ?_))
    rw [e1 j k (by simpa using hk), zero_mul, smul_zero]
  · intro j _ hj
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [e2 j k (by simpa using hj), zero_mul, smul_zero]

theorem moyal_eq (ħ : ℝ) (M N : ℕ) (f g : Obs) (h1 : f.totalDegree < M) (h2 : f.totalDegree < N) :
    moyal ħ f g = T ħ M N f g :=
  T_grow ħ _ _ _ _ f g (Nat.lt_succ_self _) (Nat.lt_succ_self _) h1 h2

theorem T_add_left (ħ : ℝ) (M N : ℕ) (f f' g : Obs) : T ħ M N (f + f') g = T ħ M N f g + T ħ M N f' g := by
  simp only [T, D_add, add_mul, smul_add, Finset.sum_add_distrib]

theorem T_add_right (ħ : ℝ) (M N : ℕ) (f g g' : Obs) : T ħ M N f (g + g') = T ħ M N f g + T ħ M N f g' := by
  simp only [T, D_add, mul_add, smul_add, Finset.sum_add_distrib]

theorem T_smul_left (ħ : ℝ) (M N : ℕ) (c : ℂ) (f g : Obs) : T ħ M N (c • f) g = c • T ħ M N f g := by
  simp only [T, D_smul, smul_mul_assoc, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => smul_comm _ _ _))

theorem T_smul_right (ħ : ℝ) (M N : ℕ) (c : ℂ) (f g : Obs) : T ħ M N f (c • g) = c • T ħ M N f g := by
  simp only [T, D_smul, mul_smul_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => smul_comm _ _ _))

variable (ħ : ℝ)

theorem add_left (f f' g : Obs) : moyal ħ (f + f') g = moyal ħ f g + moyal ħ f' g := by
  set M := f.totalDegree + f'.totalDegree + (f + f').totalDegree + 1 with hM
  rw [moyal_eq ħ M M (f + f') g (by omega) (by omega), moyal_eq ħ M M f g (by omega) (by omega),
    moyal_eq ħ M M f' g (by omega) (by omega), T_add_left]

theorem add_right (f g g' : Obs) : moyal ħ f (g + g') = moyal ħ f g + moyal ħ f g' := T_add_right ħ _ _ f g g'

theorem smul_left (c : ℂ) (f g : Obs) : moyal ħ (c • f) g = c • moyal ħ f g := by
  set M := f.totalDegree + (c • f).totalDegree + 1 with hM
  rw [moyal_eq ħ M M (c • f) g (by omega) (by omega), moyal_eq ħ M M f g (by omega) (by omega), T_smul_left]

theorem smul_right (c : ℂ) (f g : Obs) : moyal ħ f (c • g) = c • moyal ħ f g := T_smul_right ħ _ _ c f g

theorem coef_zero : coef ħ 0 0 = 1 := by simp [coef]

theorem mul_unit (f : Obs) : moyal ħ f 1 = f := by
  unfold moyal
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero, Finset.sum_eq_zero, D_zero, D_zero, D_zero,
    D_zero, coef_zero, one_smul, mul_one, zero_add, zero_add]
  · intro k _
    rw [D_one, D_z, mul_zero, smul_zero]
  · intro j _
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [D_D 1 0 (j + 1) k 1, D_one, D_z, mul_zero, smul_zero]

theorem unit_mul (f : Obs) : moyal ħ 1 f = f := by
  unfold moyal
  rw [totalDegree_one, zero_add, Finset.sum_range_one, Finset.sum_range_one, D_zero, D_zero, D_zero, D_zero, coef_zero,
    one_smul, one_mul]

/-- the deformation parameter -/
noncomputable def s : ℂ := Complex.I * ħ / 2

theorem coef_k (j k : ℕ) : coef ħ j (k + 1) * ((k + 1 : ℕ) : ℂ) = -s ħ * coef ħ j k := by
  unfold coef s
  have h1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
  have h2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h3 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  rw [Nat.factorial_succ, Nat.cast_mul, ← add_assoc, pow_succ, pow_succ]
  field_simp

theorem coef_j (j k : ℕ) : coef ħ (j + 1) k * ((j + 1 : ℕ) : ℂ) = s ħ * coef ħ j k := by
  unfold coef s
  have h1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
  have h2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h3 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  rw [Nat.factorial_succ, Nat.cast_mul, add_right_comm, pow_succ]
  field_simp

/-- multiplication of the right factor by q -/
theorem mul_X0 (f g : Obs) : moyal ħ f (X 0 * g) = X 0 * moyal ħ f g - s ħ • moyal ħ (pderiv 1 f) g := by
  set M := f.totalDegree + (pderiv 1 f).totalDegree + 1 with hM
  rw [moyal_eq ħ M (M + 1) f _ (by omega) (by omega), moyal_eq ħ M (M + 1) f _ (by omega) (by omega),
    moyal_eq ħ M M (pderiv 1 f) _ (by omega) (by omega)]
  unfold T
  rw [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have e : ∀ k, coef ħ j k • (D 0 j (D 1 k f) * D 1 j (D 0 k (X 0 * g))) =
      X 0 * (coef ħ j k • (D 0 j (D 1 k f) * D 1 j (D 0 k g))) +
      (coef ħ j k * (k : ℂ)) • (D 0 j (D 1 k f) * D 1 j (D 0 (k - 1) g)) := by
    intro k
    rw [D_X_mul, D_add, D_X_mul_ne 1 0 (by decide), D_smul]
    simp only [mul_add, smul_add, mul_smul_comm, smul_smul]
    rw [mul_left_comm]
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib, ← Finset.mul_sum, sub_eq_add_neg]
  congr 1
  rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, zero_smul, add_zero, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [coef_k, Nat.add_sub_cancel, D_succ', neg_mul, neg_smul, smul_smul]

/-- multiplication of the right factor by p -/
theorem mul_X1 (f g : Obs) : moyal ħ f (X 1 * g) = X 1 * moyal ħ f g + s ħ • moyal ħ (pderiv 0 f) g := by
  set M := f.totalDegree + (pderiv 0 f).totalDegree + 1 with hM
  rw [moyal_eq ħ (M + 1) M f _ (by omega) (by omega), moyal_eq ħ (M + 1) M f _ (by omega) (by omega),
    moyal_eq ħ M M (pderiv 0 f) _ (by omega) (by omega)]
  unfold T
  have e : ∀ j k, coef ħ j k • (D 0 j (D 1 k f) * D 1 j (D 0 k (X 1 * g))) =
      X 1 * (coef ħ j k • (D 0 j (D 1 k f) * D 1 j (D 0 k g))) +
      (coef ħ j k * (j : ℂ)) • (D 0 j (D 1 k f) * D 1 (j - 1) (D 0 k g)) := by
    intro j k
    rw [D_X_mul_ne 0 1 (by decide), D_X_mul]
    simp only [mul_add, smul_add, mul_smul_comm, smul_smul]
    rw [mul_left_comm]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => e j k))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_range_succ', Finset.smul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_smul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [coef_j, Nat.add_sub_cancel, D_succ', D_pd, smul_smul]

theorem pd_moyal (i : Fin 2) (f g : Obs) :
    pderiv i (moyal ħ f g) = moyal ħ (pderiv i f) g + moyal ħ f (pderiv i g) := by
  set M := f.totalDegree + (pderiv i f).totalDegree + 1 with hM
  rw [moyal_eq ħ M M f _ (by omega) (by omega), moyal_eq ħ M M f _ (by omega) (by omega),
    moyal_eq ħ M M (pderiv i f) _ (by omega) (by omega)]
  unfold T
  simp only [map_sum, Derivation.map_smul, pderiv_mul, D_pd, smul_add, Finset.sum_add_distrib]

theorem r0 (g : Obs) : moyal ħ g (X 0) = X 0 * g - s ħ • pderiv 1 g := by
  have h := mul_X0 ħ g 1
  rwa [mul_one, mul_unit, mul_unit] at h

theorem r1 (g : Obs) : moyal ħ g (X 1) = X 1 * g + s ħ • pderiv 0 g := by
  have h := mul_X1 ħ g 1
  rwa [mul_one, mul_unit, mul_unit] at h

theorem sub_right (f g g' : Obs) : moyal ħ f (g - g') = moyal ħ f g - moyal ħ f g' := by
  have h := add_right ħ f (g - g') g'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem as0 (f g : Obs) : moyal ħ f (moyal ħ g (X 0)) = moyal ħ (moyal ħ f g) (X 0) := by
  rw [r0, r0, sub_right, mul_X0, smul_right, pd_moyal, smul_add]
  abel

theorem as1 (f g : Obs) : moyal ħ f (moyal ħ g (X 1)) = moyal ħ (moyal ħ f g) (X 1) := by
  rw [r1, r1, add_right, mul_X1, smul_right, pd_moyal, smul_add]
  abel

/-- a linear subspace that contains all products of powers of q and p is everything -/
theorem span_mono (S : Submodule ℂ Obs) (h : ∀ m n : ℕ, (X 0 ^ m * X 1 ^ n : Obs) ∈ S) (f : Obs) : f ∈ S := by
  rw [f.as_sum]
  refine Submodule.sum_mem _ (fun s _ => ?_)
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, C_mul']
  exact S.smul_mem _ (h _ _)

theorem pd0 (m n : ℕ) : pderiv 0 (X 0 ^ m * X 1 ^ n : Obs) = (m : ℂ) • (X 0 ^ (m - 1) * X 1 ^ n) := by
  rw [pderiv_mul, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide), mul_zero, mul_zero, add_zero, mul_one,
    mul_assoc, ← C_mul', map_natCast]

theorem pd1 (m n : ℕ) : pderiv 1 (X 0 ^ m * X 1 ^ n : Obs) = (n : ℂ) • (X 0 ^ m * X 1 ^ (n - 1)) := by
  rw [pderiv_mul, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide), mul_zero, zero_mul, zero_add, mul_one,
    mul_left_comm, ← C_mul', map_natCast]

/-- a linear subspace that contains 1 and is stable under right multiplication by q and p is everything -/
theorem cyclic (S : Submodule ℂ Obs) (h1 : (1 : Obs) ∈ S) (hq : ∀ g ∈ S, moyal ħ g (X 0) ∈ S)
    (hp : ∀ g ∈ S, moyal ħ g (X 1) ∈ S) (f : Obs) : f ∈ S := by
  refine span_mono S (fun m => ?_) f
  induction m with
  | zero =>
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      have h2 := hp _ ih
      rw [r1, pd0, Nat.cast_zero, zero_smul, smul_zero, add_zero, mul_left_comm, ← pow_succ'] at h2
      exact h2
  | succ m ih =>
    intro n
    have h2 := S.add_mem (hq _ (ih n)) (S.smul_mem (s ħ) (S.smul_mem (n : ℂ) (ih (n - 1))))
    rw [r0, pd1, sub_add_cancel, ← mul_assoc, ← pow_succ'] at h2
    exact h2

theorem assoc (f g h : Obs) : moyal ħ (moyal ħ f g) h = moyal ħ f (moyal ħ g h) := by
  let S : Submodule ℂ Obs :=
    { carrier := {h | moyal ħ (moyal ħ f g) h = moyal ħ f (moyal ħ g h)}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [add_right, add_right, add_right, ha, hb]
      zero_mem' := by
        have h0 : ∀ u : Obs, moyal ħ u 0 = 0 := by
          intro u
          have := smul_right ħ 0 u 0
          rwa [zero_smul, zero_smul] at this
        simp only [Set.mem_ofPred_eq]
        rw [h0, h0, h0]
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [smul_right, smul_right, smul_right, ha] }
  refine cyclic ħ S ?_ ?_ ?_ h
  · show moyal ħ (moyal ħ f g) 1 = moyal ħ f (moyal ħ g 1)
    rw [mul_unit, mul_unit]
  · intro a (ha : moyal ħ (moyal ħ f g) a = moyal ħ f (moyal ħ g a))
    show moyal ħ (moyal ħ f g) (moyal ħ a (X 0)) = moyal ħ f (moyal ħ g (moyal ħ a (X 0)))
    rw [as0, ha, as0, as0]
  · intro a (ha : moyal ħ (moyal ħ f g) a = moyal ħ f (moyal ħ g a))
    show moyal ħ (moyal ħ f g) (moyal ħ a (X 1)) = moyal ħ f (moyal ħ g (moyal ħ a (X 1)))
    rw [as1, ha, as1, as1]

/-! ### Conjugation -/

theorem bar_D (i : Fin 2) (k : ℕ) (f : Obs) : bar (D i k f) = D i k (bar f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [D_succ, D_succ, ← ih]
    exact pderiv_map.symm

theorem bar_smul (c : ℂ) (f : Obs) : bar (c • f) = (starRingEnd ℂ c) • bar f := by
  unfold bar
  rw [← C_mul', map_mul, map_C, C_mul']

theorem coef_bar (j k : ℕ) : starRingEnd ℂ (coef ħ j k) = coef ħ k j := by
  unfold coef
  simp only [map_div₀, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, map_neg, map_one, map_natCast, map_ofNat]
  have e : (-Complex.I * (ħ : ℂ) / 2) = (-1) * (Complex.I * ħ / 2) := by ring
  have e2 : ((-1 : ℂ)) ^ (j + k) * (-1) ^ k = (-1) ^ j := by
    rw [pow_add, mul_assoc, ← mul_pow]
    norm_num
  rw [e, mul_pow, mul_right_comm, e2, add_comm k j, mul_comm (k.factorial : ℂ)]
  ring

theorem bar_moyal (f g : Obs) : bar (moyal ħ f g) = moyal ħ (bar g) (bar f) := by
  set M := f.totalDegree + (bar g).totalDegree + 1 with hM
  rw [moyal_eq ħ M M f g (by omega) (by omega), moyal_eq ħ M M (bar g) _ (by omega) (by omega)]
  unfold T
  rw [Finset.sum_comm]
  have e : ∀ {ι : Type} (t : Finset ι) (F : ι → Obs), bar (∑ x ∈ t, F x) = ∑ x ∈ t, bar (F x) := by
    intro ι t F
    exact map_sum (map (starRingEnd ℂ)) F t
  rw [e]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [e]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [bar_smul, coef_bar]
  congr 1
  have e2 : ∀ u v : Obs, bar (u * v) = bar u * bar v := fun u v => map_mul _ u v
  rw [e2, bar_D, bar_D, bar_D, bar_D, mul_comm, D_D 0 1 k j (bar f), D_D 1 0 k j (bar g)]

theorem bar_bar (f : Obs) : bar (bar f) = f := by
  unfold bar
  rw [map_map]
  have : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
    ext x
    simp
  rw [this, map_id]

/-! ### The deformed algebra as a ring -/

/-- the observables with the star product as multiplication -/
def W (_ħ : ℝ) : Type := Obs

noncomputable instance : AddCommGroup (W ħ) := inferInstanceAs (AddCommGroup Obs)

noncomputable instance : Module ℂ (W ħ) := inferInstanceAs (Module ℂ Obs)

noncomputable instance : Ring (W ħ) :=
  { (inferInstance : AddCommGroup (W ħ)) with
    mul := fun f g => moyal ħ f g
    one := (1 : Obs)
    mul_assoc := assoc ħ
    one_mul := unit_mul ħ
    mul_one := mul_unit ħ
    left_distrib := add_right ħ
    right_distrib := fun a b c => add_left ħ a b c
    zero_mul := fun a => by
      have := smul_left ħ 0 0 a
      rw [zero_smul, zero_smul] at this
      exact this
    mul_zero := fun a => by
      have := smul_right ħ 0 a 0
      rw [zero_smul, zero_smul] at this
      exact this }

noncomputable instance : Algebra ℂ (W ħ) := Algebra.ofModule (smul_left ħ) (fun c f g => smul_right ħ c f g)

/-- an observable as an element of the deformed algebra -/
def w (f : Obs) : W ħ := f

theorem w_mul (f g : Obs) : w ħ (moyal ħ f g) = w ħ f * w ħ g := rfl

/-- the annihilation element q + i p -/
noncomputable def a : W ħ := w ħ (X 0) + Complex.I • w ħ (X 1)

/-- the creation element q - i p -/
noncomputable def b : W ħ := w ħ (X 0) - Complex.I • w ħ (X 1)

/-- conjugation on the deformed algebra -/
noncomputable def J (f : W ħ) : W ħ := bar f

theorem J_mul (f g : W ħ) : J ħ (f * g) = J ħ g * J ħ f := bar_moyal ħ f g

theorem J_add (f g : W ħ) : J ħ (f + g) = J ħ f + J ħ g := map_add (map (starRingEnd ℂ)) f g

theorem J_smul (c : ℂ) (f : W ħ) : J ħ (c • f) = (starRingEnd ℂ c) • J ħ f := bar_smul c f

theorem J_one : J ħ 1 = 1 := map_one (map (starRingEnd ℂ))

theorem J_J (f : W ħ) : J ħ (J ħ f) = f := bar_bar f

theorem J_X (i : Fin 2) : J ħ (w ħ (X i)) = w ħ (X i) := map_X _ i

theorem J_pow (f : W ħ) (k : ℕ) : J ħ (f ^ k) = (J ħ f) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, J_one]
  | succ k ih => rw [pow_succ, J_mul, ih, pow_succ']

theorem J_b : J ħ (b ħ) = a ħ := by
  have h : b ħ = w ħ (X 0) + (-Complex.I) • w ħ (X 1) := by
    unfold b
    rw [neg_smul, sub_eq_add_neg]
  rw [h, J_add, J_smul, J_X, J_X, map_neg, Complex.conj_I, neg_neg]
  rfl

theorem J_a : J ħ (a ħ) = b ħ := by rw [← J_b, J_J]

theorem ccr0 : moyal ħ (X 0) (X 1) - moyal ħ (X 1) (X 0) = C (Complex.I * ħ) := by
  have e : (C (Complex.I * ħ) : Obs) = C (s ħ) + C (s ħ) := by
    rw [← C_add]
    unfold s
    congr 1
    ring
  rw [r0, r1, pderiv_X_self, pderiv_X_self, ← C_mul', e]
  ring

theorem ccr : w ħ (X 0) * w ħ (X 1) - w ħ (X 1) * w ħ (X 0) = (Complex.I * ħ) • (1 : W ħ) := by
  have h := ccr0 ħ
  have e : (C (Complex.I * ħ) : Obs) = (Complex.I * ħ) • (1 : Obs) := by rw [← C_mul', mul_one]
  rw [e] at h
  exact h

theorem ab : a ħ * b ħ = b ħ * a ħ + (2 * ħ : ℂ) • (1 : W ħ) := by
  have h := ccr ħ
  have e : (2 * ħ : ℂ) • (1 : W ħ) = (-2 * Complex.I) • ((Complex.I * ħ) • (1 : W ħ)) := by
    rw [smul_smul]
    congr 1
    linear_combination (2 * (ħ : ℂ)) * Complex.I_mul_I
  rw [e, ← h]
  unfold a b
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
  module

theorem two_H : (2 : ℂ) • H = X 0 * X 0 + X 1 * X 1 := by
  unfold H
  rw [C_mul', smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, sq, sq]

theorem ham : (2 : ℂ) • w ħ H = b ħ * a ħ + (ħ : ℂ) • (1 : W ħ) := by
  have h := ccr ħ
  have e0 : w ħ (X 0) * w ħ (X 0) = w ħ (X 0 * X 0) := by
    show moyal ħ (X 0) (X 0) = X 0 * X 0
    rw [r0, pderiv_X_of_ne (by decide), smul_zero, sub_zero]
  have e1 : w ħ (X 1) * w ħ (X 1) = w ħ (X 1 * X 1) := by
    show moyal ħ (X 1) (X 1) = X 1 * X 1
    rw [r1, pderiv_X_of_ne (by decide), smul_zero, add_zero]
  have e2 : (2 : ℂ) • w ħ H = w ħ (X 0) * w ħ (X 0) + w ħ (X 1) * w ħ (X 1) := by
    rw [e0, e1]
    exact two_H
  have e : (ħ : ℂ) • (1 : W ħ) = (-Complex.I) • ((Complex.I * ħ) • (1 : W ħ)) := by
    rw [smul_smul]
    congr 1
    linear_combination (ħ : ℂ) * Complex.I_mul_I
  have hI : ∀ x : W ħ, Complex.I • Complex.I • x = -x := by
    intro x
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [e2, e, ← h]
  unfold a b
  simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, hI, neg_smul]
  abel

/-! ### Powers -/

theorem a_bpow (k : ℕ) : a ħ * b ħ ^ (k + 1) = b ħ ^ (k + 1) * a ħ + (2 * ħ * (k + 1 : ℕ) : ℂ) • b ħ ^ k := by
  induction k with
  | zero => simp [ab]
  | succ k ih =>
    rw [pow_succ (b ħ) (k + 1), ← mul_assoc, ih, add_mul, mul_assoc, ab, mul_add, ← mul_assoc, smul_mul_assoc, ← pow_succ,
      mul_smul_comm, mul_one, add_assoc, ← pow_succ (b ħ) k, ← add_smul]
    congr 2
    push_cast
    ring

theorem apow_b (k : ℕ) : a ħ ^ (k + 1) * b ħ = b ħ * a ħ ^ (k + 1) + (2 * ħ * (k + 1 : ℕ) : ℂ) • a ħ ^ k := by
  have h := congrArg (J ħ) (a_bpow ħ k)
  rw [J_mul, J_add, J_mul, J_smul, J_pow, J_pow, J_a, J_b] at h
  simpa only [map_mul, map_natCast, Complex.conj_ofReal, map_ofNat] using h

/-- the number element and powers of a -/
theorem num_a (k : ℕ) : b ħ ^ (k + 1) * a ħ ^ (k + 1) =
    (b ħ ^ k * a ħ ^ k) * (b ħ * a ħ) - (2 * ħ * k : ℂ) • (b ħ ^ k * a ħ ^ k) := by
  rcases k with _ | k
  · simp
  · rw [mul_assoc (b ħ ^ (k + 1)), ← mul_assoc (a ħ ^ (k + 1)) (b ħ), apow_b, add_mul, smul_mul_assoc, ← pow_succ,
      mul_assoc (b ħ), ← pow_succ, mul_add, mul_smul_comm, add_sub_cancel_right, ← mul_assoc, ← pow_succ]

/-- the number element and powers of b -/
theorem num_b (k : ℕ) : (b ħ * a ħ) * b ħ ^ k = b ħ ^ k * (b ħ * a ħ) + (2 * ħ * k : ℂ) • b ħ ^ k := by
  rcases k with _ | k
  · simp
  · rw [mul_assoc, a_bpow, mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ', ← pow_succ' (b ħ) k]

/-! ### The spectrum -/

theorem state_W {ω : Obs →ₗ[ℂ] ℂ} (h : IsState ħ ω) (f : W ħ) :
    0 ≤ (ω (J ħ f * f : W ħ)).re ∧ (ω (J ħ f * f : W ħ)).im = 0 := h.2 f

theorem spec_nec (hħ : 0 < ħ) (E : ℂ) (ω : Obs →ₗ[ℂ] ℂ) (h : IsState ħ ω)
    (hE : ∀ f, ω (moyal ħ f H) = E * ω f) : ∃ n : ℕ, E = ħ * (n + 1 / 2) := by
  by_contra hn
  push Not at hn
  let φ : W ħ →ₗ[ℂ] ℂ := ω
  have hE' : ∀ f : W ħ, φ (f * (b ħ * a ħ)) = (2 * E - ħ) * φ f := by
    intro f
    have h1 : b ħ * a ħ = (2 : ℂ) • w ħ H - (ħ : ℂ) • (1 : W ħ) := by rw [ham, add_sub_cancel_right]
    have h2 : φ (f * w ħ H) = E * φ f := hE f
    rw [h1, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, map_sub, map_smul, map_smul, h2, smul_eq_mul, smul_eq_mul]
    ring
  let B : ℕ → ℂ := fun k => φ (b ħ ^ k * a ħ ^ k)
  have hB : ∀ k, 0 ≤ (B k).re ∧ (B k).im = 0 := by
    intro k
    have h1 := state_W ħ h (a ħ ^ k)
    rw [J_pow, J_a] at h1
    exact h1
  have hrec : ∀ k, B (k + 1) = (2 * E - ħ - 2 * ħ * k) * B k := by
    intro k
    show φ _ = _ * φ _
    rw [num_a, map_sub, map_smul, hE', smul_eq_mul]
    ring
  have hB0 : B 0 = 1 := by
    show φ (b ħ ^ 0 * a ħ ^ 0) = 1
    rw [pow_zero, pow_zero, mul_one]
    exact h.1
  have hpos : ∀ k, 0 < (B k).re := by
    intro k
    have hne : B k ≠ 0 := by
      induction k with
      | zero => rw [hB0]; exact one_ne_zero
      | succ k ih =>
        rw [hrec]
        refine mul_ne_zero (fun h1 => hn k ?_) ih
        linear_combination h1 / 2
    refine lt_of_le_of_ne (hB k).1 (fun h1 => hne ?_)
    exact Complex.ext h1.symm (hB k).2
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * E.re - ħ) / (2 * ħ))
  rw [div_lt_iff₀ (by positivity)] at hk
  have h1 := congrArg Complex.re (hrec k)
  have h2 : ((2 * E - ħ - 2 * ħ * k : ℂ)).re = 2 * E.re - ħ - 2 * ħ * k := by
    simp
  rw [Complex.mul_re, (hB k).2, mul_zero, sub_zero, h2] at h1
  have h3 := hpos (k + 1)
  rw [h1] at h3
  have h4 := hpos k
  nlinarith

/-! ### The ground state -/

/-- the moments of a centred normal variable of variance ħ/2 -/
noncomputable def mom : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | n + 2 => (ħ / 2 : ℂ) * (n + 1 : ℕ) * mom n

theorem mom_succ (m : ℕ) : mom ħ (m + 1) = (ħ / 2 : ℂ) * (m * mom ħ (m - 1)) := by
  rcases m with _ | m
  · simp [mom]
  · rw [mom, Nat.add_sub_cancel]
    ring

/-- the functional of the ground state -/
noncomputable def vac : Obs →ₗ[ℂ] ℂ :=
  (basisMonomials (Fin 2) ℂ).constr ℂ (fun s => mom ħ (s 0) * mom ħ (s 1))

theorem vac_mono (m n : ℕ) : vac ħ (X 0 ^ m * X 1 ^ n) = mom ħ m * mom ħ n := by
  have e : (X 0 ^ m * X 1 ^ n : Obs) =
      basisMonomials (Fin 2) ℂ (Finsupp.single 0 m + Finsupp.single 1 n) := by
    rw [coe_basisMonomials, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  rw [e, vac, Module.Basis.constr_basis]
  simp

theorem stein0 (f : Obs) : vac ħ (X 0 * f) = (ħ / 2 : ℂ) * vac ħ (pderiv 0 f) := by
  let S : Submodule ℂ Obs :=
    { carrier := {f | vac ħ (X 0 * f) = (ħ / 2 : ℂ) * vac ħ (pderiv 0 f)}
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [mul_add, map_add, map_add, map_add, hx, hy, mul_add]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, mul_zero, map_zero]
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [mul_smul_comm, map_smul, Derivation.map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  have key : ∀ m n : ℕ, vac ħ (X 0 * (X 0 ^ m * X 1 ^ n)) = (ħ / 2 : ℂ) * vac ħ (pderiv 0 (X 0 ^ m * X 1 ^ n)) := by
    intro m n
    rw [← mul_assoc, ← pow_succ', pd0, map_smul, vac_mono, vac_mono, mom_succ, smul_eq_mul]
    ring
  exact span_mono S key f

theorem stein1 (f : Obs) : vac ħ (X 1 * f) = (ħ / 2 : ℂ) * vac ħ (pderiv 1 f) := by
  let S : Submodule ℂ Obs :=
    { carrier := {f | vac ħ (X 1 * f) = (ħ / 2 : ℂ) * vac ħ (pderiv 1 f)}
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [mul_add, map_add, map_add, map_add, hx, hy, mul_add]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, mul_zero, map_zero]
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [mul_smul_comm, map_smul, Derivation.map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  have key : ∀ m n : ℕ, vac ħ (X 1 * (X 0 ^ m * X 1 ^ n)) = (ħ / 2 : ℂ) * vac ħ (pderiv 1 (X 0 ^ m * X 1 ^ n)) := by
    intro m n
    rw [mul_left_comm, ← pow_succ', pd1, map_smul, vac_mono, vac_mono, mom_succ, smul_eq_mul]
    ring
  exact span_mono S key f

/-- the ground state on the deformed algebra -/
noncomputable def v : W ħ →ₗ[ℂ] ℂ := vac ħ

theorem v_one : v ħ 1 = 1 := by
  have h := vac_mono ħ 0 0
  rw [pow_zero, pow_zero, mul_one] at h
  refine h.trans ?_
  simp [mom]

theorem vac_a (f : Obs) : vac ħ (moyal ħ f (X 0)) + Complex.I * vac ħ (moyal ħ f (X 1)) = 0 := by
  rw [r0, r1, map_sub, map_add, map_smul, map_smul, stein0, stein1]
  simp only [smul_eq_mul]
  unfold s
  linear_combination ((ħ : ℂ) / 2 * vac ħ (pderiv 0 f)) * Complex.I_mul_I

theorem v_a (f : W ħ) : v ħ (f * a ħ) = 0 := by
  unfold a
  rw [mul_add, mul_smul_comm, map_add, map_smul]
  exact vac_a ħ f

theorem mom_real (n : ℕ) : starRingEnd ℂ (mom ħ n) = mom ħ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [mom]
  | one => simp [mom]
  | more n ih _ =>
    rw [mom, map_mul, map_mul, ih, map_natCast, map_div₀, Complex.conj_ofReal, map_ofNat]

theorem v_J (f : W ħ) : v ħ (J ħ f) = starRingEnd ℂ (v ħ f) := by
  let S : Submodule ℂ Obs :=
    { carrier := {f | v ħ (J ħ f) = starRingEnd ℂ (v ħ f)}
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        exact ((congrArg (v ħ) (J_add ħ x y)).trans (map_add (v ħ) _ _)).trans
          ((congrArg₂ (· + ·) hx hy).trans (((congrArg (starRingEnd ℂ) (map_add (v ħ) x y)).trans (map_add _ _ _)).symm))
      zero_mem' := by
        have h0 : J ħ 0 = 0 := map_zero (map (starRingEnd ℂ))
        have h1 : v ħ 0 = 0 := map_zero _
        show v ħ (J ħ 0) = starRingEnd ℂ (v ħ 0)
        rw [h0, h1, map_zero]
      smul_mem' := by
        intro c x hx
        have hx' : v ħ (J ħ x) = starRingEnd ℂ (v ħ x) := hx
        show v ħ (J ħ (c • (show W ħ from x))) = starRingEnd ℂ (v ħ (c • (show W ħ from x)))
        rw [J_smul, map_smul, map_smul, hx', smul_eq_mul, smul_eq_mul, map_mul] }
  refine span_mono S (fun m n => ?_) f
  have e : bar (X 0 ^ m * X 1 ^ n) = X 0 ^ m * X 1 ^ n := by
    unfold bar
    rw [map_mul, map_pow, map_pow, map_X, map_X]
  show vac ħ (bar (X 0 ^ m * X 1 ^ n)) = starRingEnd ℂ (vac ħ (X 0 ^ m * X 1 ^ n))
  rw [e, vac_mono, map_mul, mom_real, mom_real]

theorem v_b (f : W ħ) : v ħ (b ħ * f) = 0 := by
  have h := v_J ħ (J ħ f * a ħ)
  rw [J_mul, J_J, J_a, v_a, map_zero] at h
  exact h

/-- the pairing of powers in the ground state -/
theorem v_pair (j : ℕ) : ∀ k : ℕ, v ħ (a ħ ^ j * b ħ ^ k) = if j = k then (2 * ħ : ℂ) ^ k * k.factorial else 0 := by
  induction j with
  | zero =>
    intro k
    rcases k with _ | k
    · simp [v_one]
    · rw [pow_zero, one_mul, pow_succ', v_b, if_neg (Nat.succ_ne_zero k).symm]
  | succ j ih =>
    intro k
    rcases k with _ | k
    · rw [pow_zero, mul_one, pow_succ, v_a, if_neg (Nat.succ_ne_zero j)]
    · rw [pow_succ, mul_assoc, a_bpow, mul_add, ← mul_assoc, map_add, v_a, zero_add, mul_smul_comm, map_smul, ih,
        smul_eq_mul]
      by_cases h : j = k
      · rw [if_pos h, if_pos (by rw [h]), Nat.factorial_succ]
        push_cast
        ring
      · rw [if_neg h, if_neg (fun h1 => h (Nat.succ_injective h1)), mul_zero]

/-- every element is a polynomial in b plus a left multiple of a -/
theorem decomp (f : W ħ) : ∃ (P : Polynomial ℂ) (g : W ħ), f = Polynomial.aeval (b ħ) P + g * a ħ := by
  let L : Set (W ħ) := {f | ∃ (P : Polynomial ℂ) (g : W ħ), f = Polynomial.aeval (b ħ) P + g * a ħ}
  have hadd : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L := by
    rintro _ ⟨P, g, rfl⟩ _ ⟨P', g', rfl⟩
    exact ⟨P + P', g + g', by rw [map_add, add_mul]; abel⟩
  have hsm : ∀ (c : ℂ), ∀ x ∈ L, c • x ∈ L := by
    rintro c _ ⟨P, g, rfl⟩
    exact ⟨c • P, c • g, by rw [map_smul, smul_add, smul_mul_assoc]⟩
  have hb : ∀ x ∈ L, b ħ * x ∈ L := by
    rintro _ ⟨P, g, rfl⟩
    exact ⟨Polynomial.X * P, b ħ * g, by rw [map_mul, Polynomial.aeval_X, mul_add, mul_assoc]⟩
  have hpow : ∀ k : ℕ, a ħ * b ħ ^ k ∈ L := by
    intro k
    rcases k with _ | k
    · exact ⟨0, 1, by rw [map_zero, zero_add, pow_zero, mul_one, one_mul]⟩
    · exact ⟨Polynomial.C (2 * ħ * (k + 1 : ℕ) : ℂ) * Polynomial.X ^ k, b ħ ^ (k + 1), by
        rw [a_bpow, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← Algebra.smul_def, add_comm]⟩
  have ha : ∀ x ∈ L, a ħ * x ∈ L := by
    rintro _ ⟨P, g, rfl⟩
    rw [mul_add, ← mul_assoc]
    refine hadd _ ?_ _ ⟨0, a ħ * g, by rw [map_zero, zero_add]⟩
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, mul_add]
      exact hadd _ hp _ hq
    | monomial n c =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, mul_smul_comm]
      exact hsm c _ (hpow n)
  -- the elements that preserve L by left multiplication
  have hX : ∀ x : W ħ, ∀ y ∈ L, x * y ∈ L := by
    have e0 : w ħ (X 0) = (1 / 2 : ℂ) • (a ħ + b ħ) := by
      unfold a b
      module
    have e1 : w ħ (X 1) = (-Complex.I / 2 : ℂ) • (a ħ - b ħ) := by
      unfold a b
      have hI : (-Complex.I / 2) * Complex.I = (1 / 2 : ℂ) := by
        linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
      rw [add_sub_sub_cancel, smul_add, smul_smul, hI]
      module
    have h0 : ∀ y ∈ L, w ħ (X 0) * y ∈ L := by
      intro y hy
      rw [e0, smul_mul_assoc, add_mul]
      exact hsm _ _ (hadd _ (ha y hy) _ (hb y hy))
    have h1 : ∀ y ∈ L, w ħ (X 1) * y ∈ L := by
      intro y hy
      rw [e1, smul_mul_assoc, sub_eq_add_neg, add_mul, neg_mul, ← neg_one_smul ℂ (b ħ * y)]
      exact hsm _ _ (hadd _ (ha y hy) _ (hsm _ _ (hb y hy)))
    let S : Submodule ℂ Obs :=
      { carrier := {x | ∀ y ∈ L, w ħ x * y ∈ L}
        add_mem' := by
          intro x x' hx hx' y hy
          have h2 := hadd _ (hx y hy) _ (hx' y hy)
          rw [← add_mul] at h2
          exact h2
        zero_mem' := by
          intro y _
          have h2 : w ħ 0 * y = 0 := zero_mul y
          rw [h2]
          exact ⟨0, 0, by rw [map_zero, zero_mul, add_zero]⟩
        smul_mem' := by
          intro c x hx y hy
          have h2 := hsm c _ (hx y hy)
          rw [← smul_mul_assoc] at h2
          exact h2 }
    refine cyclic ħ S ?_ ?_ ?_
    · intro y hy
      have h2 : w ħ 1 * y = y := one_mul y
      rw [h2]
      exact hy
    · intro g hg y hy
      rw [w_mul, mul_assoc]
      exact hg _ (h0 y hy)
    · intro g hg y hy
      rw [w_mul, mul_assoc]
      exact hg _ (h1 y hy)
  have h := hX f 1 ⟨1, 0, by rw [map_one, zero_mul, add_zero]⟩
  rwa [mul_one] at h

theorem J_sum {ι : Type} (t : Finset ι) (F : ι → W ħ) : J ħ (∑ x ∈ t, F x) = ∑ x ∈ t, J ħ (F x) :=
  map_sum (map (starRingEnd ℂ)) F t

theorem v_pos (hħ : 0 < ħ) (f : W ħ) : 0 ≤ (v ħ (J ħ f * f)).re ∧ (v ħ (J ħ f * f)).im = 0 := by
  obtain ⟨P, g, rfl⟩ := decomp ħ f
  set p := Polynomial.aeval (b ħ) P with hp
  have e1 : v ħ (J ħ (p + g * a ħ) * (p + g * a ħ)) = v ħ (J ħ p * p) := by
    rw [J_add, J_mul, J_a, mul_add, ← mul_assoc, map_add, v_a, add_zero, add_mul, map_add, mul_assoc (b ħ), v_b, add_zero]
  have e2 : p = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • b ħ ^ k := by
    rw [hp, Polynomial.aeval_eq_sum_range]
  have e3 : v ħ (J ħ p * p) =
      ((∑ k ∈ Finset.range (P.natDegree + 1), Complex.normSq (P.coeff k) * ((2 * ħ) ^ k * k.factorial) : ℝ) : ℂ) := by
    rw [e2, J_sum, Finset.sum_mul_sum, map_sum]
    push_cast
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [map_sum, Finset.sum_eq_single j]
    · rw [J_smul, J_pow, J_b, smul_mul_smul_comm, map_smul, v_pair, if_pos rfl, smul_eq_mul, Complex.normSq_eq_conj_mul_self]
    · intro k _ hk
      rw [J_smul, J_pow, J_b, smul_mul_smul_comm, map_smul, v_pair, if_neg hk.symm, smul_zero]
    · intro h
      exact absurd hj h
  rw [e1, e3, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨Finset.sum_nonneg (fun k _ => ?_), rfl⟩
  have := Complex.normSq_nonneg (P.coeff k)
  positivity

theorem v_norm (n : ℕ) : v ħ (a ħ ^ n * b ħ ^ n) = (((2 * ħ) ^ n * n.factorial : ℝ) : ℂ) := by
  rw [v_pair, if_pos rfl]
  push_cast
  rfl

theorem v_ham (n : ℕ) (f : W ħ) : v ħ (a ħ ^ n * ((f * w ħ H) * b ħ ^ n)) =
    (ħ * (n + 1 / 2) : ℂ) * v ħ (a ħ ^ n * (f * b ħ ^ n)) := by
  have e : (2 : ℂ) • (a ħ ^ n * ((f * w ħ H) * b ħ ^ n)) =
      (a ħ ^ n * (f * b ħ ^ n) * b ħ) * a ħ + (ħ * (2 * n + 1) : ℂ) • (a ħ ^ n * (f * b ħ ^ n)) := by
    have e1 : (2 : ℂ) • (a ħ ^ n * ((f * w ħ H) * b ħ ^ n)) = a ħ ^ n * ((f * ((2 : ℂ) • w ħ H)) * b ħ ^ n) := by
      rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm]
    have e2 : ((2 : ℂ) • w ħ H) * b ħ ^ n = b ħ ^ n * (b ħ * a ħ) + (ħ * (2 * n + 1) : ℂ) • b ħ ^ n := by
      rw [ham, add_mul, num_b, smul_mul_assoc, one_mul, add_assoc, ← add_smul]
      congr 2
      ring
    rw [e1, mul_assoc f, e2, mul_add, mul_add, mul_smul_comm, mul_smul_comm]
    simp only [mul_assoc]
  have h := congrArg (v ħ) e
  rw [map_smul, map_add, v_a, zero_add, map_smul, smul_eq_mul, smul_eq_mul] at h
  linear_combination h / 2

theorem spec_W (hħ : 0 < ħ) (n : ℕ) : ∃ φ : W ħ →ₗ[ℂ] ℂ, φ 1 = 1 ∧
    (∀ f : W ħ, 0 ≤ (φ (J ħ f * f)).re ∧ (φ (J ħ f * f)).im = 0) ∧
    ∀ f : W ħ, φ (f * w ħ H) = (ħ * (n + 1 / 2) : ℂ) * φ f := by
  have hN : 0 < (2 * ħ) ^ n * n.factorial := by positivity
  generalize hM : (2 * ħ) ^ n * (n.factorial : ℝ) = N at hN
  refine ⟨((N⁻¹ : ℝ) : ℂ) • (v ħ).comp ((LinearMap.mulLeft ℂ (a ħ ^ n)).comp (LinearMap.mulRight ℂ (b ħ ^ n))),
    ?_, fun f => ?_, fun f => ?_⟩
  · show ((N⁻¹ : ℝ) : ℂ) * v ħ (a ħ ^ n * (1 * b ħ ^ n)) = 1
    rw [one_mul, v_norm, hM, ← Complex.ofReal_mul, inv_mul_cancel₀ hN.ne', Complex.ofReal_one]
  · have h1 := v_pos ħ hħ (f * b ħ ^ n)
    rw [J_mul, J_pow, J_b, mul_assoc, ← mul_assoc (J ħ f)] at h1
    show 0 ≤ (((N⁻¹ : ℝ) : ℂ) * v ħ (a ħ ^ n * (J ħ f * f * b ħ ^ n))).re ∧
      (((N⁻¹ : ℝ) : ℂ) * v ħ (a ħ ^ n * (J ħ f * f * b ħ ^ n))).im = 0
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1.2, mul_zero]
    exact ⟨mul_nonneg (inv_pos.2 hN).le h1.1, rfl⟩
  · show ((N⁻¹ : ℝ) : ℂ) * v ħ (a ħ ^ n * ((f * w ħ H) * b ħ ^ n)) =
      (ħ * (n + 1 / 2) : ℂ) * (((N⁻¹ : ℝ) : ℂ) * v ħ (a ħ ^ n * (f * b ħ ^ n)))
    rw [v_ham]
    ring

theorem spec_suf (hħ : 0 < ħ) (n : ℕ) :
    ∃ ω : Obs →ₗ[ℂ] ℂ, IsState ħ ω ∧ ∀ f, ω (moyal ħ f H) = (ħ * (n + 1 / 2) : ℂ) * ω f := by
  obtain ⟨φ, h1, h2, h3⟩ := spec_W ħ hħ n
  exact ⟨φ, ⟨h1, h2⟩, h3⟩

/-! ### Uncertainty -/

theorem sq_expand (u z : W ħ) (c : ℂ) :
    (u + (-c) • z) * (u + c • z) = u * u - (c * c) • (z * z) + c • (u * z - z * u) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

theorem uncertainty (ω : Obs →ₗ[ℂ] ℂ) (h : IsState ħ ω) (x y : ℝ) :
    ħ ^ 2 / 4 ≤ dev ħ ω (X 0) x * dev ħ ω (X 1) y := by
  let φ : W ħ →ₗ[ℂ] ℂ := ω
  let u : W ħ := w ħ (X 0) - (x : ℂ) • (1 : W ħ)
  let z : W ħ := w ħ (X 1) - (y : ℂ) • (1 : W ħ)
  have hC : ∀ c : ℂ, (C c : Obs) = c • (1 : Obs) := fun c => by rw [← C_mul', mul_one]
  have hu : dev ħ ω (X 0) x = (φ (u * u)).re := by
    unfold dev
    rw [hC]
    rfl
  have hz : dev ħ ω (X 1) y = (φ (z * z)).re := by
    unfold dev
    rw [hC]
    rfl
  have hJ : ∀ (i : Fin 2) (c : ℝ), J ħ (w ħ (X i) - (c : ℂ) • (1 : W ħ)) = w ħ (X i) - (c : ℂ) • (1 : W ħ) := by
    intro i c
    have e : w ħ (X i) - (c : ℂ) • (1 : W ħ) = w ħ (X i) + ((-c : ℝ) : ℂ) • (1 : W ħ) := by
      rw [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
    rw [e, J_add, J_smul, J_X, J_one, Complex.conj_ofReal]
  have hc : u * z - z * u = (Complex.I * ħ) • (1 : W ħ) := by
    rw [← ccr ħ]
    simp only [u, z, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  have key : ∀ t : ℝ, 0 ≤ (φ (z * z)).re * (t * t) + (-ħ) * t + (φ (u * u)).re := by
    intro t
    have h1 := (state_W ħ h (u + (Complex.I * t) • z)).1
    have e : J ħ (u + (Complex.I * t) • z) * (u + (Complex.I * t) • z) =
        u * u + ((t * t : ℝ) : ℂ) • (z * z) + ((-(ħ * t) : ℝ) : ℂ) • (1 : W ħ) := by
      have e1 : ((-(ħ * t) : ℝ) : ℂ) • (1 : W ħ) = (Complex.I * t) • (u * z - z * u) := by
        rw [hc, smul_smul]
        congr 1
        push_cast
        linear_combination (-(ħ : ℂ) * t) * Complex.I_mul_I
      have e2 : (Complex.I * t) * (Complex.I * t) = -((t * t : ℝ) : ℂ) := by
        push_cast
        linear_combination ((t : ℂ) * t) * Complex.I_mul_I
      have e3 : J ħ (u + (Complex.I * t) • z) = u + (-(Complex.I * t)) • z := by
        rw [J_add, J_smul, hJ, hJ, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      rw [e1, e3, sq_expand, e2, neg_smul, sub_neg_eq_add]
    have e3 : φ (J ħ (u + (Complex.I * t) • z) * (u + (Complex.I * t) • z)) =
        φ (u * u) + ((t * t : ℝ) : ℂ) * φ (z * z) + ((-(ħ * t) : ℝ) : ℂ) := by
      have h11 : φ 1 = 1 := h.1
      rw [e, map_add, map_add, map_smul, map_smul, h11, smul_eq_mul, smul_eq_mul, mul_one]
    have h2 : 0 ≤ (φ (J ħ (u + (Complex.I * t) • z) * (u + (Complex.I * t) • z))).re := h1
    rw [e3, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h2
    linarith
  have h3 := discrim_le_zero key
  unfold discrim at h3
  rw [hu, hz]
  nlinarith

/-! ### The expansion in powers of ħ -/

theorem expand (f g : Obs) : ∃ (N : ℕ) (c : ℕ → Obs), c 0 = f * g ∧ c 1 = C (Complex.I / 2) * poisson f g ∧
    ∀ ħ : ℝ, moyal ħ f g = ∑ n ∈ Finset.range N, ((ħ : ℂ) ^ n) • c n := by
  classical
  let M := f.totalDegree
  let t : ℕ → ℕ → Obs := fun j k => ((Complex.I / 2) ^ (j + k) * (-1) ^ k / (j.factorial * k.factorial) : ℂ) •
    (D 0 j (D 1 k f) * D 1 j (D 0 k g))
  refine ⟨2 * M + 4, fun n => ∑ j ∈ Finset.range (M + 2), ∑ k ∈ Finset.range (M + 2), if j + k = n then t j k else 0,
    ?_, ?_, fun ħ => ?_⟩
  · simp only
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0, if_pos rfl]
    · simp [t, D_zero]
    · intro k _ hk
      rw [if_neg (by omega)]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
    · intro j _ hj
      exact Finset.sum_eq_zero (fun k _ => if_neg (by omega))
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · simp only
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, Finset.sum_range_succ',
      Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero, Finset.sum_eq_zero]
    · have e10 : t 1 0 = C (Complex.I / 2) * (pderiv 0 f * pderiv 1 g) := by
        rw [C_mul']
        simp [t, D]
      have e01 : t 0 1 = -(C (Complex.I / 2) * (pderiv 1 f * pderiv 0 g)) := by
        rw [C_mul']
        simp [t, D]
      simp only [zero_add, add_zero, if_pos, e10, e01, poisson]
      norm_num
      ring
    · intro k _
      exact if_neg (by omega)
    · intro k _
      exact if_neg (by omega)
    · intro j _
      exact Finset.sum_eq_zero (fun k _ => if_neg (by omega))
  · rw [moyal_eq ħ (M + 2) (M + 2) f g (by omega) (by omega)]
    unfold T
    simp only [Finset.smul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hj hk
    rw [Finset.sum_eq_single (j + k), if_pos rfl]
    · simp only [t]
      rw [smul_smul]
      congr 1
      unfold coef
      have e : (Complex.I * ħ / 2 : ℂ) = Complex.I / 2 * ħ := by ring
      rw [e, mul_pow]
      ring
    · intro n _ hn
      rw [if_neg hn.symm, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h

end OMA.P226185

theorem OMA.solution : type_of% @OMA.S_mo_226185.main := by
  refine ⟨OMA.P226185.expand, OMA.P226185.assoc, fun ħ f => ⟨OMA.P226185.unit_mul ħ f, OMA.P226185.mul_unit ħ f⟩,
    OMA.P226185.bar_moyal, OMA.P226185.ccr0, OMA.P226185.uncertainty, fun ħ hħ E => ⟨?_, ?_⟩⟩
  · rintro ⟨ω, h1, h2⟩
    exact OMA.P226185.spec_nec ħ hħ E ω h1 h2
  · rintro ⟨n, rfl⟩
    exact OMA.P226185.spec_suf ħ hħ n
