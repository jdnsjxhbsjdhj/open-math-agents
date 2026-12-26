import OMAReductions.R_mo_320069_R1_H3_R1_H3_R1_H3_R1

open OMA.S_mo_320069 RealInnerProductSpace

private lemma aeval_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = A) (p : Polynomial ℝ) :
    (Polynomial.aeval A p).transpose = Polynomial.aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, Matrix.transpose_add, hp, hq]
  | monomial m c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_one,
      Matrix.transpose_pow, hA]
    simp

private lemma aeval_perm_invariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (hA : ∀ i j, A (σ i) (σ j) = A i j) (p : Polynomial ℝ) :
    ∀ i j, (Polynomial.aeval A p) (σ i) (σ j) = (Polynomial.aeval A p) i j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro i j
    simp [map_add, hp i j, hq i j]
  | monomial m c =>
    have hpow : ∀ (m : ℕ) (i j : Fin n), (A ^ m) (σ i) (σ j) = (A ^ m) i j := by
      intro m
      induction m with
      | zero =>
        intro i j
        simp [Matrix.one_apply, σ.injective.eq_iff]
      | succ m ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ih i l, hA l j]
    intro i j
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, hpow m i j]

private lemma aeval_row_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (hA : ∀ i, ∑ j, A i j = k) (p : Polynomial ℝ) :
    ∀ i, ∑ j, (Polynomial.aeval A p) i j = p.eval k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro i
    simp [map_add, Finset.sum_add_distrib, hp i, hq i]
  | monomial m c =>
    have hpow : ∀ (m : ℕ) (i : Fin n), ∑ j, (A ^ m) i j = k ^ m := by
      intro m
      induction m with
      | zero =>
        intro i
        simp [Matrix.one_apply]
      | succ m ih =>
        intro i
        rw [pow_succ, pow_succ]
        calc
          ∑ j, (A ^ m * A) i j = ∑ j, ∑ l, (A ^ m) i l * A l j := by
            simp [Matrix.mul_apply]
          _ = ∑ l, ∑ j, (A ^ m) i l * A l j := Finset.sum_comm
          _ = ∑ l, (A ^ m) i l * ∑ j, A l j := by
            refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum ..).symm
          _ = ∑ l, (A ^ m) i l * k := by
            refine Finset.sum_congr rfl fun l _ => by rw [hA l]
          _ = (∑ l, (A ^ m) i l) * k := (Finset.sum_mul ..).symm
          _ = k ^ m * k := by rw [ih i]
    intro i
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hpow m i,
      Polynomial.eval_monomial]

theorem OMA.solution : OMA.R_mo_320069_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n G p k A hrow hpk M v
  have hAsym : A.transpose = A := by
    ext i j
    change A j i = A i j
    dsimp [A]; rw [G.adj_comm]
  have hMsym : M.transpose = M := aeval_transpose A hAsym p
  have hMinv : ∀ (σ : G ≃g G) (i j : Fin n), M (σ i) (σ j) = M i j := by
    intro σ
    exact aeval_perm_invariant A σ.toEquiv (fun i j => by
      simp only [A, RelIso.coe_fn_toEquiv]
      by_cases h : G.Adj i j
      · simp [h, σ.map_rel_iff.mpr h]
      · have h' : ¬ G.Adj (σ i) (σ j) := fun h1 => h (σ.map_rel_iff.mp h1)
        simp [h, h']) p
  refine ⟨hMinv, ?_, ?_, ?_⟩
  · intro σ
    let f : E n ≃ₗ[ℝ] E n :=
      { toFun := fun x => WithLp.toLp 2 (fun j => x.ofLp (σ.symm j))
        invFun := fun x => WithLp.toLp 2 (fun j => x.ofLp (σ j))
        left_inv := fun x => by ext j; simp
        right_inv := fun x => by ext j; simp
        map_add' := fun x y => by ext j; simp
        map_smul' := fun r x => by ext j; simp }
    refine ⟨{ f with
      norm_map' := fun x => by
        have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Equiv.sum_comp σ.symm.toEquiv (fun j => ‖x.ofLp j‖ ^ 2)
        nlinarith [norm_nonneg (f x), norm_nonneg x] }, ?_⟩
    intro i
    ext j
    show M i (σ.symm j) = M (σ i) j
    have h := hMinv σ i (σ.symm j)
    simpa using h.symm
  · ext j
    change (∑ i : Fin n, v i).ofLp j = 0
    rw [show (∑ i : Fin n, v i).ofLp j = ∑ i : Fin n, M i j by simp [v]]
    calc
      ∑ i : Fin n, M i j = ∑ i : Fin n, M j i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact congrFun (congrFun hMsym.symm i) j
      _ = p.eval k := aeval_row_sum A k hrow p j
      _ = 0 := hpk
  · intro i j
    rw [PiLp.inner_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hlj : M l j = M j l := congrFun (congrFun hMsym j) l
    simp only [v, RCLike.inner_apply, conj_trivial, hlj, mul_comm]
