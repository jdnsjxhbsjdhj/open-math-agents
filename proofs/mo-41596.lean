import OMAStatements.S_mo_41596

open OMA.S_mo_41596

namespace OMA.P41596

open Matrix

variable {m : ℕ} {W E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Pullback -/

lemma fderiv_pull (a : W → W →L[ℝ] ℝ) (s : E → W) (y : E) (hs : ContDiffAt ℝ 2 s y)
    (ha : DifferentiableAt ℝ a (s y)) (u v : E) :
    fderiv ℝ (fun y => (a (s y)).comp (fderiv ℝ s y)) y u v =
      fderiv ℝ a (s y) (fderiv ℝ s y u) (fderiv ℝ s y v) +
        a (s y) (fderiv ℝ (fderiv ℝ s) y u v) := by
  have h1 : HasFDerivAt s (fderiv ℝ s y) y := (hs.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ s) (fderiv ℝ (fderiv ℝ s) y) y :=
    ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h3 : HasFDerivAt (fun y => a (s y)) ((fderiv ℝ a (s y)).comp (fderiv ℝ s y)) y :=
    ha.hasFDerivAt.comp y h1
  rw [(h3.clm_comp h2).fderiv]
  simp [add_comm]

lemma symm2 {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (s : E → G) (y : E)
    (hs : ContDiffAt ℝ 2 s y) (u v : E) :
    fderiv ℝ (fderiv ℝ s) y u v = fderiv ℝ (fderiv ℝ s) y v u :=
  (hs.isSymmSndFDerivAt (by simp)) u v

lemma curv_pull (A : Conn m W) (s : E → W) (y : E) (hs : ContDiffAt ℝ 2 s y)
    (hA : ∀ i j, DifferentiableAt ℝ (A i j) (s y)) (u v : E) :
    curv (pull s A) y u v = curv A (s y) (fderiv ℝ s y u) (fderiv ℝ s y v) := by
  ext i j
  simp only [curv, Matrix.of_apply]
  have h := fun u v => fderiv_pull (A i j) s y hs (hA i j) u v
  have e : pull s A i j = fun y => (A i j (s y)).comp (fderiv ℝ s y) := rfl
  rw [e, h u v, h v u, symm2 s y hs u v]
  simp only [pull, ContinuousLinearMap.comp_apply]
  ring

/-! ### The Pfaffian -/

/-- The index function given by `K`. -/
def ix (K : Fin m → Ix m × Ix m) (x : Ix m) : Ix m := ![(K x.1).1, (K x.1).2] x.2

lemma pf_expand (g : Matrix (Ix m) (Ix m) ℝ) (M : Fin m → Matrix (Ix m) (Ix m) ℝ) :
    ∑ σ : Equiv.Perm (Ix m), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin m, (g * M i * gᵀ) (σ (i, 0)) (σ (i, 1)) =
      ∑ K : Fin m → Ix m × Ix m, (g.submatrix id (ix K)).det * ∏ i, M i (K i).1 (K i).2 := by
  have h1 : ∀ (i : Fin m) (a b : Ix m), (g * M i * gᵀ) a b =
      ∑ p : Ix m × Ix m, g a p.1 * g b p.2 * M i p.1 p.2 := by
    intro i a b
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type_right fun p : Ix m × Ix m => g a p.1 * g b p.2 * M i p.1 p.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply]; ring
  simp only [h1, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Matrix.det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_two]
  rfl

lemma pf_mul (g : Matrix (Ix m) (Ix m) ℝ) (M : Fin m → Matrix (Ix m) (Ix m) ℝ) :
    ∑ σ : Equiv.Perm (Ix m), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin m, (g * M i * gᵀ) (σ (i, 0)) (σ (i, 1)) =
      g.det * ∑ σ : Equiv.Perm (Ix m), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin m, M i (σ (i, 0)) (σ (i, 1)) := by
  have h := pf_expand (1 : Matrix (Ix m) (Ix m) ℝ) M
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
  rw [pf_expand, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← mul_assoc, ← Matrix.det_mul]
  congr 2
  ext a b
  simp [Matrix.mul_apply, Matrix.one_apply]

/-! ### Change of the frame -/

lemma tri (X Y Z : Matrix (Ix m) (Ix m) ℝ) (i j : Ix m) :
    ∑ k, ∑ l, X i k * Y j l * Z k l = (X * Z * Yᵀ) i j := by
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_apply]; ring

lemma gauge_alg (G a b d e P Q S : Matrix (Ix m) (Ix m) ℝ) (h : Gᵀ * G = 1)
    (hd : dᵀ * G + Gᵀ * d = 0) (he : eᵀ * G + Gᵀ * e = 0) (h' : G * Gᵀ = 1) :
    (d * b * Gᵀ + G * b * dᵀ + G * P * Gᵀ - (e * dᵀ + S * Gᵀ)) -
      (e * a * Gᵀ + G * a * eᵀ + G * Q * Gᵀ - (d * eᵀ + S * Gᵀ)) +
      ((G * a * Gᵀ - d * Gᵀ) * (G * b * Gᵀ - e * Gᵀ) -
        (G * b * Gᵀ - e * Gᵀ) * (G * a * Gᵀ - d * Gᵀ)) =
      G * (P - Q + (a * b - b * a)) * Gᵀ := by
  have key : ∀ x y c f : Matrix (Ix m) (Ix m) ℝ, fᵀ * G + Gᵀ * f = 0 →
      (G * x * Gᵀ - c * Gᵀ) * (G * y * Gᵀ - f * Gᵀ) =
        G * x * y * Gᵀ + G * x * fᵀ - c * y * Gᵀ - c * fᵀ := by
    intro x y c f hf
    have h1 : Gᵀ * f = - (fᵀ * G) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hf
    have h2 : Gᵀ * (f * Gᵀ) = - fᵀ := by
      rw [← Matrix.mul_assoc, h1, Matrix.neg_mul, Matrix.mul_assoc, h', Matrix.mul_one]
    have h3 : Gᵀ * (G * y * Gᵀ) = y * Gᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul]
    have h4 : Gᵀ * (G * y * Gᵀ - f * Gᵀ) = y * Gᵀ + fᵀ := by
      rw [Matrix.mul_sub, h2, h3, sub_neg_eq_add]
    rw [← Matrix.sub_mul, Matrix.mul_assoc, h4]
    noncomm_ring
  rw [key a b d e he, key b a e d hd]
  noncomm_ring

lemma fderiv_gauge (A : Conn m W) (g : W → Matrix (Ix m) (Ix m) ℝ) (x : W)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) x) (hA : ∀ i j, DifferentiableAt ℝ (A i j) x)
    (u v : W) (i j : Ix m) :
    fderiv ℝ (OMA.S_mo_41596.gauge g A i j) x u v =
      (∑ k, ∑ l, fderiv ℝ (fun z => g z i k) x u * g x j l * A k l x v) +
      (∑ k, ∑ l, g x i k * fderiv ℝ (fun z => g z j l) x u * A k l x v) +
      (∑ k, ∑ l, g x i k * g x j l * fderiv ℝ (A k l) x u v) -
      ((∑ k, fderiv ℝ (fun z => g z i k) x v * fderiv ℝ (fun z => g z j k) x u) +
        ∑ k, fderiv ℝ (fderiv ℝ (fun z => g z i k)) x u v * g x j k) := by
  have h1 : ∀ i k, HasFDerivAt (fun z => g z i k) (fderiv ℝ (fun z => g z i k) x) x := fun i k =>
    ((hg i k).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : ∀ i k, HasFDerivAt (fderiv ℝ (fun z => g z i k))
      (fderiv ℝ (fderiv ℝ (fun z => g z i k)) x) x := fun i k =>
    (((hg i k).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h3 := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => HasFDerivAt.fun_sum
    (u := Finset.univ) fun l _ =>
      ((h1 i k).mul (h1 j l)).smul (hA k l).hasFDerivAt).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (h1 j k).smul (h2 i k))
  have h4 : fderiv ℝ (OMA.S_mo_41596.gauge g A i j) x = _ := h3.fderiv
  rw [h4]
  simp only [_root_.sub_apply, _root_.sum_apply,
    _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, Pi.mul_apply, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring

lemma curv_gauge (A : Conn m W) (g : W → Matrix (Ix m) (Ix m) ℝ) (x : W)
    (h : ∀ z, g z * (g z)ᵀ = 1)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) x) (hA : ∀ i j, DifferentiableAt ℝ (A i j) x)
    (u v : W) : curv (OMA.S_mo_41596.gauge g A) x u v = g x * curv A x u v * (g x)ᵀ := by
  have h' : ∀ z, (g z)ᵀ * g z = 1 := fun z => mul_eq_one_comm.1 (h z)
  let D : W → Matrix (Ix m) (Ix m) ℝ := fun u => Matrix.of fun i k => fderiv ℝ (fun z => g z i k) x u
  let a : W → Matrix (Ix m) (Ix m) ℝ := fun u => Matrix.of fun i k => A i k x u
  let P : W → W → Matrix (Ix m) (Ix m) ℝ := fun u v => Matrix.of fun i k => fderiv ℝ (A i k) x u v
  let S : W → W → Matrix (Ix m) (Ix m) ℝ := fun u v =>
    Matrix.of fun i k => fderiv ℝ (fderiv ℝ (fun z => g z i k)) x u v
  have hD : ∀ u, (D u)ᵀ * g x + (g x)ᵀ * D u = 0 := by
    intro u
    ext i j
    have h1 : ∀ i k, HasFDerivAt (fun z => g z i k) (fderiv ℝ (fun z => g z i k) x) x := fun i k =>
      ((hg i k).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt (fun z => ∑ k, g z k i * g z k j) _ x :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (h1 k i).mul (h1 k j)
    have h3 : (fun z => ∑ k, g z k i * g z k j) = fun _ => (1 : Matrix (Ix m) (Ix m) ℝ) i j := by
      funext z
      rw [← h' z, Matrix.mul_apply]; rfl
    rw [h3] at h2
    have h4 := congrArg (fun L : W →L[ℝ] ℝ => L u) (h2.unique (hasFDerivAt_const _ _))
    simp only [_root_.sum_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, _root_.zero_apply] at h4
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib,
      Matrix.zero_apply, ← h4]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.transpose_apply, D, Matrix.of_apply]
    ring
  have hS : S u v = S v u := by
    ext i j
    exact symm2 (fun z => g z i j) x (hg i j) u v
  have hG : ∀ u, (Matrix.of fun i k => OMA.S_mo_41596.gauge g A i k x u) = g x * a u * (g x)ᵀ - D u * (g x)ᵀ := by
    intro u
    ext i j
    rw [Matrix.sub_apply, ← tri, Matrix.mul_apply]
    simp only [OMA.S_mo_41596.gauge, Matrix.of_apply, _root_.sub_apply,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, a, D]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdG : ∀ u v, (Matrix.of fun i k => fderiv ℝ (OMA.S_mo_41596.gauge g A i k) x u v) =
      D u * a v * (g x)ᵀ + g x * a v * (D u)ᵀ + g x * P u v * (g x)ᵀ -
        (D v * (D u)ᵀ + S u v * (g x)ᵀ) := by
    intro u v
    ext i j
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, ← tri, ← tri, ← tri,
      Matrix.mul_apply, Matrix.mul_apply]
    exact fderiv_gauge A g x hg hA u v i j
  have hc : ∀ B : Conn m W, curv B x u v = (Matrix.of fun i k => fderiv ℝ (B i k) x u v) -
      (Matrix.of fun i k => fderiv ℝ (B i k) x v u) +
      ((Matrix.of fun i k => B i k x u) * (Matrix.of fun i k => B i k x v) -
        (Matrix.of fun i k => B i k x v) * (Matrix.of fun i k => B i k x u)) := by
    intro B
    ext i j
    simp only [curv, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Finset.sum_sub_distrib]
  rw [hc, hc, hdG, hdG, hG, hG, hS]
  exact gauge_alg (g x) (a u) (a v) (D u) (D v) (P u v) (P v u) (S v u) (h' x) (hD u) (hD v) (h x)

end OMA.P41596

open OMA.P41596 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_41596.main := by
  intro m W E _ _ _ _ A
  refine ⟨fun s y hs hA v => ?_, fun hA s i j y => ?_, fun g x h hg hA v => ?_,
    fun B p s hp hs h => ?_⟩
  · simp only [euler, curv_pull A s y hs hA]
  · show (A i j (s y)).comp _ = - (A j i (s y)).comp _
    rw [hA i j, ContinuousLinearMap.neg_comp]
  · simp only [euler, curv_gauge A g x h hg hA]
    have k : ∀ τ : Equiv.Perm (Ix m), ∑ σ : Equiv.Perm (Ix m),
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin m, (g x * curv A x (v (τ (i, 0))) (v (τ (i, 1))) * (g x)ᵀ)
            (σ (i, 0)) (σ (i, 1))) =
        (g x).det * ∑ σ : Equiv.Perm (Ix m),
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin m, curv A x (v (τ (i, 0))) (v (τ (i, 1))) (σ (i, 0)) (σ (i, 1))) := by
      intro τ
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        pf_mul (g x) fun i => curv A x (v (τ (i, 0))) (v (τ (i, 1)))]
      ring
    rw [Finset.sum_congr rfl fun τ _ => k τ, ← Finset.mul_sum]
    ring
  · funext i j y
    have h1 : (fderiv ℝ p (s y)).comp (fderiv ℝ s y) = ContinuousLinearMap.id ℝ E := by
      rw [← fderiv_comp y (hp _) (hs _), show p ∘ s = id from funext h, fderiv_id]
    show ((B i j (p (s y))).comp (fderiv ℝ p (s y))).comp (fderiv ℝ s y) = B i j y
    rw [ContinuousLinearMap.comp_assoc, h1, h, ContinuousLinearMap.comp_id]
