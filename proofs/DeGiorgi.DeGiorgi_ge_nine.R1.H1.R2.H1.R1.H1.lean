import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H1_R1

-- Credit: @bigdegenenergy

/-!
Proof of `DeGiorgi.DeGiorgi_ge_nine.R1.H1.R2.H1.R1.H1` (Bombieri-De Giorgi-Giusti 1969
minimal-graph subsolution barrier in `R^8 = R^4 x R^4`).

We take the explicit quartic polynomial `W(y, z) = |y|^4 - |z|^4` on `R^8`.
Using directional 1D polynomial derivatives along lines `t |-> x + t * v`, we establish:
- `grad W(y, z) = (4 |y|^2 y, -4 |z|^2 z)`, so `|grad W|^2 = 16 (|y|^6 + |z|^6)`,
- `Delta W(y, z) = 24 (|y|^2 - |z|^2)`,
- `D^2 W(grad W, grad W) = 192 (|y|^8 - |z|^8)`,
and therefore the exact Bombieri-De Giorgi-Giusti identity
`(1 + |grad W|^2) * Delta W - D^2 W(grad W, grad W) = 24 (|y|^2 - |z|^2) + 192 (|y|^2 - |z|^2)^3 (|y|^2 + |z|^2)`,
which is strictly positive everywhere on `{|y| > |z|}`.
-/

namespace OMA.P_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H1_R1_H1

open EuclideanGeometry InnerProductSpace Set Filter Metric
open scoped Laplacian Topology

private def rSq (x : ℝ^8) : ℝ :=
  ∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2

private def sSq (x : ℝ^8) : ℝ :=
  ∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2

private def rDot (x v : ℝ^8) : ℝ :=
  ∑ i : Fin 4, x ⟨i.1, by omega⟩ * v ⟨i.1, by omega⟩

private def sDot (x v : ℝ^8) : ℝ :=
  ∑ i : Fin 4, x ⟨i.1 + 4, by omega⟩ * v ⟨i.1 + 4, by omega⟩

private def W (x : ℝ^8) : ℝ :=
  (rSq x) ^ 2 - (sSq x) ^ 2

private lemma rSq_nonneg (x : ℝ^8) : 0 ≤ rSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sSq_nonneg (x : ℝ^8) : 0 ≤ sSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma rSq_contDiff : ContDiff ℝ 2 rSq := by
  unfold rSq
  refine ContDiff.sum fun i _ => ?_
  exact (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin 8))).pow 2

private lemma sSq_contDiff : ContDiff ℝ 2 sSq := by
  unfold sSq
  refine ContDiff.sum fun i _ => ?_
  exact (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 + 4, by omega⟩ : Fin 8))).pow 2

private lemma W_contDiff : ContDiff ℝ 2 W :=
  (rSq_contDiff.pow 2).sub (sSq_contDiff.pow 2)

private lemma rSq_add_smul (x v : ℝ^8) (t : ℝ) :
    rSq (x + t • v) = rSq x + 2 * rDot x v * t + rSq v * t ^ 2 := by
  unfold rSq rDot
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : ∀ i : Fin 4,
      (x ⟨i.1, by omega⟩ + t * v ⟨i.1, by omega⟩) ^ 2 =
      (x ⟨i.1, by omega⟩) ^ 2 +
      (2 * (x ⟨i.1, by omega⟩ * v ⟨i.1, by omega⟩) * t +
      (v ⟨i.1, by omega⟩) ^ 2 * t ^ 2) := fun i => by ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma sSq_add_smul (x v : ℝ^8) (t : ℝ) :
    sSq (x + t • v) = sSq x + 2 * sDot x v * t + sSq v * t ^ 2 := by
  unfold sSq sDot
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : ∀ i : Fin 4,
      (x ⟨i.1 + 4, by omega⟩ + t * v ⟨i.1 + 4, by omega⟩) ^ 2 =
      (x ⟨i.1 + 4, by omega⟩) ^ 2 +
      (2 * (x ⟨i.1 + 4, by omega⟩ * v ⟨i.1 + 4, by omega⟩) * t +
      (v ⟨i.1 + 4, by omega⟩) ^ 2 * t ^ 2) := fun i => by ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma hasDerivAt_quad_sq (a0 a1 a2 t : ℝ) :
    HasDerivAt (fun s : ℝ => (a0 + 2 * a1 * s + a2 * s ^ 2) ^ 2)
      (2 * (a0 + 2 * a1 * t + a2 * t ^ 2) * (2 * a1 + 2 * a2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * a1 * s) (2 * a1 * 1) t :=
    (hasDerivAt_id t).const_mul (2 * a1)
  have h2 : HasDerivAt (fun s : ℝ => a2 * s ^ 2) (a2 * (↑(2 : ℕ) * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul a2
  have hq : HasDerivAt (fun s : ℝ => a0 + 2 * a1 * s + a2 * s ^ 2)
      (0 + 2 * a1 * 1 + a2 * (↑(2 : ℕ) * t ^ (2 - 1))) t :=
    ((hasDerivAt_const t a0).add h1).add h2
  have hp : HasDerivAt (fun s : ℝ => (a0 + 2 * a1 * s + a2 * s ^ 2) ^ 2)
      (↑(2 : ℕ) * (a0 + 2 * a1 * t + a2 * t ^ 2) ^ (2 - 1) *
        (0 + 2 * a1 * 1 + a2 * (↑(2 : ℕ) * t ^ (2 - 1)))) t :=
    hq.pow 2
  have heq : (↑(2 : ℕ) : ℝ) * (a0 + 2 * a1 * t + a2 * t ^ 2) ^ (2 - 1) *
        (0 + 2 * a1 * 1 + a2 * ((↑(2 : ℕ) : ℝ) * t ^ (2 - 1))) =
      2 * (a0 + 2 * a1 * t + a2 * t ^ 2) * (2 * a1 + 2 * a2 * t) := by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  exact heq ▸ hp

private lemma hasDerivAt_quad_sq_deriv (a0 a1 a2 : ℝ) :
    HasDerivAt (fun s : ℝ => 2 * (a0 + 2 * a1 * s + a2 * s ^ 2) * (2 * a1 + 2 * a2 * s))
      (8 * a1 ^ 2 + 4 * a0 * a2) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * a1 * s) (2 * a1 * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_mul (2 * a1)
  have h2 : HasDerivAt (fun s : ℝ => a2 * s ^ 2) (a2 * (↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_mul a2
  have hq : HasDerivAt (fun s : ℝ => a0 + 2 * a1 * s + a2 * s ^ 2)
      (0 + 2 * a1 * 1 + a2 * (↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    ((hasDerivAt_const (0 : ℝ) a0).add h1).add h2
  have hr : HasDerivAt (fun s : ℝ => 2 * a1 + 2 * a2 * s) (0 + 2 * a2 * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (2 * a1)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * a2))
  have hm := (hq.const_mul 2).mul hr
  have heq : (2 * (0 + 2 * a1 * 1 + a2 * ((↑(2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1)))) *
        (2 * a1 + 2 * a2 * 0) +
      (2 * (a0 + 2 * a1 * 0 + a2 * (0 : ℝ) ^ 2)) * (0 + 2 * a2 * 1) =
      8 * a1 ^ 2 + 4 * a0 * a2 := by
    norm_num; ring
  exact heq ▸ hm

private lemma deriv_W_line (x v : ℝ^8) (t : ℝ) :
    deriv (fun s : ℝ => W (x + s • v)) t =
      2 * (rSq x + 2 * rDot x v * t + rSq v * t ^ 2) * (2 * rDot x v + 2 * rSq v * t) -
      2 * (sSq x + 2 * sDot x v * t + sSq v * t ^ 2) * (2 * sDot x v + 2 * sSq v * t) := by
  have heq : (fun s : ℝ => W (x + s • v)) =
      fun s : ℝ => (rSq x + 2 * rDot x v * s + rSq v * s ^ 2) ^ 2 -
        (sSq x + 2 * sDot x v * s + sSq v * s ^ 2) ^ 2 := by
    funext s
    simp only [W, rSq_add_smul, sSq_add_smul]
  rw [heq]
  exact ((hasDerivAt_quad_sq (rSq x) (rDot x v) (rSq v) t).sub
    (hasDerivAt_quad_sq (sSq x) (sDot x v) (sSq v) t)).deriv

private lemma deriv_deriv_W_line (x v : ℝ^8) :
    deriv (deriv (fun s : ℝ => W (x + s • v))) 0 =
      (8 * (rDot x v) ^ 2 + 4 * rSq x * rSq v) - (8 * (sDot x v) ^ 2 + 4 * sSq x * sSq v) := by
  have heq : deriv (fun s : ℝ => W (x + s • v)) =
      fun s : ℝ =>
        2 * (rSq x + 2 * rDot x v * s + rSq v * s ^ 2) * (2 * rDot x v + 2 * rSq v * s) -
        2 * (sSq x + 2 * sDot x v * s + sSq v * s ^ 2) * (2 * sDot x v + 2 * sSq v * s) :=
    funext (deriv_W_line x v)
  rw [heq]
  exact ((hasDerivAt_quad_sq_deriv (rSq x) (rDot x v) (rSq v)).sub
    (hasDerivAt_quad_sq_deriv (sSq x) (sDot x v) (sSq v))).deriv

private lemma fderiv_W_apply (x v : ℝ^8) :
    fderiv ℝ W x v = 4 * rSq x * rDot x v - 4 * sSq x * sDot x v := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have h1 := (W_contDiff.differentiable (by norm_num) (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hfd : fderiv ℝ W x v = deriv (fun s : ℝ => W (x + s • v)) 0 := by
    simpa [Function.comp_def] using h1.deriv.symm
  rw [hfd, deriv_W_line]
  ring

private lemma iteratedFDeriv_two_W_diag (x v : ℝ^8) :
    iteratedFDeriv ℝ 2 W x ![v, v] =
      (8 * (rDot x v) ^ 2 + 4 * rSq x * rSq v) - (8 * (sDot x v) ^ 2 + 4 * sSq x * sSq v) := by
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  have h1 (t : ℝ) :=
    (W_contDiff.differentiable (by norm_num) (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h2 : ContDiff ℝ 1 (fderiv ℝ W) := W_contDiff.fderiv_right (by norm_num)
  have h3 := ((h2.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  have he : deriv (fun t : ℝ => W (x + t • v)) = fun t => fderiv ℝ W (x + t • v) v :=
    funext fun t => (h1 t).deriv
  have hdiag : iteratedFDeriv ℝ 2 W x ![v, v] = deriv (deriv (fun t : ℝ => W (x + t • v))) 0 := by
    rw [he, iteratedFDeriv_two_apply]
    simpa using h3.deriv.symm
  rw [hdiag, deriv_deriv_W_line]

private lemma rDot_single (x : ℝ^8) (j : Fin 8) :
    rDot x (EuclideanSpace.single j (1 : ℝ)) = if j.1 < 4 then x j else 0 := by
  unfold rDot
  fin_cases j <;> simp [Fin.sum_univ_four]

private lemma sDot_single (x : ℝ^8) (j : Fin 8) :
    sDot x (EuclideanSpace.single j (1 : ℝ)) = if j.1 < 4 then 0 else x j := by
  unfold sDot
  fin_cases j <;> simp [Fin.sum_univ_four]

private lemma rSq_single (j : Fin 8) :
    rSq (EuclideanSpace.single j (1 : ℝ)) = if j.1 < 4 then 1 else 0 := by
  unfold rSq
  rw [Fin.sum_univ_four]
  fin_cases j <;> simp

private lemma sSq_single (j : Fin 8) :
    sSq (EuclideanSpace.single j (1 : ℝ)) = if j.1 < 4 then 0 else 1 := by
  unfold sSq
  rw [Fin.sum_univ_four]
  fin_cases j <;> simp

private lemma fderiv_W_single (x : ℝ^8) (j : Fin 8) :
    fderiv ℝ W x (EuclideanSpace.single j (1 : ℝ)) =
      if j.1 < 4 then 4 * rSq x * x j else -4 * sSq x * x j := by
  rw [fderiv_W_apply, rDot_single, sDot_single]
  split_ifs <;> ring

private lemma laplacian_W (x : ℝ^8) : (Δ W) x = 24 * (rSq x - sSq x) := by
  let b := EuclideanSpace.basisFun (Fin 8) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis W b]
  have hterm : ∀ j : Fin 8,
      iteratedFDeriv ℝ 2 W x ![b j, b j] =
        if j.1 < 4 then 8 * (x j) ^ 2 + 4 * rSq x else -(8 * (x j) ^ 2 + 4 * sSq x) := by
    intro j
    have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by simp [b]
    rw [hbj, iteratedFDeriv_two_W_diag, rDot_single, sDot_single, rSq_single, sSq_single]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eight]
  have h0 : ((0 : Fin 8).1 < 4) := by decide
  have h1 : ((1 : Fin 8).1 < 4) := by decide
  have h2 : ((2 : Fin 8).1 < 4) := by decide
  have h3 : ((3 : Fin 8).1 < 4) := by decide
  have h4 : ¬ ((4 : Fin 8).1 < 4) := by decide
  have h5 : ¬ ((5 : Fin 8).1 < 4) := by decide
  have h6 : ¬ ((6 : Fin 8).1 < 4) := by decide
  have h7 : ¬ ((7 : Fin 8).1 < 4) := by decide
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
  have hr : rSq x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    unfold rSq; rw [Fin.sum_univ_four]; rfl
  have hs : sSq x = (x 4) ^ 2 + (x 5) ^ 2 + (x 6) ^ 2 + (x 7) ^ 2 := by
    unfold sSq; rw [Fin.sum_univ_four]; rfl
  rw [hr, hs]
  ring

private lemma norm_sq_eq_rSq_add_sSq (v : ℝ^8) : ‖v‖ ^ 2 = rSq v + sSq v := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold rSq sSq
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_eight, Fin.sum_univ_four]
  change (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 +
      (v 4) ^ 2 + (v 5) ^ 2 + (v 6) ^ 2 + (v 7) ^ 2 =
    ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) +
    ((v 4) ^ 2 + (v 5) ^ 2 + (v 6) ^ 2 + (v 7) ^ 2)
  ring

private lemma grad_W_apply (x : ℝ^8) (j : Fin 8) :
    (∑ i : Fin 8, fderiv ℝ W x (EuclideanSpace.single i (1 : ℝ)) •
      EuclideanSpace.single i (1 : ℝ)) j =
      if j.1 < 4 then 4 * rSq x * x j else -4 * sSq x * x j := by
  have hsum : (∑ i : Fin 8, fderiv ℝ W x (EuclideanSpace.single i (1 : ℝ)) •
      EuclideanSpace.single i (1 : ℝ)) j =
      ∑ i : Fin 8, (fderiv ℝ W x (EuclideanSpace.single i (1 : ℝ)) •
        EuclideanSpace.single i (1 : ℝ)) j :=
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) j)
      (fun i : Fin 8 => fderiv ℝ W x (EuclideanSpace.single i (1 : ℝ)) •
        EuclideanSpace.single i (1 : ℝ)) Finset.univ
  rw [hsum]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact fderiv_W_single x j

private lemma minGraphOp_W (x : ℝ^8) :
    let g : ℝ^8 :=
      ∑ i : Fin 8, fderiv ℝ W x (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
    (1 + ‖g‖ ^ 2) * (Δ W) x - iteratedFDeriv ℝ 2 W x ![g, g] =
      24 * (rSq x - sSq x) + 192 * (rSq x - sSq x) ^ 3 * (rSq x + sSq x) := by
  intro g
  have hg_lo : ∀ i : Fin 4, g ⟨i.1, by omega⟩ = 4 * rSq x * x ⟨i.1, by omega⟩ := fun i => by
    have h := grad_W_apply x ⟨i.1, by omega⟩
    have hi : (⟨i.1, by omega⟩ : Fin 8).1 < 4 := i.2
    simpa [g, hi] using h
  have hg_hi : ∀ i : Fin 4, g ⟨i.1 + 4, by omega⟩ = -4 * sSq x * x ⟨i.1 + 4, by omega⟩ := fun i => by
    have h := grad_W_apply x ⟨i.1 + 4, by omega⟩
    have hi : ¬ (⟨i.1 + 4, by omega⟩ : Fin 8).1 < 4 := by simp
    simpa [g, hi] using h
  have hrDot : rDot x g = 4 * (rSq x) ^ 2 := by
    unfold rDot
    simp_rw [hg_lo]
    have h1 : ∀ i : Fin 4,
        x ⟨i.1, by omega⟩ * (4 * rSq x * x ⟨i.1, by omega⟩) =
        (4 * rSq x) * (x ⟨i.1, by omega⟩) ^ 2 := fun i => by ring
    simp_rw [h1, ← Finset.mul_sum]
    change (4 * rSq x) * rSq x = 4 * (rSq x) ^ 2
    ring
  have hsDot : sDot x g = -4 * (sSq x) ^ 2 := by
    unfold sDot
    simp_rw [hg_hi]
    have h1 : ∀ i : Fin 4,
        x ⟨i.1 + 4, by omega⟩ * (-4 * sSq x * x ⟨i.1 + 4, by omega⟩) =
        (-4 * sSq x) * (x ⟨i.1 + 4, by omega⟩) ^ 2 := fun i => by ring
    simp_rw [h1, ← Finset.mul_sum]
    change (-4 * sSq x) * sSq x = -4 * (sSq x) ^ 2
    ring
  have hrSq : rSq g = 16 * (rSq x) ^ 3 := by
    have hsum : rSq g = ∑ i : Fin 4, (g ⟨i.1, by omega⟩) ^ 2 := rfl
    rw [hsum]
    simp_rw [hg_lo]
    have h1 : ∀ i : Fin 4,
        (4 * rSq x * x ⟨i.1, by omega⟩) ^ 2 =
        (16 * (rSq x) ^ 2) * (x ⟨i.1, by omega⟩) ^ 2 := fun i => by ring
    simp_rw [h1, ← Finset.mul_sum]
    change (16 * (rSq x) ^ 2) * rSq x = 16 * (rSq x) ^ 3
    ring
  have hsSq : sSq g = 16 * (sSq x) ^ 3 := by
    have hsum : sSq g = ∑ i : Fin 4, (g ⟨i.1 + 4, by omega⟩) ^ 2 := rfl
    rw [hsum]
    simp_rw [hg_hi]
    have h1 : ∀ i : Fin 4,
        (-4 * sSq x * x ⟨i.1 + 4, by omega⟩) ^ 2 =
        (16 * (sSq x) ^ 2) * (x ⟨i.1 + 4, by omega⟩) ^ 2 := fun i => by ring
    simp_rw [h1, ← Finset.mul_sum]
    change (16 * (sSq x) ^ 2) * sSq x = 16 * (sSq x) ^ 3
    ring
  rw [norm_sq_eq_rSq_add_sSq g, laplacian_W, iteratedFDeriv_two_W_diag, hrDot, hsDot, hrSq, hsSq]
  ring

private lemma rSq_swap (x : ℝ^8) :
    rSq (WithLp.toLp 2 (fun i : Fin 8 => x ⟨(i.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩)) = sSq x := by
  unfold rSq sSq
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((i.1 + 4) % 8) = i.1 + 4 := Nat.mod_eq_of_lt (by omega)
  simp [h]

private lemma sSq_swap (x : ℝ^8) :
    sSq (WithLp.toLp 2 (fun i : Fin 8 => x ⟨(i.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩)) = rSq x := by
  unfold rSq sSq
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((i.1 + 4 + 4) % 8) = i.1 := by omega
  simp [h]

end OMA.P_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H1_R1_H1

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H1_R1.H1 := by
  open OMA.P_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H1_R1_H1 in
  refine ⟨W, W_contDiff, ?_, ?_, ?_, ?_⟩
  · intro x y hr hs
    change (rSq x) ^ 2 - (sSq x) ^ 2 = (rSq y) ^ 2 - (sSq y) ^ 2
    rw [show rSq x = rSq y from hr, show sSq x = sSq y from hs]
  · intro x
    unfold W
    rw [rSq_swap, sSq_swap]
    ring
  · intro x hlt
    have hr0 : 0 ≤ rSq x := rSq_nonneg x
    have hs0 : 0 ≤ sSq x := sSq_nonneg x
    have hdiff : 0 < rSq x - sSq x := sub_pos.mpr hlt
    have hsum : 0 < rSq x + sSq x := by linarith
    refine ⟨?_, ?_⟩
    · change 0 < (rSq x) ^ 2 - (sSq x) ^ 2
      have hfac : (rSq x) ^ 2 - (sSq x) ^ 2 = (rSq x - sSq x) * (rSq x + sSq x) := by ring
      rw [hfac]
      positivity
    · dsimp only
      rw [minGraphOp_W x]
      positivity
  · intro M
    let t : ℝ := max 1 (|M| + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have htM : |M| + 1 ≤ t := le_max_right _ _
    refine ⟨t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ), ?_, ?_⟩
    · have hr : rSq (t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) = t ^ 2 := by
        unfold rSq
        simp
      have hs : sSq (t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) = 0 := by
        unfold sSq
        simp
      change sSq (t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) <
        rSq (t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))
      rw [hr, hs]
      positivity
    · have hr : rSq (t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) = t ^ 2 := by
        unfold rSq
        simp
      have hs : sSq (t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) = 0 := by
        unfold sSq
        simp
      change M < (rSq (t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) ^ 2 -
        (sSq (t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) ^ 2
      rw [hr, hs]
      have hM : M ≤ |M| := le_abs_self M
      have ht_le_t4 : t ≤ t ^ 4 := by
        have ht2 : t ≤ t ^ 2 := by nlinarith
        have ht3 : t ^ 2 ≤ t ^ 3 := by nlinarith
        nlinarith
      nlinarith
