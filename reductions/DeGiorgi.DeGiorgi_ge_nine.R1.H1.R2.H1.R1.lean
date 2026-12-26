import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2

-- Credit: @bigdegenenergy

/-!
Sub-reduction `DeGiorgi.DeGiorgi_ge_nine.R1.H1.R2.H1.R1` of the 9D Allen-Cahn barrier pillar
`DeGiorgi.DeGiorgi_ge_nine.R1.H1.R2.H1`.

This reduction separates the Bombieri-De Giorgi-Giusti (1969) minimal graph construction and
the del Pino-Kowalczyk-Wei (2011) Allen-Cahn lifting from the 9D orthogonal symmetry and
vertical-shift barrier pairing:
- `H1`: Existence of a `C^2` `O(4) x O(4)`-invariant, swap-antisymmetric strict subsolution
  barrier `W : R^8 -> R` of the minimal graph equation on `{|y| > |z|}` (witnessed by
  `W(y, z) = |y|^4 - |z|^4`).
- `H2`: Bombieri-De Giorgi-Giusti minimal graph existence: from a minimal-graph subsolution
  barrier on `R^8`, there exists an entire `C^2` `O(4) x O(4)`-invariant, swap-antisymmetric,
  unbounded minimal graph `F : R^8 -> R`.
- `H3`: del Pino-Kowalczyk-Wei Allen-Cahn subsolution construction along a BDG minimal graph `F`:
  produces a single `C^2` Allen-Cahn subsolution `v : R^9 -> [-1, 1]` that is vertically
  nondecreasing, horizontally reflection-symmetric, antisymmetry-ordered under the orthogonal
  involution `(x_0, y, z) |-> (-x_0, z, y)`, and positive at both `A * e_0` and `p - A * e_0`
  for some `A > 0` and `p` with `p 0 = 0`.
- `main`: Proves `OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2.H1` unconditionally from `H1`, `H2`,
  and `H3` by constructing the shifted subsolution `u_sub(x) = v(x - A * e_0)` and the
  reflected-negated supersolution `u_sup(x) = -v(swapFlip(x - A * e_0))`, proving Laplacian
  invariance under `swapFlip` and translation, and verifying all barrier inequalities.
-/

namespace OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H1_R1

open EuclideanGeometry InnerProductSpace Set Filter Metric
open scoped Laplacian Topology

/-- Pillar 1 (Bombieri-De Giorgi-Giusti 1969 barrier):
Existence of a `C^2` `O(4) x O(4)`-invariant, swap-antisymmetric function `W : R^8 -> R`
that is strictly positive and a strict subsolution of the minimal graph equation on
`{|y| > |z|}` and unbounded above on `{|y| > |z|}`. -/
def H1 : Prop :=
  ∃ W : ℝ^8 → ℝ,
    ContDiff ℝ 2 W ∧
    (∀ x y : ℝ^8,
      (∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2) = (∑ i : Fin 4, (y ⟨i.1, by omega⟩) ^ 2) →
      (∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2) = (∑ i : Fin 4, (y ⟨i.1 + 4, by omega⟩) ^ 2) →
      W x = W y) ∧
    (∀ x : ℝ^8,
      W (WithLp.toLp 2 (fun i : Fin 8 => x ⟨(i.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩)) = -W x) ∧
    (∀ x : ℝ^8,
      (∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2) < (∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2) →
      0 < W x ∧
      let g : ℝ^8 :=
        ∑ i : Fin 8, fderiv ℝ W x (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
      0 < (1 + ‖g‖ ^ 2) * (Δ W) x - iteratedFDeriv ℝ 2 W x ![g, g]) ∧
    (∀ M : ℝ, ∃ x : ℝ^8,
      (∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2) < (∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2) ∧
      M < W x)

/-- Pillar 2 (Bombieri-De Giorgi-Giusti 1969 entire minimal graph):
From a BDG minimal-graph subsolution barrier on `R^8`, there exists an entire `C^2`
`O(4) x O(4)`-invariant, swap-antisymmetric minimal graph `F : R^8 -> R` that is unbounded
above. -/
def H2 : Prop :=
  (∃ W : ℝ^8 → ℝ,
    ContDiff ℝ 2 W ∧
    (∀ x y : ℝ^8,
      (∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2) = (∑ i : Fin 4, (y ⟨i.1, by omega⟩) ^ 2) →
      (∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2) = (∑ i : Fin 4, (y ⟨i.1 + 4, by omega⟩) ^ 2) →
      W x = W y) ∧
    (∀ x : ℝ^8,
      W (WithLp.toLp 2 (fun i : Fin 8 => x ⟨(i.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩)) = -W x) ∧
    (∀ x : ℝ^8,
      (∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2) < (∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2) →
      0 < W x ∧
      let g : ℝ^8 :=
        ∑ i : Fin 8, fderiv ℝ W x (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
      0 < (1 + ‖g‖ ^ 2) * (Δ W) x - iteratedFDeriv ℝ 2 W x ![g, g]) ∧
    (∀ M : ℝ, ∃ x : ℝ^8,
      (∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2) < (∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2) ∧
      M < W x)) →
  ∃ F : ℝ^8 → ℝ,
    ContDiff ℝ 2 F ∧
    (∀ x y : ℝ^8,
      (∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2) = (∑ i : Fin 4, (y ⟨i.1, by omega⟩) ^ 2) →
      (∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2) = (∑ i : Fin 4, (y ⟨i.1 + 4, by omega⟩) ^ 2) →
      F x = F y) ∧
    (∀ x : ℝ^8,
      F (WithLp.toLp 2 (fun i : Fin 8 => x ⟨(i.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩)) = -F x) ∧
    (∀ x : ℝ^8,
      let g : ℝ^8 :=
        ∑ i : Fin 8, fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
      (1 + ‖g‖ ^ 2) * (Δ F) x - iteratedFDeriv ℝ 2 F x ![g, g] = 0) ∧
    (∀ M : ℝ, ∃ x : ℝ^8, M < F x)

/-- Pillar 3 (del Pino-Kowalczyk-Wei 2011 Allen-Cahn subsolution along a BDG minimal graph):
Given an entire `C^2` `O(4) x O(4)`-invariant, swap-antisymmetric, unbounded minimal graph
`F : R^8 -> R`, there exists a single `C^2` Allen-Cahn subsolution `v : R^9 -> [-1, 1]` that
is vertically nondecreasing, horizontally reflection-symmetric, antisymmetry-ordered under
`(x_0, y, z) |-> (-x_0, z, y)`, and positive at both `A * e_0` and `p - A * e_0` for some
`A > 0` and `p` with `p 0 = 0`. -/
def H3 : Prop :=
  ∀ F : ℝ^8 → ℝ,
    ContDiff ℝ 2 F →
    (∀ x y : ℝ^8,
      (∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2) = (∑ i : Fin 4, (y ⟨i.1, by omega⟩) ^ 2) →
      (∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2) = (∑ i : Fin 4, (y ⟨i.1 + 4, by omega⟩) ^ 2) →
      F x = F y) →
    (∀ x : ℝ^8,
      F (WithLp.toLp 2 (fun i : Fin 8 => x ⟨(i.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩)) = -F x) →
    (∀ x : ℝ^8,
      let g : ℝ^8 :=
        ∑ i : Fin 8, fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
      (1 + ‖g‖ ^ 2) * (Δ F) x - iteratedFDeriv ℝ 2 F x ![g, g] = 0) →
    (∀ M : ℝ, ∃ x : ℝ^8, M < F x) →
    ∃ v : ℝ^9 → ℝ,
      ContDiff ℝ 2 v ∧
      (∀ x : ℝ^9, -1 ≤ v x ∧ v x ≤ 1) ∧
      (∀ x : ℝ^9, 0 ≤ (Δ v) x + v x - (v x) ^ 3) ∧
      (∀ x : ℝ^9, ∀ h : ℝ, 0 ≤ h →
        v x ≤ v (x + h • EuclideanSpace.single (0 : Fin 9) (1 : ℝ))) ∧
      (∀ x : ℝ^9,
        v ((2 : ℝ) • (x 0 • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) - x) = v x) ∧
      (∀ x : ℝ^9,
        v x + v (WithLp.toLp 2 (fun i : Fin 9 =>
          if h0 : i.1 = 0 then -(x 0)
          else if h4 : i.1 ≤ 4 then x ⟨i.1 + 4, by omega⟩
          else x ⟨i.1 - 4, by omega⟩)) ≤ 0) ∧
      (∃ A : ℝ, 0 < A ∧
        0 < v (A • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) ∧
        ∃ p : ℝ^9, p 0 = 0 ∧
          0 < v (p - A • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)))

section

private def swapIdx9 (i : Fin 9) : Fin 9 :=
  if h0 : i.1 = 0 then 0
  else if h4 : i.1 ≤ 4 then ⟨i.1 + 4, by omega⟩
  else ⟨i.1 - 4, by omega⟩

private noncomputable def swapFlip : ℝ^9 →L[ℝ] ℝ^9 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 9 =>
        if h0 : i.1 = 0 then -(x 0)
        else if h4 : i.1 ≤ 4 then x ⟨i.1 + 4, by omega⟩
        else x ⟨i.1 - 4, by omega⟩)
      map_add' := fun x y => by
        ext i
        change (if h0 : i.1 = 0 then -(x 0 + y 0)
          else if h4 : i.1 ≤ 4 then (x + y) ⟨i.1 + 4, by omega⟩
          else (x + y) ⟨i.1 - 4, by omega⟩) =
          (if h0 : i.1 = 0 then -(x 0)
          else if h4 : i.1 ≤ 4 then x ⟨i.1 + 4, by omega⟩
          else x ⟨i.1 - 4, by omega⟩) +
          (if h0 : i.1 = 0 then -(y 0)
          else if h4 : i.1 ≤ 4 then y ⟨i.1 + 4, by omega⟩
          else y ⟨i.1 - 4, by omega⟩)
        split_ifs <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        change (if h0 : i.1 = 0 then -(c * x 0)
          else if h4 : i.1 ≤ 4 then c * x ⟨i.1 + 4, by omega⟩
          else c * x ⟨i.1 - 4, by omega⟩) =
          c * (if h0 : i.1 = 0 then -(x 0)
          else if h4 : i.1 ≤ 4 then x ⟨i.1 + 4, by omega⟩
          else x ⟨i.1 - 4, by omega⟩)
        split_ifs <;> ring }

private lemma swapIdx9_involutive (i : Fin 9) : swapIdx9 (swapIdx9 i) = i := by
  fin_cases i <;> decide

private def swapPerm9 : Equiv.Perm (Fin 9) :=
  { toFun := swapIdx9
    invFun := swapIdx9
    left_inv := swapIdx9_involutive
    right_inv := swapIdx9_involutive }

private lemma swapFlip_single_zero :
    swapFlip (EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) =
    -(EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) := by
  ext i
  change (if h0 : i.1 = 0 then -(EuclideanSpace.single (0 : Fin 9) (1 : ℝ) 0)
    else if h4 : i.1 ≤ 4 then EuclideanSpace.single (0 : Fin 9) (1 : ℝ) ⟨i.1 + 4, by omega⟩
    else EuclideanSpace.single (0 : Fin 9) (1 : ℝ) ⟨i.1 - 4, by omega⟩) =
    -(EuclideanSpace.single (0 : Fin 9) (1 : ℝ) i)
  fin_cases i <;> simp

private lemma swapFlip_single_ne_zero {i : Fin 9} (hi : i ≠ 0) :
    swapFlip (EuclideanSpace.single i (1 : ℝ)) =
    EuclideanSpace.single (swapIdx9 i) (1 : ℝ) := by
  ext j
  change (if h0 : j.1 = 0 then -(EuclideanSpace.single i (1 : ℝ) 0)
    else if h4 : j.1 ≤ 4 then EuclideanSpace.single i (1 : ℝ) ⟨j.1 + 4, by omega⟩
    else EuclideanSpace.single i (1 : ℝ) ⟨j.1 - 4, by omega⟩) =
    EuclideanSpace.single (swapIdx9 i) (1 : ℝ) j
  fin_cases i <;> fin_cases j <;> simp_all [swapIdx9]

private lemma laplacian_comp_swapFlip {v : ℝ^9 → ℝ} (hv : ContDiff ℝ 2 v) (x : ℝ^9) :
    (Δ (v ∘ swapFlip)) x = (Δ v) (swapFlip x) := by
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (v ∘ swapFlip) b,
      laplacian_eq_iteratedFDeriv_orthonormalBasis v b]
  have hterm : ∀ i : Fin 9,
      iteratedFDeriv ℝ 2 (v ∘ swapFlip) x ![b i, b i] =
      iteratedFDeriv ℝ 2 v (swapFlip x) ![b (swapPerm9 i), b (swapPerm9 i)] := by
    intro i
    have hcomp := swapFlip.iteratedFDeriv_comp_right (i := 2) hv x (by norm_num)
    have hval := congrFun (congrArg DFunLike.coe hcomp) ![b i, b i]
    rw [hval]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    by_cases hi : i = 0
    · subst hi
      have harg : (fun k : Fin 2 => swapFlip (![b 0, b 0] k)) = ![-b 0, -b 0] := by
        funext k
        fin_cases k <;> simp [b, swapFlip_single_zero]
      have hperm0 : swapPerm9 0 = 0 := by decide
      rw [harg, hperm0, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, neg_apply, neg_neg]
    · congr 1
      funext k
      fin_cases k <;> simp [b, swapPerm9, swapFlip_single_ne_zero hi]
  calc
    ∑ i : Fin 9, iteratedFDeriv ℝ 2 (v ∘ swapFlip) x ![b i, b i]
      = ∑ i : Fin 9, iteratedFDeriv ℝ 2 v (swapFlip x) ![b (swapPerm9 i), b (swapPerm9 i)] :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = ∑ i : Fin 9, iteratedFDeriv ℝ 2 v (swapFlip x) ![b i, b i] :=
        Equiv.sum_comp swapPerm9 (fun j => iteratedFDeriv ℝ 2 v (swapFlip x) ![b j, b j])

private lemma laplacian_neg_apply (f : ℝ^9 → ℝ) (x : ℝ^9) :
    (Δ (fun y => -f y)) x = -((Δ f) x) := by
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y => -f y) b,
      laplacian_eq_iteratedFDeriv_orthonormalBasis f b, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hneg : iteratedFDeriv ℝ 2 (-f) x = -(iteratedFDeriv ℝ 2 f x) :=
    iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := 2) (f := f) (x := x)
  change iteratedFDeriv ℝ 2 (-f) x ![b i, b i] = -(iteratedFDeriv ℝ 2 f x ![b i, b i])
  rw [hneg]
  rfl

private lemma laplacian_comp_sub_const (v : ℝ^9 → ℝ) (c x : ℝ^9) :
    (Δ (fun y => v (y - c))) x = (Δ v) (x - c) := by
  have heq : (fun y : ℝ^9 => v (y - c)) = (fun y : ℝ^9 => v (y + (-c))) := by
    funext y; rw [sub_eq_add_neg]
  rw [heq, sub_eq_add_neg]
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]

end

theorem main : H1 → H2 → H3 → OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2.H1 := by
  intro h1 h2 h3
  obtain ⟨F, hF_reg, hF_rad, hF_swap, hF_min, hF_unb⟩ := h2 h1
  obtain ⟨v, hv_reg, hv_bd, hv_pde, hv_mono, hv_refl, hv_anti, A, hA_pos, hvA, p, hp0, hvp⟩ :=
    h3 F hF_reg hF_rad hF_swap hF_min hF_unb
  let e : ℝ^9 := EuclideanSpace.single (0 : Fin 9) (1 : ℝ)
  let u_sub : ℝ^9 → ℝ := fun x => v (x - A • e)
  let u_sup : ℝ^9 → ℝ := fun x => -v (swapFlip (x - A • e))
  refine ⟨u_sub, u_sup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hv_reg.comp (contDiff_id.sub contDiff_const)
  · exact (hv_reg.comp (swapFlip.contDiff.comp (contDiff_id.sub contDiff_const))).neg
  · intro x
    have h1x := hv_bd (x - A • e)
    have h2x := hv_bd (swapFlip (x - A • e))
    have hax : v (x - A • e) + v (swapFlip (x - A • e)) ≤ 0 := hv_anti (x - A • e)
    exact ⟨h1x.1, by linarith, by linarith⟩
  · intro x
    have hlap : (Δ u_sub) x = (Δ v) (x - A • e) := laplacian_comp_sub_const v (A • e) x
    rw [hlap]
    exact hv_pde (x - A • e)
  · intro x
    have hneg : (Δ u_sup) x = -((Δ (fun y => v (swapFlip (y - A • e)))) x) :=
      laplacian_neg_apply (fun y => v (swapFlip (y - A • e))) x
    have hsub : (Δ (fun y => v (swapFlip (y - A • e)))) x =
        (Δ (v ∘ swapFlip)) (x - A • e) :=
      laplacian_comp_sub_const (v ∘ swapFlip) (A • e) x
    have hsf : (Δ (v ∘ swapFlip)) (x - A • e) = (Δ v) (swapFlip (x - A • e)) :=
      laplacian_comp_swapFlip hv_reg (x - A • e)
    rw [hneg, hsub, hsf]
    have hpde := hv_pde (swapFlip (x - A • e))
    change -((Δ v) (swapFlip (x - A • e))) + (-v (swapFlip (x - A • e))) -
      (-v (swapFlip (x - A • e))) ^ 3 ≤ 0
    linarith [show (-v (swapFlip (x - A • e))) ^ 3 = -(v (swapFlip (x - A • e))) ^ 3 by ring]
  · intro x h hh
    change v (x - A • e) ≤ v (x + h • e - A • e)
    have heq : x + h • e - A • e = (x - A • e) + h • e := by abel
    rw [heq]
    exact hv_mono (x - A • e) h hh
  · intro x
    change v (((2 : ℝ) • (x 0 • e) - x) - A • e) = v (x - A • e)
    have heq : ((2 : ℝ) • (x 0 • e) - x) - A • e =
        (2 : ℝ) • ((x - A • e) 0 • e) - (x - A • e) := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [e]; ring
      · simp [e, hi]
    rw [heq]
    exact hv_refl (x - A • e)
  · refine ⟨p, hp0, ?_⟩
    have hsf0 : swapFlip (0 - A • e) = A • e := by
      rw [zero_sub, map_neg, map_smul, swapFlip_single_zero, smul_neg, neg_neg]
    change -v (swapFlip (0 - A • e)) < v (p - A • e)
    rw [hsf0]
    linarith
  · refine ⟨0, 2 * A, by linarith, ?_⟩
    have hsf0 : swapFlip ((0 : ℝ) • e - A • e) = A • e := by
      rw [zero_smul, zero_sub, map_neg, map_smul, swapFlip_single_zero, smul_neg, neg_neg]
    have h2A : (2 * A) • e - A • e = A • e := by
      rw [← sub_smul]; ring_nf
    change -v (swapFlip ((0 : ℝ) • e - A • e)) < v ((2 * A) • e - A • e)
    rw [hsf0, h2A]
    linarith

end OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H1_R1
