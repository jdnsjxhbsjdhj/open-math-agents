import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Proof of `DeGiorgi.DeGiorgi_ge_nine.R1.H1.R1.H1.R1.H1`:
for `W(w) = u(w)^2 - v(w)^2` on `ℝ^8` with `u(w) = ∑_{i < 4} w_i^2` and
`v(w) = ∑_{i < 4} w_{i+4}^2`, direct computation of coordinate directional
derivatives and the Laplacian gives the exact identity
`(1 + |∇W|^2) ΔW - ∇W^T (D^2 W) ∇W = 24 (u - v) + 192 (u + v) (u - v)^3`,
which is strictly positive whenever `v < u`.
-/

open scoped Laplacian

namespace DeGiorgiH1Proof

private def uBlock (w : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  ∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2

private def vBlock (w : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  ∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2

private def Wfn (w : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  (uBlock w) ^ 2 - (vBlock w) ^ 2

private lemma contDiff_uBlock : ContDiff ℝ 3 uBlock := by
  refine ContDiff.sum fun i _ => ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, by omega⟩ : Fin 8) :
    EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)).contDiff.pow 2

private lemma contDiff_vBlock : ContDiff ℝ 3 vBlock := by
  refine ContDiff.sum fun i _ => ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val + 4, by omega⟩ : Fin 8) :
    EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)).contDiff.pow 2

private lemma contDiff_Wfn : ContDiff ℝ 3 Wfn :=
  (contDiff_uBlock.pow 2).sub (contDiff_vBlock.pow 2)

private lemma hasDerivAt_coord_line (w : EuclideanSpace ℝ (Fin 8)) (k i : Fin 8) :
    HasDerivAt (fun t : ℝ => (w + t • EuclideanSpace.single i (1 : ℝ)) k)
      (if k = i then (1 : ℝ) else 0) 0 := by
  have hcoord : (fun t : ℝ => (w + t • EuclideanSpace.single i (1 : ℝ)) k) =
      fun t : ℝ => w k + t * (if k = i then (1 : ℝ) else 0) := by
    ext t
    simp [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  rw [hcoord]
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const (if k = i then (1 : ℝ) else 0)).const_add (w k)
  rwa [one_mul] at h

private lemma hasDerivAt_uBlock_line (w : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    HasDerivAt (fun t : ℝ => uBlock (w + t • EuclideanSpace.single i (1 : ℝ)))
      (if i.val < 4 then 2 * w i else 0) 0 := by
  unfold uBlock
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 4)),
      HasDerivAt (fun t : ℝ => ((w + t • EuclideanSpace.single i (1 : ℝ)) ⟨k.val, by omega⟩) ^ 2)
        (2 * w ⟨k.val, by omega⟩ * (if (⟨k.val, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0)) 0 := by
    intro k _
    have hsq := (hasDerivAt_coord_line w ⟨k.val, by omega⟩ i).pow 2
    have hder : (2 : ℕ) * ((w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) ⟨k.val, by omega⟩) ^
        (2 - 1) * (if (⟨k.val, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0) =
        2 * w ⟨k.val, by omega⟩ * (if (⟨k.val, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0) := by
      simp
    rwa [hder] at hsq
  have hsum := HasDerivAt.fun_sum hterm
  have hval : (∑ k : Fin 4, 2 * w ⟨k.val, by omega⟩ *
      (if (⟨k.val, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0)) =
      if i.val < 4 then 2 * w i else 0 := by
    fin_cases i <;> simp [Fin.sum_univ_four]
  rwa [hval] at hsum

private lemma hasDerivAt_vBlock_line (w : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    HasDerivAt (fun t : ℝ => vBlock (w + t • EuclideanSpace.single i (1 : ℝ)))
      (if i.val < 4 then 0 else 2 * w i) 0 := by
  unfold vBlock
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 4)),
      HasDerivAt (fun t : ℝ =>
          ((w + t • EuclideanSpace.single i (1 : ℝ)) ⟨k.val + 4, by omega⟩) ^ 2)
        (2 * w ⟨k.val + 4, by omega⟩ *
          (if (⟨k.val + 4, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0)) 0 := by
    intro k _
    have hsq := (hasDerivAt_coord_line w ⟨k.val + 4, by omega⟩ i).pow 2
    have hder : (2 : ℕ) * ((w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) ⟨k.val + 4, by omega⟩) ^
        (2 - 1) * (if (⟨k.val + 4, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0) =
        2 * w ⟨k.val + 4, by omega⟩ *
          (if (⟨k.val + 4, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0) := by
      simp
    rwa [hder] at hsq
  have hsum := HasDerivAt.fun_sum hterm
  have hval : (∑ k : Fin 4, 2 * w ⟨k.val + 4, by omega⟩ *
      (if (⟨k.val + 4, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0)) =
      if i.val < 4 then 0 else 2 * w i := by
    fin_cases i <;> simp [Fin.sum_univ_four]
  rwa [hval] at hsum

private lemma lineDeriv_Wfn (w : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    lineDeriv ℝ Wfn w (EuclideanSpace.single i (1 : ℝ)) =
      if i.val < 4 then 4 * uBlock w * w i else -(4 * vBlock w * w i) := by
  have hu := (hasDerivAt_uBlock_line w i).pow 2
  have hv := (hasDerivAt_vBlock_line w i).pow 2
  have hsub := hu.sub hv
  have hval :
      (2 : ℕ) * (uBlock (w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))) ^ (2 - 1) *
          (if i.val < 4 then 2 * w i else 0) -
        (2 : ℕ) * (vBlock (w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))) ^ (2 - 1) *
          (if i.val < 4 then 0 else 2 * w i) =
      if i.val < 4 then 4 * uBlock w * w i else -(4 * vBlock w * w i) := by
    by_cases hi : i.val < 4 <;> simp [hi] <;> ring
  rw [hval] at hsub
  exact hsub.deriv

private lemma second_lineDeriv_Wfn (w : EuclideanSpace ℝ (Fin 8)) (i j : Fin 8) :
    lineDeriv ℝ (fun z => lineDeriv ℝ Wfn z (EuclideanSpace.single i (1 : ℝ))) w
        (EuclideanSpace.single j (1 : ℝ)) =
      if i.val < 4 then
        (if j.val < 4 then 8 * w j * w i else 0) + (if i = j then 4 * uBlock w else 0)
      else
        -(if j.val < 4 then 0 else 8 * w j * w i) - (if i = j then 4 * vBlock w else 0) := by
  have hfun : (fun z => lineDeriv ℝ Wfn z (EuclideanSpace.single i (1 : ℝ))) =
      fun z => if i.val < 4 then 4 * uBlock z * z i else -(4 * vBlock z * z i) := by
    ext z
    exact lineDeriv_Wfn z i
  rw [hfun]
  by_cases hi : i.val < 4
  · simp only [hi, ↓reduceIte]
    have h1 := ((hasDerivAt_uBlock_line w j).const_mul 4).mul (hasDerivAt_coord_line w i j)
    have hval :
        (4 * (if j.val < 4 then 2 * w j else 0)) * (w + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) i +
          4 * uBlock (w + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) *
            (if i = j then (1 : ℝ) else 0) =
        (if j.val < 4 then 8 * w j * w i else 0) + (if i = j then 4 * uBlock w else 0) := by
      simp only [zero_smul, add_zero]
      by_cases hj : j.val < 4 <;> by_cases hij : i = j <;> simp only [hj, hij, ↓reduceIte] <;> ring
    rw [hval] at h1
    exact h1.deriv
  · simp only [hi, ↓reduceIte]
    have h1 := (((hasDerivAt_vBlock_line w j).const_mul 4).mul (hasDerivAt_coord_line w i j)).neg
    have hval :
        -((4 * (if j.val < 4 then 0 else 2 * w j)) *
            (w + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) i +
          4 * vBlock (w + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) *
            (if i = j then (1 : ℝ) else 0)) =
        -(if j.val < 4 then 0 else 8 * w j * w i) - (if i = j then 4 * vBlock w else 0) := by
      simp only [zero_smul, add_zero]
      by_cases hj : j.val < 4 <;> by_cases hij : i = j <;> simp only [hj, hij, ↓reduceIte] <;> ring
    rw [hval] at h1
    exact h1.deriv

private lemma second_lineDeriv_eq_iteratedFDeriv
    {g : EuclideanSpace ℝ (Fin 8) → ℝ} {w : EuclideanSpace ℝ (Fin 8)}
    (hg : ContDiffAt ℝ 2 g w) (u v : EuclideanSpace ℝ (Fin 8)) :
    lineDeriv ℝ (fun z => lineDeriv ℝ g z u) w v = iteratedFDeriv ℝ 2 g w ![v, u] := by
  have hev : (fun z => lineDeriv ℝ g z u) =ᶠ[nhds w] (fun z => fderiv ℝ g z u) := by
    filter_upwards [hg.eventually (by norm_num)] with z hz
    exact (hz.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have h_eq : lineDeriv ℝ (fun z => lineDeriv ℝ g z u) w v =
      lineDeriv ℝ (fun z => fderiv ℝ g z u) w v := by
    unfold lineDeriv
    have hcomp : (fun t : ℝ => lineDeriv ℝ g (w + t • v) u) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => fderiv ℝ g (w + t • v) u) := by
      have hcont : ContinuousAt (fun t : ℝ => w + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : w + (0 : ℝ) • v = w := by simp
      rw [← h0] at hev
      exact hcont.eventually hev
    exact hcomp.deriv_eq
  rw [h_eq]
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ g) w := hg.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) w := hf1.differentiableAt one_ne_zero
  have hclm := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const u w)
  have hld := hclm.differentiableAt.lineDeriv_eq_fderiv (v := v)
  rw [hld, hclm.fderiv, iteratedFDeriv_two_apply]
  simp

private lemma laplacian_Wfn (w : EuclideanSpace ℝ (Fin 8)) :
    Δ Wfn w = ∑ i : Fin 8,
      lineDeriv ℝ (fun z => lineDeriv ℝ Wfn z (EuclideanSpace.single i (1 : ℝ))) w
        (EuclideanSpace.single i (1 : ℝ)) := by
  have hL := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis Wfn
    (EuclideanSpace.basisFun (Fin 8) ℝ)
  rw [congrFun hL w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply]
  exact (second_lineDeriv_eq_iteratedFDeriv (contDiff_Wfn.of_le (by norm_num)).contDiffAt _ _).symm

end DeGiorgiH1Proof

theorem OMA.solution :
    OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1.H1 := by
  intro w hvu
  change 0 < (1 + ∑ i : Fin 8, (lineDeriv ℝ DeGiorgiH1Proof.Wfn w (EuclideanSpace.single i 1)) ^ 2) *
      (Δ DeGiorgiH1Proof.Wfn w) -
    ∑ i : Fin 8, ∑ j : Fin 8,
      lineDeriv ℝ DeGiorgiH1Proof.Wfn w (EuclideanSpace.single i 1) *
      lineDeriv ℝ DeGiorgiH1Proof.Wfn w (EuclideanSpace.single j 1) *
      lineDeriv ℝ (fun z => lineDeriv ℝ DeGiorgiH1Proof.Wfn z (EuclideanSpace.single i 1)) w
        (EuclideanSpace.single j 1)
  rw [DeGiorgiH1Proof.laplacian_Wfn]
  simp_rw [DeGiorgiH1Proof.second_lineDeriv_Wfn, DeGiorgiH1Proof.lineDeriv_Wfn]
  set u := DeGiorgiH1Proof.uBlock w
  set v := DeGiorgiH1Proof.vBlock w
  have hu_eq : u = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 := by
    dsimp only [u, DeGiorgiH1Proof.uBlock]
    rw [Fin.sum_univ_four]
    rfl
  have hv_eq : v = (w 4) ^ 2 + (w 5) ^ 2 + (w 6) ^ 2 + (w 7) ^ 2 := by
    dsimp only [v, DeGiorgiH1Proof.vBlock]
    rw [Fin.sum_univ_four]
    rfl
  have hv_nn : 0 ≤ v := by
    rw [hv_eq]
    positivity
  have hvu' : v < u := hvu
  have hgrad :
      (∑ i : Fin 8, (if i.val < 4 then 4 * u * w i else -(4 * v * w i)) ^ 2) =
        16 * (u ^ 3 + v ^ 3) := by
    simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    rw [hu_eq, hv_eq]
    ring
  have hlap :
      (∑ i : Fin 8,
        if i.val < 4 then
          (if i.val < 4 then 8 * w i * w i else 0) + (if True then 4 * u else 0)
        else
          -(if i.val < 4 then 0 else 8 * w i * w i) - (if True then 4 * v else 0)) =
        24 * (u - v) := by
    simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
    norm_num
    rw [hu_eq, hv_eq]
    ring
  have hinner : ∀ i : Fin 8,
      (∑ j : Fin 8,
        (if i.val < 4 then 4 * u * w i else -(4 * v * w i)) *
        (if j.val < 4 then 4 * u * w j else -(4 * v * w j)) *
        (if i.val < 4 then
          (if j.val < 4 then 8 * w j * w i else 0) + (if i = j then 4 * u else 0)
        else
          -(if j.val < 4 then 0 else 8 * w j * w i) - (if i = j then 4 * v else 0))) =
      if i.val < 4 then 192 * u ^ 3 * (w i) ^ 2 else -(192 * v ^ 3 * (w i) ^ 2) := by
    intro i
    by_cases hi : i.val < 4
    · simp only [hi, ↓reduceIte]
      have hterm : ∀ j : Fin 8,
          (4 * u * w i) * (if j.val < 4 then 4 * u * w j else -(4 * v * w j)) *
            ((if j.val < 4 then 8 * w j * w i else 0) + (if i = j then 4 * u else 0)) =
          (if j.val < 4 then 128 * u ^ 2 * (w i) ^ 2 * (w j) ^ 2 else 0) +
          (if i = j then 64 * u ^ 3 * (w i) ^ 2 else 0) := by
        intro j
        by_cases hj : j.val < 4 <;> by_cases hij : i = j
        · subst hij; simp only [hi, ↓reduceIte]; ring
        · simp only [hj, hij, ↓reduceIte]; ring
        · subst hij; exact absurd hi hj
        · simp only [hj, hij, ↓reduceIte]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ j : Fin 8, if j.val < 4 then 128 * u ^ 2 * (w i) ^ 2 * (w j) ^ 2 else 0) =
          128 * u ^ 2 * (w i) ^ 2 * u := by
        simp only [Fin.sum_univ_eight]
        norm_num
        rw [hu_eq]
        ring
      have h2 : (∑ j : Fin 8, if i = j then 64 * u ^ 3 * (w i) ^ 2 else 0) =
          64 * u ^ 3 * (w i) ^ 2 := by simp
      rw [h1, h2]
      ring
    · simp only [hi, ↓reduceIte]
      have hterm : ∀ j : Fin 8,
          -(4 * v * w i) * (if j.val < 4 then 4 * u * w j else -(4 * v * w j)) *
            (-(if j.val < 4 then 0 else 8 * w j * w i) - (if i = j then 4 * v else 0)) =
          (if j.val < 4 then 0 else -(128 * v ^ 2 * (w i) ^ 2 * (w j) ^ 2)) +
          (if i = j then -(64 * v ^ 3 * (w i) ^ 2) else 0) := by
        intro j
        by_cases hj : j.val < 4 <;> by_cases hij : i = j
        · subst hij; exact absurd hj hi
        · simp only [hj, hij, ↓reduceIte]; ring
        · subst hij; simp only [hi, ↓reduceIte]; ring
        · simp only [hj, hij, ↓reduceIte]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ j : Fin 8, if j.val < 4 then 0 else -(128 * v ^ 2 * (w i) ^ 2 * (w j) ^ 2)) =
          -(128 * v ^ 2 * (w i) ^ 2 * v) := by
        simp only [Fin.sum_univ_eight]
        norm_num
        rw [hv_eq]
        ring
      have h2 : (∑ j : Fin 8, if i = j then -(64 * v ^ 3 * (w i) ^ 2) else 0) =
          -(64 * v ^ 3 * (w i) ^ 2) := by simp
      rw [h1, h2]
      ring
  have hhess :
      (∑ i : Fin 8, ∑ j : Fin 8,
        (if i.val < 4 then 4 * u * w i else -(4 * v * w i)) *
        (if j.val < 4 then 4 * u * w j else -(4 * v * w j)) *
        (if i.val < 4 then
          (if j.val < 4 then 8 * w j * w i else 0) + (if i = j then 4 * u else 0)
        else
          -(if j.val < 4 then 0 else 8 * w j * w i) - (if i = j then 4 * v else 0))) =
        192 * (u ^ 4 - v ^ 4) := by
    simp_rw [hinner]
    simp only [Fin.sum_univ_eight]
    norm_num
    rw [hu_eq, hv_eq]
    ring
  rw [hgrad, hlap, hhess]
  have hid : (1 + 16 * (u ^ 3 + v ^ 3)) * (24 * (u - v)) - 192 * (u ^ 4 - v ^ 4) =
      24 * (u - v) + 192 * (u + v) * (u - v) ^ 3 := by ring
  rw [hid]
  have hdiff : 0 < u - v := sub_pos.mpr hvu'
  have hsum_pos : 0 < u + v := by linarith
  positivity
