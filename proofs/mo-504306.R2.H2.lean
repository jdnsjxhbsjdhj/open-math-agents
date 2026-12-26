import OMAReductions.R_mo_504306_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_504306_R2_H2

-- Clear the denominator of the tangent estimate before comparing integers.
private theorem error {A B x y z t W R K : ℤ}
    (hR : 3 * |x| + W ≤ R) (hK : |3*x^2 + A| + R*W ≤ K)
    (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (ht0 : 0 ≤ t) (htW : t ≤ W)
    (hy : y^2 = x^3 + A*x + B)
    (hz : z^2 = (x+t)^3 + A*(x+t) + B) :
    let E := R*W^2*y^2 + K^2*W^2;
    -E ≤ y^2*(2*y*(z-y) - (3*x^2+A)*t) ∧
    y^2*(2*y*(z-y) - (3*x^2+A)*t) ≤ E := by
  let L := 3*x^2 + 3*x*t + t^2 + A
  have hW : 0 ≤ W := ht0.trans htW
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have htR : |3*x+t| ≤ R := calc
    _ ≤ |3*x| + |t| := abs_add_le _ _
    _ = 3*|x| + t := by rw [abs_mul, abs_of_nonneg ht0]; norm_num
    _ ≤ R := (add_le_add (le_refl _) htW).trans hR
  have hL : |L| ≤ K := calc
    _ = |3*x^2 + A + (3*x+t)*t| := by congr 1; dsimp [L]; ring
    _ ≤ |3*x^2 + A| + |(3*x+t)*t| := abs_add_le _ _
    _ ≤ K := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact (add_le_add (le_refl _) (mul_le_mul htR htW ht0 hR0)).trans hK
  have hdiff : (z-y)*(z+y) = t*L := by
    dsimp [L]
    linear_combination hz - hy
  have hprod : |z-y| *y ≤ K*W := calc
    _ ≤ |z-y| *(z+y) := mul_le_mul_of_nonneg_left (by omega) (abs_nonneg _)
    _ = |t*L| := by rw [← abs_of_nonneg (add_nonneg hz0 hy0), ← abs_mul, hdiff]
    _ ≤ K*W := by
      rw [abs_mul, abs_of_nonneg ht0, mul_comm K W]
      exact mul_le_mul htW hL (abs_nonneg _) hW
  have hs : (|z-y| *y)^2 ≤ (K*W)^2 := by
    simpa only [pow_two] using mul_self_le_mul_self (mul_nonneg (abs_nonneg _) hy0) hprod
  have hdelta : (z-y)^2*y^2 ≤ K^2*W^2 := by
    simpa only [mul_pow, sq_abs] using hs
  have ht2 : t^2 ≤ W^2 := by
    simpa only [pow_two] using mul_self_le_mul_self ht0 htW
  have hrem : |3*x*t^2 + t^3| ≤ R*W^2 := calc
    _ = |(3*x+t)*t^2| := by congr 1; ring
    _ = |3*x+t| * t^2 := by rw [abs_mul, abs_sq]
    _ ≤ _ := mul_le_mul htR ht2 (sq_nonneg _) hR0
  have he : 2*y*(z-y) - (3*x^2+A)*t = 3*x*t^2 + t^3 - (z-y)^2 := by
    linear_combination hz - hy
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hrem).1 (sq_nonneg y)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hrem).2 (sq_nonneg y)
  have h₃ := mul_nonneg (sq_nonneg (z-y)) (sq_nonneg y)
  rw [he]
  constructor <;> nlinarith only [h₁, h₂, h₃, hdelta]

private theorem determinant_zero {y W R K u v z w : ℤ}
    (hR0 : 0 ≤ R) (hW : 0 ≤ W)
    (h₁ : 2*R*W^3 < y) (h₂ : 2*K^2*W^3 < y^3)
    (hu : 0 ≤ u) (huW : u ≤ W) (hv : 0 ≤ v) (hvW : v ≤ W)
    (L : ℤ)
    (huerr : let E := R*W^2*y^2 + K^2*W^2;
      -E ≤ y^2*(2*y*z-L*u) ∧ y^2*(2*y*z-L*u) ≤ E)
    (hverr : let E := R*W^2*y^2 + K^2*W^2;
      -E ≤ y^2*(2*y*w-L*v) ∧ y^2*(2*y*w-L*v) ≤ E) :
    u*w = v*z := by
  let E := R*W^2*y^2 + K^2*W^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hy : 0 < y := lt_of_le_of_lt (by positivity) h₁
  have hscale := mul_lt_mul_of_pos_right h₁ (pow_pos hy 2)
  have hsmall : 2*W*E < 2*y^3 := by dsimp [E]; nlinarith only [hscale, h₂]
  have hulo : -(W*E) ≤ u*(y^2*(2*y*w-L*v)) := calc
    -(W*E) ≤ u*(-E) := by
      have h := mul_le_mul_of_nonneg_right huW hE
      nlinarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hverr.1 hu
  have huhi : u*(y^2*(2*y*w-L*v)) ≤ W*E := calc
    _ ≤ u*E := mul_le_mul_of_nonneg_left hverr.2 hu
    _ ≤ _ := mul_le_mul_of_nonneg_right huW hE
  have hvlo : -(W*E) ≤ v*(y^2*(2*y*z-L*u)) := calc
    -(W*E) ≤ v*(-E) := by
      have h := mul_le_mul_of_nonneg_right hvW hE
      nlinarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left huerr.1 hv
  have hvhi : v*(y^2*(2*y*z-L*u)) ≤ W*E := calc
    _ ≤ v*E := mul_le_mul_of_nonneg_left huerr.2 hv
    _ ≤ _ := mul_le_mul_of_nonneg_right hvW hE
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hp := mul_le_mul_of_nonneg_left (show 1 ≤ v*z-u*w by omega)
        (show 0 ≤ 2*y^3 by positivity)
    nlinarith only [hsmall, hp, hulo, hvhi]
  · have hp := mul_le_mul_of_nonneg_left (show 1 ≤ u*w-v*z by omega)
        (show 0 ≤ 2*y^3 by positivity)
    nlinarith only [hsmall, hp, huhi, hvlo]

-- After collinearity, three nonzero offsets would solve the same quadratic.
private theorem no_four {A B x y W R K : ℤ} (t z : Fin 3 → ℤ)
    (hR : 3 * |x| + W ≤ R) (hK : |3*x^2 + A| + R*W ≤ K)
    (hW : 0 ≤ W) (hy0 : 0 ≤ y)
    (h₁ : 2*R*W^3 < y) (h₂ : 2*K^2*W^3 < y^3)
    (hy : y^2 = x^3 + A*x + B)
    (ht : ∀ j, 0 < t j ∧ t j ≤ W)
    (hs : StrictMono t)
    (hz : ∀ j, 0 ≤ z j ∧ (z j)^2 = (x+t j)^3 + A*(x+t j)+B) : False := by
  let d (j : Fin 3) := z j-y
  have herr (j : Fin 3) :=
    error hR hK hy0 (hz j).1 (ht j).1.le (ht j).2 hy (hz j).2
  have hdet (j : Fin 3) : t 0*d j = t j*d 0 :=
    determinant_zero (le_trans (by positivity) hR) hW h₁ h₂ (ht 0).1.le (ht 0).2
      (ht j).1.le (ht j).2 (3*x^2+A) (herr 0) (herr j)
  have heq (j : Fin 3) :
      (t 0)^2*(3*x^2+A+3*x*t j+(t j)^2) = 2*y*d 0*t 0+(d 0)^2*t j := by
    have hdiff : 2*y*d j + (d j)^2 = t j*(3*x^2+A+3*x*t j+(t j)^2) := by
      dsimp [d]
      linear_combination (hz j).2 - hy
    have hsq := congrArg (fun a : ℤ => a^2) (hdet j)
    have hmul := congrArg (fun a : ℤ => a*(t 0)^2) hdiff
    have hlin := congrArg (fun a : ℤ => a*(2*y*t 0)) (hdet j)
    have hcan : t j * ((t 0)^2*(3*x^2+A+3*x*t j+(t j)^2) -
        (2*y*d 0*t 0+(d 0)^2*t j)) = 0 := by
      linear_combination -hmul + hlin + hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcan).resolve_left (ht j).1.ne')
  have pair (j : Fin 3) (hj : t 0 < t j) :
      (t 0)^2*(3*x+t j+t 0) = (d 0)^2 := by
    have hp : (t j-t 0)*((t 0)^2*(3*x+t j+t 0)-(d 0)^2) = 0 := by
      linear_combination heq j - heq 0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hj.ne'))
  have h₁ := pair 1 (hs (by decide : (0 : Fin 3) < 1))
  have h₂ := pair 2 (hs (by decide : (0 : Fin 3) < 2))
  have hprod : (t 0)^2*(t 2-t 1) = 0 := by linear_combination h₂ - h₁
  have hpos : 0 < (t 0)^2*(t 2-t 1) :=
    mul_pos (pow_pos (ht 0).1 _) (sub_pos.mpr (hs (by decide : (1 : Fin 3) < 2)))
  omega

theorem prove : OMA.R_mo_504306_R2.H2 := by
  intro D A B c t y hy
  let W : ℤ := D
  let x : ℤ := c + (t 0).val
  let R : ℤ := 3 * |x| + W
  let K : ℤ := |3*x^2+A| + R*W
  change 2*R*W^3 < y 0 → 2*K^2*W^3 < (y 0)^3 → False
  intro h₁ h₂
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let u (j : Fin 3) : ℤ := (t j.succ).val - ((t 0).val : ℤ)
  have u_mono : StrictMono u := by
    intro i j hij
    have h := t.strictMono (Fin.succ_lt_succ_iff.mpr hij)
    change (t i.succ).val < (t j.succ).val at h
    dsimp [u]
    omega
  have hu (j : Fin 3) : 0 < u j ∧ u j ≤ W := by
    have h := t.strictMono (Fin.succ_pos j)
    change (t 0).val < (t j.succ).val at h
    have hj := (t j.succ).isLt
    dsimp [u, W]
    omega
  refine no_four u (fun j => y j.succ) (le_refl R) (le_refl K) hW
    (hy 0).1 h₁ h₂ (hy 0).2 hu u_mono ?_
  intro j
  have he : x + u j = c + (t j.succ).val := by dsimp [x, u]; omega
  rw [he]
  exact hy j.succ

end OMA.P_mo_504306_R2_H2

theorem OMA.solution : OMA.R_mo_504306_R2.H2 := OMA.P_mo_504306_R2_H2.prove
