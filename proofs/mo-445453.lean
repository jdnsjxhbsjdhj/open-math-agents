import OMAStatements.S_mo_445453

open OMA.S_mo_445453
open Complex

namespace OMA.P445453

theorem D_re (p : ℂ × ℂ) :
    (2 * p.1 - p.2 ^ 2 + 1).re = 2 * p.1.re - p.2.re ^ 2 + p.2.im ^ 2 + 1 := by
  simp [sq]
  ring

theorem D_ne (p : ℂ × ℂ) (hp : p ∈ Omega) : 2 * p.1 - p.2 ^ 2 + 1 ≠ 0 := by
  have hp' : p.2.re ^ 2 < p.1.re := hp
  intro h
  have h2 := D_re p
  rw [h, zero_re] at h2
  nlinarith [sq_nonneg p.2.re, sq_nonneg p.2.im]

theorem idn (p : ℂ × ℂ) :
    normSq (2 * p.1 - p.2 ^ 2 + 1) - (normSq (2 * p.1 - p.2 ^ 2 - 1) + normSq (2 * p.2)) =
      8 * (p.1.re - p.2.re ^ 2) := by
  simp [normSq_apply, sq]
  ring

theorem sum_eq (p : ℂ × ℂ) :
    normSq (Phi p).1 + normSq (Phi p).2 =
      (normSq (2 * p.1 - p.2 ^ 2 - 1) + normSq (2 * p.2)) / normSq (2 * p.1 - p.2 ^ 2 + 1) := by
  simp only [Phi, map_div₀]
  rw [add_div]

theorem mapsTo_Phi : Set.MapsTo Phi Omega Ball := by
  intro p hp
  have hD := D_ne p hp
  have hp' : p.2.re ^ 2 < p.1.re := hp
  show normSq (Phi p).1 + normSq (Phi p).2 < 1
  rw [sum_eq, div_lt_one (normSq_pos.mpr hD)]
  linarith [idn p]

theorem left_inv (p : ℂ × ℂ) (hD : 2 * p.1 - p.2 ^ 2 + 1 ≠ 0) : Psi (Phi p) = p := by
  have h1 : 1 - (2 * p.1 - p.2 ^ 2 - 1) / (2 * p.1 - p.2 ^ 2 + 1) = 2 / (2 * p.1 - p.2 ^ 2 + 1) := by
    field_simp
    ring
  have h2 : (2 : ℂ) / (2 * p.1 - p.2 ^ 2 + 1) ≠ 0 := div_ne_zero two_ne_zero hD
  unfold Psi Phi
  dsimp only
  rw [h1]
  refine Prod.ext ?_ ?_
  · dsimp only
    field_simp
    ring
  · dsimp only
    field_simp

theorem psi_D (q : ℂ × ℂ) (h : 1 - q.1 ≠ 0) :
    2 * (Psi q).1 - (Psi q).2 ^ 2 + 1 = 2 / (1 - q.1) := by
  unfold Psi
  dsimp only
  field_simp
  ring

theorem psi_N (q : ℂ × ℂ) (h : 1 - q.1 ≠ 0) :
    2 * (Psi q).1 - (Psi q).2 ^ 2 - 1 = q.1 * (2 / (1 - q.1)) := by
  unfold Psi
  dsimp only
  field_simp
  ring

theorem psi_Z (q : ℂ × ℂ) (h : 1 - q.1 ≠ 0) :
    2 * (Psi q).2 = q.2 * (2 / (1 - q.1)) := by
  unfold Psi
  dsimp only
  field_simp

theorem right_inv (q : ℂ × ℂ) (h : 1 - q.1 ≠ 0) : Phi (Psi q) = q := by
  have hne : (2 : ℂ) / (1 - q.1) ≠ 0 := div_ne_zero two_ne_zero h
  have hD := psi_D q h
  have hN := psi_N q h
  have hZ := psi_Z q h
  refine Prod.ext ?_ ?_
  · show (2 * (Psi q).1 - (Psi q).2 ^ 2 - 1) / (2 * (Psi q).1 - (Psi q).2 ^ 2 + 1) = q.1
    rw [hN, hD, mul_div_cancel_right₀ _ hne]
  · show 2 * (Psi q).2 / (2 * (Psi q).1 - (Psi q).2 ^ 2 + 1) = q.2
    rw [hZ, hD, mul_div_cancel_right₀ _ hne]

theorem one_sub_ne (q : ℂ × ℂ) (hq : q ∈ Ball) : 1 - q.1 ≠ 0 := by
  have hq' : normSq q.1 + normSq q.2 < 1 := hq
  intro h
  have : q.1 = 1 := by linear_combination -h
  rw [this, map_one] at hq'
  linarith [normSq_nonneg q.2]

theorem mapsTo_Psi : Set.MapsTo Psi Ball Omega := by
  intro q hq
  have hq' : normSq q.1 + normSq q.2 < 1 := hq
  have h := one_sub_ne q hq
  have hne : (2 : ℂ) / (1 - q.1) ≠ 0 := div_ne_zero two_ne_zero h
  have key := idn (Psi q)
  rw [psi_D q h, psi_N q h, psi_Z q h, map_mul, map_mul] at key
  have hpos : 0 < normSq ((2 : ℂ) / (1 - q.1)) := normSq_pos.mpr hne
  have : 0 < normSq ((2 : ℂ) / (1 - q.1)) * (1 - (normSq q.1 + normSq q.2)) :=
    mul_pos hpos (by linarith)
  show (Psi q).2.re ^ 2 < (Psi q).1.re
  nlinarith

theorem diff_Phi : DifferentiableOn ℂ Phi Omega := by
  intro p hp
  have hD := D_ne p hp
  apply DifferentiableAt.differentiableWithinAt
  unfold Phi
  simp only [div_eq_mul_inv]
  have hi : DifferentiableAt ℂ (fun x : ℂ × ℂ => (2 * x.1 - x.2 ^ 2 + 1)⁻¹) p :=
    DifferentiableAt.inv (by fun_prop) hD
  apply DifferentiableAt.prodMk
  · exact (by fun_prop : DifferentiableAt ℂ (fun x : ℂ × ℂ => 2 * x.1 - x.2 ^ 2 - 1) p).mul hi
  · exact (by fun_prop : DifferentiableAt ℂ (fun x : ℂ × ℂ => 2 * x.2) p).mul hi

theorem diff_Psi : DifferentiableOn ℂ Psi Ball := by
  intro q hq
  have h := one_sub_ne q hq
  have h2 : (1 - q.1) ^ 2 ≠ 0 := pow_ne_zero 2 h
  apply DifferentiableAt.differentiableWithinAt
  unfold Psi
  simp only [div_eq_mul_inv]
  have hi1 : DifferentiableAt ℂ (fun x : ℂ × ℂ => (1 - x.1)⁻¹) q :=
    DifferentiableAt.inv (by fun_prop) h
  have hi2 : DifferentiableAt ℂ (fun x : ℂ × ℂ => ((1 - x.1) ^ 2)⁻¹) q :=
    DifferentiableAt.inv (by fun_prop) h2
  apply DifferentiableAt.prodMk
  · exact (((by fun_prop : DifferentiableAt ℂ (fun x : ℂ × ℂ => 1 + x.1) q).mul hi1).add
      ((by fun_prop : DifferentiableAt ℂ (fun x : ℂ × ℂ => x.2 ^ 2) q).mul hi2)).mul
      (differentiableAt_const _)
  · exact (by fun_prop : DifferentiableAt ℂ (fun x : ℂ × ℂ => x.2) q).mul hi1

theorem jac_maps (l m k : ℝ) : Set.MapsTo (jac l m k) Omega Omega := by
  intro p hp
  have hp' : p.2.re ^ 2 < p.1.re := hp
  show (jac l m k p).2.re ^ 2 < (jac l m k p).1.re
  simp only [jac, add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat, sq]
  nlinarith

theorem jac_comp (l m k l' m' k' : ℝ) :
    jac l' m' k' ∘ jac l m k = jac (l + l') (m + m') (k + k' + l' * m - m' * l) := by
  funext p
  simp only [Function.comp, jac]
  refine Prod.ext ?_ ?_
  · dsimp only
    push_cast
    ring
  · dsimp only
    push_cast
    ring

theorem jac_zero : jac 0 0 0 = id := by
  funext p
  simp [jac]

end OMA.P445453

open OMA.P445453

theorem OMA.solution : type_of% @OMA.S_mo_445453.main :=
  ⟨mapsTo_Phi, mapsTo_Psi, fun p hp => left_inv p (D_ne p hp),
    fun q hq => right_inv q (one_sub_ne q hq), diff_Phi, diff_Psi, jac_maps, jac_comp, jac_zero⟩
