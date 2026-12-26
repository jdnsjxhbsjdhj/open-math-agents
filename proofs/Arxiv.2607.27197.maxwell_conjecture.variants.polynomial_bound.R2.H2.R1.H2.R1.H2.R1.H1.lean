import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Prove H1:
1. A single nonzero point charge has no equilibria.
2. For every n >= 2, placing charge 1 at (-1,0,0) and charges j^2/(n-1) at (j,0,0)
   for j = 1, ..., n-1 gives an equilibrium at the origin with unsigned field sum 2,
   minimum site distance 1, and Jacobian S3 * (I - 3 e0 e0^T) with S3 >= 1,
   hence conditioning threshold at most 1.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H1

open Arxiv.«2607.27197» InnerProductSpace
open scoped Gradient RealInnerProductSpace BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma grad_zero_iff {V : E → ℝ} {x : E} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ E).map_eq_zero_iff.symm

private lemma hasFDerivAt_dist_self {a x : E} (h : x ≠ a) :
    HasFDerivAt (fun y : E => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x - a)) x := by
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

private lemma hasFDerivAt_charge {q : ℝ} {a x : E} (h : x ≠ a) :
    HasFDerivAt (fun y : E => q / dist y a) ((-q / dist x a ^ 3) • innerSL ℝ (x - a)) x := by
  have hd_ne : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := hasFDerivAt_dist_self h
  convert! ((hasDerivAt_inv hd_ne).comp_hasFDerivAt x hd).const_mul q using 1
  · rw [smul_smul, smul_smul]
    congr 1
    field_simp

private lemma hasFDerivAt_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasFDerivAt (potential q a)
      (∑ j, (-q j / dist x (a j) ^ 3) • innerSL ℝ (x - a j)) x :=
  HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hasFDerivAt_charge (q := q j) (hx j))

private lemma one_charge_equilibria_empty (q : Fin 1 → ℝ) (a : Fin 1 → E)
    (hq : ∀ j, q j ≠ 0) : equilibria q a = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hne : x ≠ a 0 := fun h => hx.1 ⟨0, h.symm⟩
  have hfd : fderiv ℝ (potential q a) x = 0 := grad_zero_iff.mp hx.2
  have hpot := (hasFDerivAt_potential q a (fun j => by fin_cases j; exact hne)).fderiv
  rw [Fin.sum_univ_one] at hpot
  rw [hpot] at hfd
  have happ := congrArg (fun L : E →L[ℝ] ℝ => L (x - a 0)) hfd
  simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul] at happ
  have hd_pos : 0 < dist x (a 0) := dist_pos.mpr hne
  have hn_pos : 0 < ‖x - a 0‖ := by simpa [dist_eq_norm] using hd_pos
  have hq0 : q 0 ≠ 0 := hq 0
  have hnz : (-q 0 / dist x (a 0) ^ 3) * ‖x - a 0‖ ^ 2 ≠ 0 :=
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hq0) (pow_ne_zero 3 hd_pos.ne'))
      (pow_ne_zero 2 hn_pos.ne')
  exact hnz happ

private noncomputable def e0 : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private lemma e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := norm_e0
  rw [h, norm_zero] at this
  norm_num at this

private def coord {n : ℕ} (j : Fin n) : ℝ :=
  if j.val = 0 then -1 else (j.val : ℝ)

private noncomputable def site {n : ℕ} (j : Fin n) : E :=
  coord j • e0

private noncomputable def charge {n : ℕ} (j : Fin n) : ℝ :=
  if j.val = 0 then 1 else ((j.val : ℝ) ^ 2) / ((n - 1 : ℕ) : ℝ)

private lemma coord_abs_ge_one {n : ℕ} (j : Fin n) : 1 ≤ |coord j| := by
  unfold coord
  split_ifs with h
  · norm_num
  · have hj : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr h
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hj

private lemma coord_ne_zero {n : ℕ} (j : Fin n) : coord j ≠ 0 := by
  intro h
  have := coord_abs_ge_one j
  rw [h, abs_zero] at this
  norm_num at this

private lemma site_injective {n : ℕ} : Function.Injective (site (n := n)) := by
  intro i j hij
  have hc : coord i = coord j := smul_left_injective ℝ e0_ne_zero hij
  unfold coord at hc
  split_ifs at hc with hi hj
  · exact Fin.ext (hi.trans hj.symm)
  · have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    linarith
  · have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    linarith
  · exact Fin.ext (Nat.cast_injective hc)

private lemma charge_pos {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : 0 < charge j := by
  unfold charge
  split_ifs with h
  · norm_num
  · have hj : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    positivity

private lemma dist_zero_site {n : ℕ} (j : Fin n) : dist (0 : E) (site j) = |coord j| := by
  rw [dist_eq_norm, zero_sub, norm_neg, site, norm_smul, Real.norm_eq_abs, norm_e0, mul_one]

private lemma zero_ne_site {n : ℕ} (j : Fin n) : (0 : E) ≠ site j := by
  intro h
  have := dist_zero_site j
  rw [← h, dist_self] at this
  have h1 := coord_abs_ge_one j
  linarith

private lemma sum_charge_div_dist_sq {n : ℕ} (hn : 2 ≤ n) :
    (∑ i : Fin n, |charge i| / dist (0 : E) (site i) ^ 2) = 2 := by
  let j0 : Fin n := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  have h0 : |charge j0| / dist (0 : E) (site j0) ^ 2 = 1 := by
    rw [dist_zero_site]
    simp [j0, charge, coord]
  have hrest : ∑ i ∈ Finset.univ.erase j0, |charge i| / dist (0 : E) (site i) ^ 2 = 1 := by
    have hterm : ∀ i ∈ Finset.univ.erase j0,
        |charge i| / dist (0 : E) (site i) ^ 2 = 1 / ((n - 1 : ℕ) : ℝ) := by
      intro i hi
      have hne : i.val ≠ 0 := by
        intro h
        exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hipos : (0 : ℝ) < (i.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      rw [abs_of_pos (charge_pos hn i), dist_zero_site]
      simp only [charge, coord, if_neg hne, abs_of_pos hipos]
      field_simp [hipos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
    field_simp [hn1]
  rw [h0, hrest]
  norm_num

private lemma zero_mem_equilibria {n : ℕ} (hn : 2 ≤ n) :
    (0 : E) ∈ equilibria (charge (n := n)) (site (n := n)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact zero_ne_site j hj.symm
  · rw [grad_zero_iff]
    rw [(hasFDerivAt_potential charge site zero_ne_site).fderiv]
    let j0 : Fin n := ⟨0, by omega⟩
    have hcoeff : ∀ j : Fin n,
        (-charge j / dist (0 : E) (site j) ^ 3) • innerSL ℝ (0 - site j) =
          (charge j * coord j / |coord j| ^ 3) • innerSL ℝ e0 := by
      intro j
      rw [dist_zero_site, zero_sub, site, ← neg_smul, map_smul, smul_smul]
      congr 1
      ring
    rw [Finset.sum_congr rfl (fun j _ => hcoeff j), ← Finset.sum_smul]
    have hsum : (∑ j : Fin n, charge j * coord j / |coord j| ^ 3) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have h0 : charge j0 * coord j0 / |coord j0| ^ 3 = -1 := by
        simp [j0, charge, coord]
      have hrest : ∑ j ∈ Finset.univ.erase j0, charge j * coord j / |coord j| ^ 3 = 1 := by
        have hterm : ∀ j ∈ Finset.univ.erase j0,
            charge j * coord j / |coord j| ^ 3 = 1 / ((n - 1 : ℕ) : ℝ) := by
          intro j hj
          have hne : j.val ≠ 0 := by
            intro h
            exact (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hjpos : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          simp only [charge, coord, if_neg hne, abs_of_pos hjpos]
          field_simp [hjpos.ne']
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
        field_simp [hn1]
      rw [h0, hrest]
      ring
    rw [hsum, zero_smul]

private noncomputable def D0 : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (3 : ℝ) • (innerSL ℝ e0).smulRight e0

private lemma norm_le_norm_D0 (v : E) : ‖v‖ ≤ ‖D0 v‖ := by
  have hsq : ‖v‖ ^ 2 ≤ ‖D0 v‖ ^ 2 := by
    have hDv : D0 v = v - (3 * ⟪e0, v⟫) • e0 := by
      simp [D0, smul_smul]
    rw [hDv, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_e0, mul_one,
      real_inner_smul_right, real_inner_comm v e0, sq_abs]
    nlinarith [sq_nonneg ⟪v, e0⟫]
  nlinarith [norm_nonneg v, norm_nonneg (D0 v)]

private lemma hasFDerivAt_coulomb_axis {c : ℝ} (hc : c ≠ 0) :
    HasFDerivAt (fun y : E => (‖y - c • e0‖ ^ 3)⁻¹ • (y - c • e0))
      ((|c| ^ 3)⁻¹ • D0) 0 := by
  have hne : (0 : E) ≠ c • e0 := by
    intro h
    have hn : ‖(0 : E)‖ = ‖c • e0‖ := congrArg norm h
    simp only [norm_zero, norm_smul, Real.norm_eq_abs, norm_e0, mul_one] at hn
    exact hc (abs_eq_zero.mp hn.symm)
  have hnorm0 : ‖(0 : E) - c • e0‖ = |c| := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, norm_e0, mul_one]
  have habs_ne : |c| ≠ 0 := abs_ne_zero.mpr hc
  have hd : HasFDerivAt (fun y : E => ‖y - c • e0‖)
      (|c|⁻¹ • innerSL ℝ ((0 : E) - c • e0)) 0 := by
    simpa only [dist_eq_norm, hnorm0] using hasFDerivAt_dist_self hne
  have hpow : HasFDerivAt (fun y : E => ‖y - c • e0‖ ^ 3)
      ((3 * |c| ^ 2) • (|c|⁻¹ • innerSL ℝ ((0 : E) - c • e0))) 0 := by
    have hp := (hasDerivAt_pow 3 (‖(0 : E) - c • e0‖)).comp_hasFDerivAt 0 hd
    convert! hp using 1
    simp [norm_smul, norm_e0]
  have hinv : HasFDerivAt (fun y : E => (‖y - c • e0‖ ^ 3)⁻¹)
      ((-((|c| ^ 3) ^ 2)⁻¹) • ((3 * |c| ^ 2) • (|c|⁻¹ • innerSL ℝ ((0 : E) - c • e0)))) 0 := by
    have hi := (hasDerivAt_inv (pow_ne_zero 3 (by rw [hnorm0]; exact habs_ne))).comp_hasFDerivAt
      0 hpow
    convert! hi using 1
    simp [norm_smul, norm_e0]
  have hg : HasFDerivAt (fun y : E => y - c • e0) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0 : E)).sub_const (c • e0)
  have hsmul := hinv.smul hg
  have hL : (|c| ^ 3)⁻¹ • D0 =
      (‖(0 : E) - c • e0‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E +
        ((-((|c| ^ 3) ^ 2)⁻¹) • ((3 * |c| ^ 2) • (|c|⁻¹ • innerSL ℝ ((0 : E) - c • e0)))).smulRight
          ((0 : E) - c • e0) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [hnorm0, zero_sub]
    simp only [D0, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_neg_left, real_inner_smul_left, smul_sub, smul_neg, smul_smul]
    rw [sub_eq_add_neg]
    congr 1
    simp only [← neg_smul]
    congr 1
    field_simp [habs_ne]
    rw [sq_abs]
    ring
  rw [hL]
  exact hsmul

private lemma hasFDerivAt_force_zero {n : ℕ} :
    HasFDerivAt
      (fun y : E => ∑ i : Fin n, charge i • ((‖y - site i‖ ^ 3)⁻¹ • (y - site i)))
      ((∑ i : Fin n, charge i / |coord i| ^ 3) • D0) 0 := by
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun y : E => charge i • ((‖y - site i‖ ^ 3)⁻¹ • (y - site i)))
        ((charge i / |coord i| ^ 3) • D0) 0 := by
    intro i
    rw [div_eq_mul_inv, ← smul_smul]
    exact (hasFDerivAt_coulomb_axis (coord_ne_zero i)).const_smul (charge i)
  have hsum : (∑ i : Fin n, charge i / |coord i| ^ 3) • D0 =
      ∑ i : Fin n, (charge i / |coord i| ^ 3) • D0 := by
    apply ContinuousLinearMap.ext
    intro v
    simp [Finset.sum_smul]
  rw [hsum]
  exact HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)

private lemma sum_S3_ge_one {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ ∑ i : Fin n, charge i / |coord i| ^ 3 := by
  let j0 : Fin n := ⟨0, by omega⟩
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ charge i / |coord i| ^ 3 := by
    intro i _
    exact div_nonneg (charge_pos hn i).le (pow_nonneg (abs_nonneg _) 3)
  have hle := Finset.single_le_sum hnonneg (Finset.mem_univ j0)
  have h0 : charge j0 / |coord j0| ^ 3 = 1 := by
    simp [j0, charge, coord]
  linarith

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H1

open OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨one_charge_equilibria_empty, ?_⟩
  intro n hn
  refine ⟨charge, site, {0}, site_injective, fun j => (charge_pos hn j).ne', ?_,
    Finset.card_singleton 0, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact zero_mem_equilibria hn
  · intro x hx v j
    rw [Finset.mem_singleton.mp hx]
    rw [sum_charge_div_dist_sq hn]
    rw [(hasFDerivAt_force_zero (n := n)).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    have hS3 : (1 : ℝ) ≤ ∑ i : Fin n, charge i / |coord i| ^ 3 := sum_S3_ge_one hn
    have hdist : (1 : ℝ) ≤ dist (0 : E) (site j) := by
      rw [dist_zero_site]
      exact coord_abs_ge_one j
    have hD0 : ‖v‖ ≤ ‖D0 v‖ := norm_le_norm_D0 v
    have habs : |∑ i : Fin n, charge i / |coord i| ^ 3| =
        ∑ i : Fin n, charge i / |coord i| ^ 3 := abs_of_pos (lt_of_lt_of_le zero_lt_one hS3)
    rw [habs]
    have hnorm : ‖v‖ ≤ (∑ i : Fin n, charge i / |coord i| ^ 3) * ‖D0 v‖ := by
      calc
        ‖v‖ = 1 * ‖v‖ := (one_mul _).symm
        _ ≤ (∑ i : Fin n, charge i / |coord i| ^ 3) * ‖D0 v‖ :=
          mul_le_mul hS3 hD0 (norm_nonneg v) (by linarith)
    calc
      2 * ‖v‖ = (2 : ℝ) ^ 1 * 1 * ‖v‖ := by ring
      _ ≤ (2 : ℝ) ^ 1 * dist (0 : E) (site j) *
            ((∑ i : Fin n, charge i / |coord i| ^ 3) * ‖D0 v‖) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hdist (by norm_num)
          · exact hnorm
          · exact norm_nonneg v
          · exact mul_nonneg (by norm_num) dist_nonneg
