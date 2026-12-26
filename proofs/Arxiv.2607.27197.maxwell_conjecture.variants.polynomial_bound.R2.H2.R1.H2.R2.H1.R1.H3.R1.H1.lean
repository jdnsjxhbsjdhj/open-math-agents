import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1
import Mathlib

-- Step Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H2.R1.H2.R2.H1.R1.H3.R1.H1: hypothesis H1 of reduction Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H2.R1.H2.R2.H1.R1.H3.R1
-- Credit: @istamenkovic

/-!
The gradient computation through mem_eq is adapted from OMA.MaxwellTransfer
in the merged R2.H1 proof, which credits Pantelis Papageorgiou's argument.
Source: https://github.com/lefttosolve2/open-math-agents/blob/4e18d22764ca357660790a20ee055c4c42238496/proofs/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H1.lean
The new estimates use the scaled Coulomb field far from the origin and
the dominant summand near an individual charge.
-/
namespace MaxwellBounds

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory
open scoped Topology Gradient RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v

noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :=
  ∑ j, q j • coulomb (x - a j)

lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

/-- Compare one scaled summand with its value for a charge at the origin. -/
lemma single_far (x a : E) (L : ℝ) (hL : 1 ≤ L) (ha : ‖a‖ ≤ L)
    (hx : 2 * L ≤ ‖x‖) : ‖x - ‖x‖^3 • coulomb (x-a)‖ ≤ 8*L := by
  let t := ‖x‖
  let s := ‖x-a‖
  have ht : 2*L ≤ t := hx
  have hs : |t-s| ≤ L := by
    have h := abs_norm_sub_norm_le x (x-a)
    rw [sub_sub_cancel] at h
    exact h.trans ha
  have hs' := abs_le.mp hs
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  let r := t/s
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr2 : r ≤ 2 := (div_le_iff₀ hs0).mpr (by linarith)
  have hr3 : |1-r^3| * s ≤ 7*L := by
    have he : (1-r^3)*s = (s-t)*(1+r+r^2) := by
      have hx' : r*s=t := div_mul_cancel₀ t hs0.ne'
      linear_combination -(1+r+r^2)*hx'
    have hp : |1+r+r^2| ≤ 7 := by rw [abs_of_nonneg (by positivity)]; nlinarith
    calc
      _ = |(1-r^3)*s| := by rw [abs_mul, abs_of_pos hs0]
      _ = |t-s| * |1+r+r^2| := by rw [he, abs_mul, abs_sub_comm]
      _ ≤ L*7 := mul_le_mul hs hp (abs_nonneg _) (by linarith)
      _ = _ := mul_comm _ _
  have he : x - ‖x‖^3 • coulomb (x-a) = a+(1-r^3) • (x-a) := by
    rw [coulomb, smul_smul]
    have he' : ‖x‖^3 * (‖x-a‖ ^ 3)⁻¹ = r^3 := by
      dsimp only [r,t,s]
      rw [div_pow, div_eq_mul_inv]
    rw [he', sub_smul, one_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖a‖ + ‖(1-r^3) • (x-a)‖ := norm_add_le _ _
    _ ≤ 8*L := by
      rw [norm_smul, Real.norm_eq_abs]
      change ‖a‖ + |1-r^3| * s ≤ _
      linarith

theorem far (n : ℕ) (q : Fin n → ℝ) (a : Fin n → E) (Q L : ℝ)
    (hQ : 1 ≤ Q) (hL : 1 ≤ L) (hq : ∀ j, 1 ≤ |q j| ∧ |q j| ≤ Q)
    (ht : 1 ≤ |∑ j, q j|) (ha : ∀ j, ‖a j‖ ≤ L)
    (x : E) (hz : (∑ j, q j • coulomb (x-a j)) = 0) :
    ‖x‖ ≤ 64*(n : ℝ)*Q*L+2*L := by
  have hQ0 : 0 ≤ Q := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hp : 0 ≤ (n : ℝ)*Q*L := by positivity
  by_cases hx : 2*L ≤ ‖x‖
  · have he : (∑ j, q j) • x =
        ∑ j, q j • (x - ‖x‖^3 • coulomb (x-a j)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      simp_rw [fun j => smul_comm (q j) (‖x‖^3) (coulomb (x-a j))]
      rw [← Finset.smul_sum, hz, smul_zero, sub_zero]
    calc
      ‖x‖ ≤ ‖(∑ j, q j) • x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact le_mul_of_one_le_left (norm_nonneg _) ht
      _ ≤ ∑ _ : Fin n, Q*(8*L) := by
        rw [he]
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hq j).2 (single_far x (a j) L hL (ha j) hx) (norm_nonneg _) hQ0
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
  · linarith

/- Within half a unit of a site each other field has norm at most 4Q.
At a zero their sum must balance the field of the nearby site. -/
theorem near (n : ℕ) (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E) (Q : ℝ)
    (hQ : 1 ≤ Q) (hq : ∀ j, 1 ≤ |q j| ∧ |q j| ≤ Q)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (a i) (a j)) (x : E)
    (hx : ∀ j, x ≠ a j) (hz : (∑ j, q j • coulomb (x-a j)) = 0) (j : Fin n) :
    1 / (4 * (n : ℝ) * Q) ≤ dist x (a j) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hQ' : 0 < Q := by linarith
  have hD : 4 ≤ 4 * (n : ℝ) * Q := by nlinarith
  have hD' : 0 < 4 * (n : ℝ) * Q := by linarith
  by_cases hd : 1 / 2 ≤ dist x (a j)
  · exact le_trans ((div_le_iff₀ hD').mpr (by linarith)) hd
  let F (i : Fin n) := q i • coulomb (x-a i)
  have normF (i : Fin n) : ‖F i‖ = |q i| / dist x (a i) ^ 2 := by
    have hv := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx i))
    rw [dist_eq_norm]
    unfold F coulomb
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  let s := Finset.univ.erase j
  have other (i : Fin n) (hi : i ∈ s) : ‖F i‖ ≤ 4 * Q := by
    have sep := hsep i j (Finset.mem_erase.mp hi).1
    have tri := dist_triangle (a i) x (a j)
    rw [dist_comm (a i) x] at tri
    have hr : 1 / 2 ≤ dist x (a i) := by linarith
    rw [normF]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < dist x (a i)))).mpr
    have hs : 1 ≤ 4 * dist x (a i)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs hQ'.le, (hq i).2]
  have balance : F j + ∑ i ∈ s, F i = 0 :=
    (Finset.add_sum_erase Finset.univ F (Finset.mem_univ j)).trans hz
  have bound : ‖F j‖ ≤ 4 * (n : ℝ) * Q := by
    have hc : (s.card : ℝ) ≤ n := by
      exact_mod_cast (show s.card ≤ n by simpa using Finset.card_le_univ s)
    calc
      _ = ‖∑ i ∈ s, F i‖ := by rw [eq_neg_of_add_eq_zero_left balance, norm_neg]
      _ ≤ ∑ i ∈ s, ‖F i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ s, 4 * Q := Finset.sum_le_sum other
      _ = (s.card : ℝ) * (4 * Q) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (4 * Q) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have hr := dist_pos.mpr (hx j)
  rw [normF, div_le_iff₀ (sq_pos_of_pos hr)] at bound
  have hs : dist x (a j)^2 ≤ dist x (a j) := by nlinarith
  apply (div_le_iff₀' hD').mpr
  exact (hq j).1.trans (bound.trans (mul_le_mul_of_nonneg_left hs hD'.le))

end MaxwellBounds

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1.H1 := by
  intro n hn q a Q L hQ hL hq ht ha hsep x hx
  obtain ⟨hx', hz⟩ := (MaxwellBounds.mem_eq q a x).mp hx
  exact ⟨MaxwellBounds.far n q a Q L hQ hL hq ht ha x hz,
    MaxwellBounds.near n hn q a Q hQ hq hsep x hx' hz⟩
