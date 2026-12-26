import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
-- (small and medium defects |v(r)| <= Vcut, Pandey 2024 Section 4.2 / Proposition 4.2):
--   (1) Elementary C^1 fractional-part counting (crude_frac_bound) and two-monomial
--       stationary-point counting (two_monomial_frac_bound) for c1 / r + c2 / r^(9/4);
--   (2) Algebraic approximation of d_i by u(r + l_i) - a/2 where u(r) = (m*a^3 / r)^(1/4)
--       and of b_0 by u'(r) = -u(r) / (4*r);
--   (3) Exact rational remainder identity for Qoppa = l1 * F_{a, l2*b0 + v}(d0) - l2 * F_{a, l1*b0}(d0);
--   (4) Split |v| <= Vcut at V0 = (Delta^3 / H) * U^16:
--       - Subrange 1 (|v| <= V0): |f| <= C * U^22, bounded by two_monomial_frac_bound;
--       - Subrange 2 (V0 < |v| <= Vcut): |c1| dominates c2 (no stationary point), bounded by crude_frac_bound.

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open Filter Real Finset
open scoped Topology

/-- Elementary C^1 fractional-part count on `[R1, R2]`. -/
private lemma crude_frac_bound {R1 R2 F V δ : ℝ} {φ φ' : ℝ → ℝ} {S : Finset ℕ}
    (hF : 0 < F) (hV : 0 ≤ V) (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 2)
    (hderiv : ∀ t ∈ Set.Icc R1 R2, HasDerivAt φ (φ' t) t)
    (hmono : (∀ t ∈ Set.Icc R1 R2, F ≤ φ' t) ∨ (∀ t ∈ Set.Icc R1 R2, φ' t ≤ -F))
    (hvar : |φ R2 - φ R1| ≤ V)
    (hS : ∀ r ∈ S, R1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ R2 ∧ ∃ k : ℤ, |φ (r : ℝ) - (k : ℝ)| ≤ δ) :
    (S.card : ℝ) ≤ (V + 3) * (1 + 2 * δ / F) := by
  classical
  by_cases hSne : S = ∅
  · subst hSne; simp; positivity
  have hS_nonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
  have hR12 : R1 ≤ R2 := by
    obtain ⟨r, hr⟩ := hS_nonempty
    exact (hS r hr).1.trans (hS r hr).2.1
  have hcont : ContinuousOn φ (Set.Icc R1 R2) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  -- Every r ∈ S maps to k(r) = ⌊φ r + 1/2⌋ in an integer interval of length <= V + 3
  let kval : ℕ → ℤ := fun r => ⌊φ (r : ℝ) + (1 : ℝ) / 2⌋
  have hk_close : ∀ r ∈ S, |φ (r : ℝ) - (kval r : ℝ)| ≤ δ := by
    intro r hr
    rcases (hS r hr).2.2 with ⟨k, hk⟩
    have hkeq : kval r = k := by
      dsimp only [kval]
      rw [Int.floor_eq_iff]
      have h1 := (abs_le.mp hk).1
      have h2 := (abs_le.mp hk).2
      constructor <;> linarith
    rw [hkeq]; exact hk
  -- Monotonicity of φ on [R1, R2]
  have hφ_range : ∀ r ∈ S, min (φ R1) (φ R2) ≤ φ (r : ℝ) ∧ φ (r : ℝ) ≤ max (φ R1) (φ R2) := by
    intro r hr
    have hr1 := (hS r hr).1
    have hr2 := (hS r hr).2.1
    have hdiff : DifferentiableOn ℝ φ (Set.Icc R1 R2) :=
      fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
    rcases hmono with hinc | hdec
    · have hm : MonotoneOn φ (Set.Icc R1 R2) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc R1 R2) hcont
          (hdiff.mono interior_subset) ?_
        intro x hx
        have hxi : x ∈ Set.Icc R1 R2 := interior_subset hx
        rw [(hderiv x hxi).deriv]
        linarith [hinc x hxi]
      have h1 := hm ⟨le_rfl, hR12⟩ ⟨hr1, hr2⟩ hr1
      have h2 := hm ⟨hr1, hr2⟩ ⟨hR12, le_rfl⟩ hr2
      exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
    · have hm : AntitoneOn φ (Set.Icc R1 R2) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc R1 R2) hcont
          (hdiff.mono interior_subset) ?_
        intro x hx
        have hxi : x ∈ Set.Icc R1 R2 := interior_subset hx
        rw [(hderiv x hxi).deriv]
        linarith [hdec x hxi]
      have h1 := hm ⟨le_rfl, hR12⟩ ⟨hr1, hr2⟩ hr1
      have h2 := hm ⟨hr1, hr2⟩ ⟨hR12, le_rfl⟩ hr2
      exact ⟨le_trans (min_le_right _ _) h2, le_trans h1 (le_max_left _ _)⟩
  set lo : ℤ := ⌊min (φ R1) (φ R2) + (1 : ℝ) / 2⌋
  set hi : ℤ := ⌊max (φ R1) (φ R2) + (1 : ℝ) / 2⌋
  have himg_sub : S.image kval ⊆ Finset.Icc lo hi := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
    rw [Finset.mem_Icc]
    have hrg := hφ_range r hr
    exact ⟨Int.floor_mono (by linarith [hrg.1]), Int.floor_mono (by linarith [hrg.2])⟩
  have himg_card : ((S.image kval).card : ℝ) ≤ V + 3 := by
    have h1 : (S.image kval).card ≤ (Finset.Icc lo hi).card := Finset.card_le_card himg_sub
    have h2 : ((Finset.Icc lo hi).card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hle : lo ≤ hi := Int.floor_mono (by linarith [min_le_max (a := φ R1) (b := φ R2)])
      have : ((hi + 1 - lo).toNat : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [this]; push_cast; linarith
    have hhi_le : (hi : ℝ) ≤ max (φ R1) (φ R2) + (1 : ℝ) / 2 := Int.floor_le _
    have hlo_gt : min (φ R1) (φ R2) - (1 : ℝ) / 2 < (lo : ℝ) := by
      have := Int.lt_floor_add_one (min (φ R1) (φ R2) + (1 : ℝ) / 2); linarith
    have hmaxmin : max (φ R1) (φ R2) - min (φ R1) (φ R2) = |φ R2 - φ R1| :=
      max_sub_min_eq_abs (φ R1) (φ R2)
    have h1_r : ((S.image kval).card : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by exact_mod_cast h1
    linarith
  -- Bound each fiber of kval on S by 1 + 2 * δ / F via MVT
  have hfiber : ∀ k ∈ S.image kval, ((S.filter (fun r => kval r = k)).card : ℝ) ≤ 1 + 2 * δ / F := by
    intro k _
    set Fib := S.filter (fun r => kval r = k)
    by_cases hFempty : Fib = ∅
    · rw [hFempty, Finset.card_empty, Nat.cast_zero]; positivity
    have hFne : Fib.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFempty
    set rmin := Fib.min' hFne
    set rmax := Fib.max' hFne
    have hmin_mem := Finset.mem_filter.mp (Fib.min'_mem hFne)
    have hmax_mem := Finset.mem_filter.mp (Fib.max'_mem hFne)
    have hsub : Fib ⊆ Finset.Icc rmin rmax := fun r hr =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le Fib r hr, Finset.le_max' Fib r hr⟩
    have hcard_le : Fib.card ≤ rmax - rmin + 1 := by
      have hle_mm : rmin ≤ rmax := Finset.min'_le Fib rmax (Fib.max'_mem hFne)
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    have hdiff_le : ((rmax - rmin : ℕ) : ℝ) ≤ 2 * δ / F := by
      by_cases heq : rmin = rmax
      · rw [heq, Nat.sub_self, Nat.cast_zero]; positivity
      have hlt : rmin < rmax := lt_of_le_of_ne (Finset.min'_le Fib rmax (Fib.max'_mem hFne)) heq
      have hlt_r : (rmin : ℝ) < (rmax : ℝ) := by exact_mod_cast hlt
      have hmin_S := hS rmin hmin_mem.1
      have hmax_S := hS rmax hmax_mem.1
      have hsub_Icc : Set.Icc (rmin : ℝ) (rmax : ℝ) ⊆ Set.Icc R1 R2 :=
        Set.Icc_subset_Icc hmin_S.1 hmax_S.2.1
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt_r
        (hcont.mono hsub_Icc) (fun x hx => hderiv x (hsub_Icc ⟨hx.1.le, hx.2.le⟩))
      have hξ_Icc : ξ ∈ Set.Icc R1 R2 := hsub_Icc ⟨hξ.1.le, hξ.2.le⟩
      have hφ_close1 := hk_close rmin hmin_mem.1
      have hφ_close2 := hk_close rmax hmax_mem.1
      rw [hmin_mem.2] at hφ_close1
      rw [hmax_mem.2] at hφ_close2
      have hφ_diff : |φ (rmax : ℝ) - φ (rmin : ℝ)| ≤ 2 * δ := by
        have hrew : φ (rmax : ℝ) - φ (rmin : ℝ) = (φ (rmax : ℝ) - (k : ℝ)) - (φ (rmin : ℝ) - (k : ℝ)) := by ring
        rw [hrew]
        exact (abs_sub _ _).trans (by linarith)
      have hderiv_ge : F ≤ |φ' ξ| := by
        rcases hmono with hinc | hdec
        · exact (hinc ξ hξ_Icc).trans (le_abs_self _)
        · have := hdec ξ hξ_Icc
          rw [abs_of_nonpos (by linarith)]; linarith
      have hmul_eq : φ' ξ * ((rmax : ℝ) - (rmin : ℝ)) = φ (rmax : ℝ) - φ (rmin : ℝ) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_r.ne')]
      have hprod : F * ((rmax : ℝ) - (rmin : ℝ)) ≤ 2 * δ := by
        have h1 : F * ((rmax : ℝ) - (rmin : ℝ)) ≤ |φ' ξ| * ((rmax : ℝ) - (rmin : ℝ)) :=
          mul_le_mul_of_nonneg_right hderiv_ge (by linarith)
        have h2 : |φ' ξ| * ((rmax : ℝ) - (rmin : ℝ)) = |φ' ξ * ((rmax : ℝ) - (rmin : ℝ))| := by
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (rmax : ℝ) - (rmin : ℝ))]
        rw [h2, hmul_eq] at h1
        exact h1.trans hφ_diff
      have hsub_cast : ((rmax - rmin : ℕ) : ℝ) = (rmax : ℝ) - (rmin : ℝ) := by
        exact_mod_cast Nat.cast_sub hlt.le
      rw [hsub_cast, le_div_iff₀ hF]
      linarith
    have hc_r : (Fib.card : ℝ) ≤ ((rmax - rmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  have hsum : (S.card : ℝ) = ∑ k ∈ S.image kval, ((S.filter (fun r => kval r = k)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image kval S
  rw [hsum]
  calc
    ∑ k ∈ S.image kval, ((S.filter (fun r => kval r = k)).card : ℝ)
        ≤ ∑ _k ∈ S.image kval, (1 + 2 * δ / F) := Finset.sum_le_sum hfiber
    _ = ((S.image kval).card : ℝ) * (1 + 2 * δ / F) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (V + 3) * (1 + 2 * δ / F) := mul_le_mul_of_nonneg_right himg_card (by positivity)

/-- Derivative of `φ(r) = c1 * r⁻¹ + c2 * r ^ (-9/4)`. -/
private lemma hasDerivAt_two_monomial (c1 c2 r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun t => c1 * t⁻¹ + c2 * t ^ (-(9 : ℝ) / 4))
      (-c1 * r ^ (-(2 : ℝ)) - (9 : ℝ) / 4 * c2 * r ^ (-(13 : ℝ) / 4)) r := by
  have h1 : HasDerivAt (fun t => c1 * t⁻¹) (c1 * (-(r ^ (2 : ℕ))⁻¹)) r :=
    (hasDerivAt_inv hr.ne').const_mul c1
  have h2 : HasDerivAt (fun t => c2 * t ^ (-(9 : ℝ) / 4))
      (c2 * ((-(9 : ℝ) / 4) * r ^ (-(9 : ℝ) / 4 - 1))) r :=
    (Real.hasDerivAt_rpow_const (p := -(9 : ℝ) / 4) (Or.inl hr.ne')).const_mul c2
  refine (h1.add h2).congr_deriv ?_
  have hr2 : -(r ^ (2 : ℕ))⁻¹ = -r ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h13 : -(9 : ℝ) / 4 - 1 = -(13 : ℝ) / 4 := by norm_num
  rw [hr2, h13]; try ring

/-- Derivative of `g(r) = -c1 - (9/4) * c2 * r ^ (-5/4)`. -/
private lemma hasDerivAt_g_monomial (c1 c2 r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun t => -c1 - (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4))
      ((45 : ℝ) / 16 * c2 * r ^ (-(9 : ℝ) / 4)) r := by
  have h1 : HasDerivAt (fun _ : ℝ => -c1) 0 r := hasDerivAt_const r (-c1)
  have h2 : HasDerivAt (fun t => (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4))
      ((9 : ℝ) / 4 * c2 * ((-(5 : ℝ) / 4) * r ^ (-(5 : ℝ) / 4 - 1))) r :=
    (Real.hasDerivAt_rpow_const (p := -(5 : ℝ) / 4) (Or.inl hr.ne')).const_mul ((9 : ℝ) / 4 * c2)
  refine (h1.sub h2).congr_deriv ?_
  rw [show -(5 : ℝ) / 4 - 1 = -(9 : ℝ) / 4 by norm_num]; try ring

/-- Relation `φ'(r) = g(r) / r^2`. -/
private lemma deriv_eq_g_div_sq (c1 c2 r : ℝ) (hr : 0 < r) :
    -c1 * r ^ (-(2 : ℝ)) - (9 : ℝ) / 4 * c2 * r ^ (-(13 : ℝ) / 4) =
      (-c1 - (9 : ℝ) / 4 * c2 * r ^ (-(5 : ℝ) / 4)) / r ^ (2 : ℕ) := by
  have h1 : r ^ (-(2 : ℝ)) = (r ^ (2 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : r ^ (-(13 : ℝ) / 4) = r ^ (-(5 : ℝ) / 4) / r ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr]; norm_num
  rw [h1, h2, sub_div, div_eq_mul_inv]; try ring

/-- Right dyadic interval bound for `two_monomial_case2`. -/
private lemma two_monomial_dyadic_right {R1 R2 c1 c2 δ r0 L0 : ℝ} {S : Finset ℕ}
    (hR1 : 1 ≤ R1) (hR12 : R1 ≤ R2) (hR2_le : R2 ≤ 100 * R1)
    (hc2 : 0 < c2) (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 2) (hL0_pos : 0 < L0)
    (hr0_Icc : r0 ∈ Set.Icc (R1 / 2) (2 * R2))
    (hr0_zero : -c1 - (9 : ℝ) / 4 * c2 * r0 ^ (-(5 : ℝ) / 4) = 0)
    (hg'_bounds : ∀ t ∈ Set.Icc (R1 / 2) (2 * R2),
      (c2 * R1 ^ (-(9 : ℝ) / 4)) / 200000 ≤ (45 : ℝ) / 16 * c2 * t ^ (-(9 : ℝ) / 4) ∧
      (45 : ℝ) / 16 * c2 * t ^ (-(9 : ℝ) / 4) ≤ 20 * (c2 * R1 ^ (-(9 : ℝ) / 4)))
    (hS : ∀ r ∈ S, R1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ R2 ∧
      ∃ k : ℤ, |c1 * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (k : ℝ)| ≤ δ)
    (j : ℕ) :
    let T2 : ℝ := c2 * R1 ^ (-(9 : ℝ) / 4)
    let Sr : Finset ℕ := S.filter (fun r => r0 + (2 : ℝ) ^ j * L0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ r0 + (2 : ℝ) ^ (j + 1) * L0)
    (Sr.card : ℝ) ≤ (80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) + 3) *
      (1 + 4 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0))) := by
  intro T2 Sr
  have hR1_pos : 0 < R1 := by linarith
  have hT2_pos : 0 < T2 := by dsimp only [T2]; positivity
  have h2jL_pos : 0 < (2 : ℝ) ^ j * L0 := by positivity
  by_cases hempty : Sr = ∅
  · rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  have hne : Sr.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  let φ : ℝ → ℝ := fun t => c1 * t⁻¹ + c2 * t ^ (-(9 : ℝ) / 4)
  let φ' : ℝ → ℝ := fun t => -c1 * t ^ (-(2 : ℝ)) - (9 : ℝ) / 4 * c2 * t ^ (-(13 : ℝ) / 4)
  let g : ℝ → ℝ := fun t => -c1 - (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4)
  let g' : ℝ → ℝ := fun t => (45 : ℝ) / 16 * c2 * t ^ (-(9 : ℝ) / 4)
  have hφ_deriv : ∀ t ∈ Set.Icc (R1 / 2) (2 * R2), HasDerivAt φ (φ' t) t :=
    fun t ht => hasDerivAt_two_monomial c1 c2 t (by linarith [ht.1])
  have hg_deriv : ∀ t ∈ Set.Icc (R1 / 2) (2 * R2), HasDerivAt g (g' t) t :=
    fun t ht => hasDerivAt_g_monomial c1 c2 t (by linarith [ht.1])
  have hg_cont : ContinuousOn g (Set.Icc (R1 / 2) (2 * R2)) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  set a_j : ℝ := max R1 (r0 + (2 : ℝ) ^ j * L0)
  set b_j : ℝ := min R2 (r0 + (2 : ℝ) ^ (j + 1) * L0)
  have hab : a_j ≤ b_j := by
    obtain ⟨r, hr⟩ := hne
    have hrf := Finset.mem_filter.mp hr
    have hrS := hS r hrf.1
    exact le_trans (max_le hrS.1 hrf.2.1) (le_min hrS.2.1 hrf.2.2)
  have hsub_Icc : Set.Icc a_j b_j ⊆ Set.Icc R1 R2 :=
    Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  set F_j : ℝ := T2 * ((2 : ℝ) ^ j * L0) / (2 * 10 ^ (9 : ℕ) * R1 ^ (2 : ℕ))
  set V_j : ℝ := 80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ)
  have hF_j_pos : 0 < F_j := by positivity
  have hφ'_lo : ∀ t ∈ Set.Icc a_j b_j, F_j ≤ φ' t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [(hsub_Icc ht).1]
    have ht_gt_r0 : r0 < t := by linarith [le_max_right R1 (r0 + (2 : ℝ) ^ j * L0), ht.1]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht_gt_r0
      (hg_cont.mono (Set.Icc_subset_Icc hr0_Icc.1 (by linarith [(hsub_Icc ht).2])))
      (fun x hx => hg_deriv x ⟨by linarith [hr0_Icc.1, hx.1], by linarith [(hsub_Icc ht).2, hx.2]⟩)
    have hgt_eq : g t = g' ξ * (t - r0) := by
      have hmul : g' ξ * (t - r0) = g t - g r0 := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr ht_gt_r0.ne')]
      have hg0 : g r0 = 0 := hr0_zero
      linarith
    have hg'_lo : T2 / 200000 ≤ g' ξ := (hg'_bounds ξ ⟨by linarith [hr0_Icc.1, hξ.1], by linarith [(hsub_Icc ht).2, hξ.2]⟩).1
    have ht_r0 : (2 : ℝ) ^ j * L0 ≤ t - r0 := by linarith [le_max_right R1 (r0 + (2 : ℝ) ^ j * L0), ht.1]
    have hgt_lo : T2 / 200000 * ((2 : ℝ) ^ j * L0) ≤ g t := by
      rw [hgt_eq]
      exact mul_le_mul hg'_lo ht_r0 h2jL_pos.le (by linarith [hg'_lo, hT2_pos])
    have ht2 : t ^ (2 : ℕ) ≤ 10000 * R1 ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ ht_pos.le ((hsub_Icc ht).2.trans hR2_le) 2
      linarith [show (100 * R1) ^ (2 : ℕ) = 10000 * R1 ^ (2 : ℕ) by ring]
    rw [show φ' t = g t / t ^ (2 : ℕ) from deriv_eq_g_div_sq c1 c2 t ht_pos]
    rw [show F_j = (T2 / 200000 * ((2 : ℝ) ^ j * L0)) / (10000 * R1 ^ (2 : ℕ)) by
      dsimp only [F_j]; field_simp [hR1_pos.ne']; try ring]
    rw [div_le_div_iff₀ (by positivity) (pow_pos ht_pos 2)]
    have h1 := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ T2 / 200000 * ((2 : ℝ) ^ j * L0))
    have h2 := mul_le_mul_of_nonneg_right hgt_lo (by positivity : 0 ≤ 10000 * R1 ^ (2 : ℕ))
    linarith
  have hvar_j : |φ b_j - φ a_j| ≤ V_j := by
    by_cases hab_eq : a_j = b_j
    · rw [hab_eq, sub_self, abs_zero]; positivity
    have hab_lt : a_j < b_j := lt_of_le_of_ne hab hab_eq
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hab_lt
      (fun t ht => (hφ_deriv t ⟨by linarith [(hsub_Icc ht).1], by linarith [(hsub_Icc ht).2]⟩).continuousAt.continuousWithinAt)
      (fun t ht => hφ_deriv t ⟨by linarith [(hsub_Icc ⟨ht.1.le, ht.2.le⟩).1], by linarith [(hsub_Icc ⟨ht.1.le, ht.2.le⟩).2]⟩)
    have hξ_pos : 0 < ξ := by linarith [(hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).1]
    have hξ_gt_r0 : r0 < ξ := by linarith [le_max_right R1 (r0 + (2 : ℝ) ^ j * L0), hξ.1]
    obtain ⟨ζ, hζ, hgslope⟩ := exists_hasDerivAt_eq_slope g g' hξ_gt_r0
      (hg_cont.mono (Set.Icc_subset_Icc hr0_Icc.1 (by linarith [(hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).2])))
      (fun x hx => hg_deriv x ⟨by linarith [hr0_Icc.1, hx.1], by linarith [(hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).2, hx.2]⟩)
    have hgξ_eq : g ξ = g' ζ * (ξ - r0) := by
      have hmul : g' ζ * (ξ - r0) = g ξ - g r0 := by
        rw [hgslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hξ_gt_r0.ne')]
      have hg0 : g r0 = 0 := hr0_zero
      linarith
    have hg'_hi : g' ζ ≤ 20 * T2 := (hg'_bounds ζ ⟨by linarith [hr0_Icc.1, hζ.1], by linarith [(hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).2, hζ.2]⟩).2
    have hξ_sub : ξ - r0 ≤ 2 * ((2 : ℝ) ^ j * L0) := by
      have : ξ ≤ r0 + (2 : ℝ) ^ (j + 1) * L0 := le_trans hξ.2.le (min_le_right _ _)
      rw [pow_succ] at this; linarith
    have hlen : b_j - a_j ≤ (2 : ℝ) ^ j * L0 := by
      have h1 : r0 + (2 : ℝ) ^ j * L0 ≤ a_j := le_max_right _ _
      have h2 : b_j ≤ r0 + (2 : ℝ) ^ (j + 1) * L0 := min_le_right _ _
      rw [pow_succ] at h2; linarith
    have hφ'_hi : |φ' ξ| ≤ 40 * T2 * ((2 : ℝ) ^ j * L0) / R1 ^ (2 : ℕ) := by
      rw [show φ' ξ = g ξ / ξ ^ (2 : ℕ) from deriv_eq_g_div_sq c1 c2 ξ hξ_pos, hgξ_eq]
      have hnn : 0 ≤ g' ζ * (ξ - r0) / ξ ^ (2 : ℕ) := by
        have hlo : T2 / 200000 ≤ g' ζ := (hg'_bounds ζ ⟨by linarith [hr0_Icc.1, hζ.1], by linarith [(hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).2, hζ.2]⟩).1
        have : 0 ≤ g' ζ := by linarith
        positivity
      rw [abs_of_nonneg hnn]
      have hnum : g' ζ * (ξ - r0) ≤ 40 * T2 * ((2 : ℝ) ^ j * L0) := by
        have := mul_le_mul hg'_hi hξ_sub (by linarith) (by positivity); linarith
      have hden : R1 ^ (2 : ℕ) ≤ ξ ^ (2 : ℕ) :=
        pow_le_pow_left₀ hR1_pos.le (hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).1 2
      exact (div_le_div_of_nonneg_right hnum (pow_pos hξ_pos 2).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hR1_pos 2) hden)
    have hdiff : φ b_j - φ a_j = φ' ξ * (b_j - a_j) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hab_lt.ne')]
    rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < b_j - a_j)]
    have hmul := mul_le_mul hφ'_hi hlen (by linarith) (by positivity)
    dsimp only [V_j]
    have hrew : 40 * T2 * ((2 : ℝ) ^ j * L0) / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) =
        40 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) := by ring
    have hrew2 : 80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) =
        2 * (40 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ)) := by ring
    linarith [show (0 : ℝ) ≤ 40 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) by positivity]
  have hcrude := crude_frac_bound (S := Sr) hF_j_pos (by positivity) hδ0 hδ1
    (fun t ht => hφ_deriv t ⟨by linarith [(hsub_Icc ht).1], by linarith [(hsub_Icc ht).2]⟩)
    (Or.inl hφ'_lo) hvar_j (fun r hr => by
      have hrf := Finset.mem_filter.mp hr
      have hrS := hS r hrf.1
      exact ⟨max_le hrS.1 hrf.2.1, le_min hrS.2.1 hrf.2.2, hrS.2.2⟩)
  have hrew : 2 * δ / F_j = 4 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0)) := by
    dsimp only [F_j]; field_simp [hT2_pos.ne', hR1_pos.ne', hL0_pos.ne']; try ring
  rwa [hrew] at hcrude

/-- Left dyadic interval bound for `two_monomial_case2`. -/
private lemma two_monomial_dyadic_left {R1 R2 c1 c2 δ r0 L0 : ℝ} {S : Finset ℕ}
    (hR1 : 1 ≤ R1) (hR12 : R1 ≤ R2) (hR2_le : R2 ≤ 100 * R1)
    (hc2 : 0 < c2) (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 2) (hL0_pos : 0 < L0)
    (hr0_Icc : r0 ∈ Set.Icc (R1 / 2) (2 * R2))
    (hr0_zero : -c1 - (9 : ℝ) / 4 * c2 * r0 ^ (-(5 : ℝ) / 4) = 0)
    (hg'_bounds : ∀ t ∈ Set.Icc (R1 / 2) (2 * R2),
      (c2 * R1 ^ (-(9 : ℝ) / 4)) / 200000 ≤ (45 : ℝ) / 16 * c2 * t ^ (-(9 : ℝ) / 4) ∧
      (45 : ℝ) / 16 * c2 * t ^ (-(9 : ℝ) / 4) ≤ 20 * (c2 * R1 ^ (-(9 : ℝ) / 4)))
    (hS : ∀ r ∈ S, R1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ R2 ∧
      ∃ k : ℤ, |c1 * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (k : ℝ)| ≤ δ)
    (j : ℕ) :
    let T2 : ℝ := c2 * R1 ^ (-(9 : ℝ) / 4)
    let Sl : Finset ℕ := S.filter (fun r => r0 - (2 : ℝ) ^ (j + 1) * L0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ r0 - (2 : ℝ) ^ j * L0)
    (Sl.card : ℝ) ≤ (80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) + 3) *
      (1 + 4 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0))) := by
  intro T2 Sl
  have hR1_pos : 0 < R1 := by linarith
  have hT2_pos : 0 < T2 := by dsimp only [T2]; positivity
  have h2jL_pos : 0 < (2 : ℝ) ^ j * L0 := by positivity
  by_cases hempty : Sl = ∅
  · rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  have hne : Sl.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  let φ : ℝ → ℝ := fun t => c1 * t⁻¹ + c2 * t ^ (-(9 : ℝ) / 4)
  let φ' : ℝ → ℝ := fun t => -c1 * t ^ (-(2 : ℝ)) - (9 : ℝ) / 4 * c2 * t ^ (-(13 : ℝ) / 4)
  let g : ℝ → ℝ := fun t => -c1 - (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4)
  let g' : ℝ → ℝ := fun t => (45 : ℝ) / 16 * c2 * t ^ (-(9 : ℝ) / 4)
  have hφ_deriv : ∀ t ∈ Set.Icc (R1 / 2) (2 * R2), HasDerivAt φ (φ' t) t :=
    fun t ht => hasDerivAt_two_monomial c1 c2 t (by linarith [ht.1])
  have hg_deriv : ∀ t ∈ Set.Icc (R1 / 2) (2 * R2), HasDerivAt g (g' t) t :=
    fun t ht => hasDerivAt_g_monomial c1 c2 t (by linarith [ht.1])
  have hg_cont : ContinuousOn g (Set.Icc (R1 / 2) (2 * R2)) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  set a_j : ℝ := max R1 (r0 - (2 : ℝ) ^ (j + 1) * L0)
  set b_j : ℝ := min R2 (r0 - (2 : ℝ) ^ j * L0)
  have hab : a_j ≤ b_j := by
    obtain ⟨r, hr⟩ := hne
    have hrf := Finset.mem_filter.mp hr
    have hrS := hS r hrf.1
    exact le_trans (max_le hrS.1 hrf.2.1) (le_min hrS.2.1 hrf.2.2)
  have hsub_Icc : Set.Icc a_j b_j ⊆ Set.Icc R1 R2 :=
    Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  set F_j : ℝ := T2 * ((2 : ℝ) ^ j * L0) / (2 * 10 ^ (9 : ℕ) * R1 ^ (2 : ℕ))
  set V_j : ℝ := 80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ)
  have hF_j_pos : 0 < F_j := by positivity
  have hφ'_hi_neg : ∀ t ∈ Set.Icc a_j b_j, φ' t ≤ -F_j := by
    intro t ht
    have ht_pos : 0 < t := by linarith [(hsub_Icc ht).1]
    have ht_lt_r0 : t < r0 := by linarith [min_le_right R2 (r0 - (2 : ℝ) ^ j * L0), ht.2]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht_lt_r0
      (hg_cont.mono (Set.Icc_subset_Icc (by linarith [(hsub_Icc ht).1]) hr0_Icc.2))
      (fun x hx => hg_deriv x ⟨by linarith [(hsub_Icc ht).1, hx.1], by linarith [hr0_Icc.2, hx.2]⟩)
    have hgt_eq : -g t = g' ξ * (r0 - t) := by
      have hmul : g' ξ * (r0 - t) = g r0 - g t := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr ht_lt_r0.ne')]
      have hg0 : g r0 = 0 := hr0_zero
      linarith
    have hg'_lo : T2 / 200000 ≤ g' ξ := (hg'_bounds ξ ⟨by linarith [(hsub_Icc ht).1, hξ.1], by linarith [hr0_Icc.2, hξ.2]⟩).1
    have ht_r0 : (2 : ℝ) ^ j * L0 ≤ r0 - t := by linarith [min_le_right R2 (r0 - (2 : ℝ) ^ j * L0), ht.2]
    have hgt_lo : T2 / 200000 * ((2 : ℝ) ^ j * L0) ≤ -g t := by
      rw [hgt_eq]
      exact mul_le_mul hg'_lo ht_r0 h2jL_pos.le (by linarith [hg'_lo, hT2_pos])
    have ht2 : t ^ (2 : ℕ) ≤ 10000 * R1 ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ ht_pos.le ((hsub_Icc ht).2.trans hR2_le) 2
      linarith [show (100 * R1) ^ (2 : ℕ) = 10000 * R1 ^ (2 : ℕ) by ring]
    rw [show φ' t = g t / t ^ (2 : ℕ) from deriv_eq_g_div_sq c1 c2 t ht_pos]
    have hstep : T2 / 200000 * ((2 : ℝ) ^ j * L0) / (10000 * R1 ^ (2 : ℕ)) ≤ (-g t) / t ^ (2 : ℕ) := by
      rw [div_le_div_iff₀ (by positivity) (pow_pos ht_pos 2)]
      have h1 := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ T2 / 200000 * ((2 : ℝ) ^ j * L0))
      have h2 := mul_le_mul_of_nonneg_right hgt_lo (by positivity : 0 ≤ 10000 * R1 ^ (2 : ℕ))
      linarith
    have hlhs : T2 / 200000 * ((2 : ℝ) ^ j * L0) / (10000 * R1 ^ (2 : ℕ)) = F_j := by
      dsimp only [F_j]; field_simp [hR1_pos.ne']; try ring
    have hneg : (-g t) / t ^ (2 : ℕ) = -(g t / t ^ (2 : ℕ)) := by ring
    linarith
  have hvar_j : |φ b_j - φ a_j| ≤ V_j := by
    by_cases hab_eq : a_j = b_j
    · rw [hab_eq, sub_self, abs_zero]; positivity
    have hab_lt : a_j < b_j := lt_of_le_of_ne hab hab_eq
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hab_lt
      (fun t ht => (hφ_deriv t ⟨by linarith [(hsub_Icc ht).1], by linarith [(hsub_Icc ht).2]⟩).continuousAt.continuousWithinAt)
      (fun t ht => hφ_deriv t ⟨by linarith [(hsub_Icc ⟨ht.1.le, ht.2.le⟩).1], by linarith [(hsub_Icc ⟨ht.1.le, ht.2.le⟩).2]⟩)
    have hξ_pos : 0 < ξ := by linarith [(hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).1]
    have hξ_lt_r0 : ξ < r0 := by linarith [min_le_right R2 (r0 - (2 : ℝ) ^ j * L0), hξ.2]
    obtain ⟨ζ, hζ, hgslope⟩ := exists_hasDerivAt_eq_slope g g' hξ_lt_r0
      (hg_cont.mono (Set.Icc_subset_Icc (by linarith [(hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).1]) hr0_Icc.2))
      (fun x hx => hg_deriv x ⟨by linarith [(hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).1, hx.1], by linarith [hr0_Icc.2, hx.2]⟩)
    have hgξ_eq : -g ξ = g' ζ * (r0 - ξ) := by
      have hmul : g' ζ * (r0 - ξ) = g r0 - g ξ := by
        rw [hgslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hξ_lt_r0.ne')]
      have hg0 : g r0 = 0 := hr0_zero
      linarith
    have hg'_hi : g' ζ ≤ 20 * T2 := (hg'_bounds ζ ⟨by linarith [(hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).1, hζ.1], by linarith [hr0_Icc.2, hζ.2]⟩).2
    have hξ_sub : r0 - ξ ≤ 2 * ((2 : ℝ) ^ j * L0) := by
      have : r0 - (2 : ℝ) ^ (j + 1) * L0 ≤ ξ := le_trans (le_max_right _ _) hξ.1.le
      rw [pow_succ] at this; linarith
    have hlen : b_j - a_j ≤ (2 : ℝ) ^ j * L0 := by
      have h1 : r0 - (2 : ℝ) ^ (j + 1) * L0 ≤ a_j := le_max_right _ _
      have h2 : b_j ≤ r0 - (2 : ℝ) ^ j * L0 := min_le_right _ _
      rw [pow_succ] at h1; linarith
    have hφ'_hi : |φ' ξ| ≤ 40 * T2 * ((2 : ℝ) ^ j * L0) / R1 ^ (2 : ℕ) := by
      rw [show φ' ξ = g ξ / ξ ^ (2 : ℕ) from deriv_eq_g_div_sq c1 c2 ξ hξ_pos]
      rw [abs_div, abs_of_pos (pow_pos hξ_pos 2), ← abs_neg, hgξ_eq]
      have hnn : 0 ≤ g' ζ * (r0 - ξ) := by
        have hlo : T2 / 200000 ≤ g' ζ := (hg'_bounds ζ ⟨by linarith [(hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).1, hζ.1], by linarith [hr0_Icc.2, hζ.2]⟩).1
        have : 0 ≤ g' ζ := by linarith
        positivity
      rw [abs_of_nonneg hnn]
      have hnum : g' ζ * (r0 - ξ) ≤ 40 * T2 * ((2 : ℝ) ^ j * L0) := by
        have := mul_le_mul hg'_hi hξ_sub (by linarith) (by positivity); linarith
      have hden : R1 ^ (2 : ℕ) ≤ ξ ^ (2 : ℕ) :=
        pow_le_pow_left₀ hR1_pos.le (hsub_Icc ⟨hξ.1.le, hξ.2.le⟩).1 2
      exact (div_le_div_of_nonneg_right hnum (pow_pos hξ_pos 2).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hR1_pos 2) hden)
    have hdiff : φ b_j - φ a_j = φ' ξ * (b_j - a_j) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hab_lt.ne')]
    rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < b_j - a_j)]
    have hmul := mul_le_mul hφ'_hi hlen (by linarith) (by positivity)
    dsimp only [V_j]
    have hrew : 40 * T2 * ((2 : ℝ) ^ j * L0) / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) =
        40 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) := by ring
    have hrew2 : 80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) =
        2 * (40 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ)) := by ring
    linarith [show (0 : ℝ) ≤ 40 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) by positivity]
  have hcrude := crude_frac_bound (S := Sl) hF_j_pos (by positivity) hδ0 hδ1
    (fun t ht => hφ_deriv t ⟨by linarith [(hsub_Icc ht).1], by linarith [(hsub_Icc ht).2]⟩)
    (Or.inr hφ'_hi_neg) hvar_j (fun r hr => by
      have hrf := Finset.mem_filter.mp hr
      have hrS := hS r hrf.1
      exact ⟨max_le hrS.1 hrf.2.1, le_min hrS.2.1 hrf.2.2, hrS.2.2⟩)
  have hrew : 2 * δ / F_j = 4 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0)) := by
    dsimp only [F_j]; field_simp [hT2_pos.ne', hR1_pos.ne', hL0_pos.ne']; try ring
  rwa [hrew] at hcrude

/-- Geometric series summation helper for `two_monomial_case2`. -/
private lemma two_monomial_case2_sum {R1 R2 T2 δ L0 : ℝ} {K : ℕ}
    (hR1 : 1 ≤ R1) (hR12 : R1 ≤ R2) (hR2_le : R2 ≤ 100 * R1)
    (hT2_pos : 0 < T2) (hδ0 : 0 < δ) (hL0_pos : 0 < L0)
    (hL0_ge_sq : R1 * Real.sqrt (δ / T2) ≤ L0)
    (hK_def : K = Nat.log 2 ⌈2 * R2⌉₊ + 2) :
    ∑ j ∈ Finset.range K,
      (80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) *
          (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) +
        320 * 10 ^ (9 : ℕ) * δ * ((2 : ℝ) ^ j * L0) *
          (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) +
        3 + 12 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0))) ≤
      6400000 * T2 + 1280 * 10 ^ (9 : ℕ) * (R2 * δ) +
        3 * (2 * Real.log (R2 + 2) + 5) + 24 * 10 ^ (9 : ℕ) * (R1 * Real.sqrt (δ / T2)) := by
  have hR1_pos : 0 < R1 := by linarith
  have hR2_pos : 0 < R2 := by linarith
  -- Sum each of the 4 geometric/constant series over j ∈ range K
  set Jact := (Finset.range K).filter (fun j => (2 : ℝ) ^ j * L0 ≤ 2 * R2)
  have hgeom4 : ∑ j ∈ Jact, ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) ≤ 8 * R2 ^ (2 : ℕ) := by
    by_cases hJe : Jact = ∅
    · rw [hJe, Finset.sum_empty]; positivity
    have hJne : Jact.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJe
    set jmax := Jact.max' hJne
    have hjmax_le : (2 : ℝ) ^ jmax * L0 ≤ 2 * R2 := (Finset.mem_filter.mp (Jact.max'_mem hJne)).2
    have hsub : Jact ⊆ Finset.range (jmax + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' Jact j hj))
    have h1 : ∑ j ∈ Jact, ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) ≤
        ∑ j ∈ Finset.range (jmax + 1), ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ j ∈ Finset.range (jmax + 1), ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) =
        L0 ^ (2 : ℕ) * ∑ j ∈ Finset.range (jmax + 1), (4 : ℝ) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num; try ring
    have h3 : ∑ j ∈ Finset.range (jmax + 1), (4 : ℝ) ^ j ≤ 2 * (4 : ℝ) ^ jmax := by
      rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]
      have : (4 : ℝ) ^ (jmax + 1) = 4 * (4 : ℝ) ^ jmax := by rw [pow_succ]; try ring
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) jmax]
    have h4 : L0 ^ (2 : ℕ) * (2 * (4 : ℝ) ^ jmax) = 2 * ((2 : ℝ) ^ jmax * L0) ^ (2 : ℕ) := by
      rw [mul_pow, ← pow_mul, mul_comm jmax 2, pow_mul]; norm_num; try ring
    have h5 : ((2 : ℝ) ^ jmax * L0) ^ (2 : ℕ) ≤ 4 * R2 ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hjmax_le 2
      linarith [show (2 * R2) ^ (2 : ℕ) = 4 * R2 ^ (2 : ℕ) by ring]
    have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg L0)
    linarith
  have hgeom2 : ∑ j ∈ Jact, ((2 : ℝ) ^ j * L0) ≤ 4 * R2 := by
    by_cases hJe : Jact = ∅
    · rw [hJe, Finset.sum_empty]; positivity
    have hJne : Jact.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJe
    set jmax := Jact.max' hJne
    have hjmax_le : (2 : ℝ) ^ jmax * L0 ≤ 2 * R2 := (Finset.mem_filter.mp (Jact.max'_mem hJne)).2
    have hsub : Jact ⊆ Finset.range (jmax + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' Jact j hj))
    have h1 : ∑ j ∈ Jact, ((2 : ℝ) ^ j * L0) ≤ ∑ j ∈ Finset.range (jmax + 1), ((2 : ℝ) ^ j * L0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ j ∈ Finset.range (jmax + 1), ((2 : ℝ) ^ j * L0) =
        L0 * ∑ j ∈ Finset.range (jmax + 1), (2 : ℝ) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ j ∈ Finset.range (jmax + 1), (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ jmax := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) jmax]
    have h4 := mul_le_mul_of_nonneg_left h3 hL0_pos.le
    linarith
  have hgeom_inv : ∑ j ∈ Finset.range K, ((2 : ℝ) ^ j)⁻¹ ≤ 2 := by
    have hrew : ∑ j ∈ Finset.range K, ((2 : ℝ) ^ j)⁻¹ = ∑ j ∈ Finset.range K, ((1 : ℝ) / 2) ^ j := by
      refine Finset.sum_congr rfl fun j _ => by rw [one_div, inv_pow]
    rw [hrew, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
    have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ K := by positivity
    have hdiv : (((1 : ℝ) / 2) ^ K - 1) / ((1 : ℝ) / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ K := by ring
    linarith
  have hK_le : (K : ℝ) ≤ 2 * Real.log (R2 + 2) + 5 := by
    have hceil_pos : 1 ≤ ⌈2 * R2⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.le_ceil (2 * R2); rw [h0] at this; norm_num at this; linarith)
    have hpow : (2 : ℝ) ^ (Nat.log 2 ⌈2 * R2⌉₊) ≤ (⌈2 * R2⌉₊ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hceil_le : (⌈2 * R2⌉₊ : ℝ) ≤ 2 * R2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hle_2R : (2 : ℝ) ^ (Nat.log 2 ⌈2 * R2⌉₊) ≤ 2 * (R2 + 2) := by linarith
    have hlog := Real.log_le_log (by positivity) hle_2R
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
    have hlog2_lo : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hmul := mul_le_mul_of_nonneg_left hlog2_lo.le (Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌈2 * R2⌉₊))
    have hK_r : (K : ℝ) = (Nat.log 2 ⌈2 * R2⌉₊ : ℝ) + 2 := by rw [hK_def]; push_cast; try ring
    linarith
  -- Bound sum over j ∈ range K of the common RHS
  have hsum_rhs : ∑ j ∈ Finset.range K,
      (80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) *
          (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) +
        320 * 10 ^ (9 : ℕ) * δ * ((2 : ℝ) ^ j * L0) *
          (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) +
        3 + 12 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0))) ≤
      6400000 * T2 + 1280 * 10 ^ (9 : ℕ) * (R2 * δ) +
        3 * (2 * Real.log (R2 + 2) + 5) + 24 * 10 ^ (9 : ℕ) * (R1 * Real.sqrt (δ / T2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ j ∈ Finset.range K, 80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) *
        (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) ≤ 6400000 * T2 := by
      have hrew : ∑ j ∈ Finset.range K, 80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) *
          (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) =
          80 * T2 / R1 ^ (2 : ℕ) * ∑ j ∈ Jact, ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left hgeom4 (by positivity : 0 ≤ 80 * T2 / R1 ^ (2 : ℕ))
      have h2 : R2 ^ (2 : ℕ) ≤ 10000 * R1 ^ (2 : ℕ) := by
        have := pow_le_pow_left₀ hR2_pos.le hR2_le 2
        linarith [show (100 * R1) ^ (2 : ℕ) = 10000 * R1 ^ (2 : ℕ) by ring]
      have h3 : 80 * T2 / R1 ^ (2 : ℕ) * (8 * R2 ^ (2 : ℕ)) ≤ 6400000 * T2 := by
        have : 80 * T2 / R1 ^ (2 : ℕ) * (8 * (10000 * R1 ^ (2 : ℕ))) = 6400000 * T2 := by
          field_simp [hR1_pos.ne']; try ring
        have := mul_le_mul_of_nonneg_left (show 8 * R2 ^ (2 : ℕ) ≤ 8 * (10000 * R1 ^ (2 : ℕ)) by linarith)
          (by positivity : 0 ≤ 80 * T2 / R1 ^ (2 : ℕ))
        linarith
      exact h1.trans h3
    have hs2 : ∑ j ∈ Finset.range K, 320 * 10 ^ (9 : ℕ) * δ * ((2 : ℝ) ^ j * L0) *
        (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) ≤ 1280 * 10 ^ (9 : ℕ) * (R2 * δ) := by
      have hrew : ∑ j ∈ Finset.range K, 320 * 10 ^ (9 : ℕ) * δ * ((2 : ℝ) ^ j * L0) *
          (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) =
          320 * 10 ^ (9 : ℕ) * δ * ∑ j ∈ Jact, ((2 : ℝ) ^ j * L0) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left hgeom2 (by positivity : 0 ≤ 320 * 10 ^ (9 : ℕ) * δ)
      linarith
    have hs3 : ∑ _j ∈ Finset.range K, (3 : ℝ) ≤ 3 * (2 * Real.log (R2 + 2) + 5) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
    have hs4 : ∑ j ∈ Finset.range K, 12 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0)) ≤
        24 * 10 ^ (9 : ℕ) * (R1 * Real.sqrt (δ / T2)) := by
      have hrew : ∑ j ∈ Finset.range K, 12 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0)) =
          (12 * 10 ^ (9 : ℕ) * (δ * R1 ^ (2 : ℕ) / (T2 * L0))) * ∑ j ∈ Finset.range K, ((2 : ℝ) ^ j)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
          field_simp [hT2_pos.ne', hL0_pos.ne']; try ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left hgeom_inv
        (by positivity : 0 ≤ 12 * 10 ^ (9 : ℕ) * (δ * R1 ^ (2 : ℕ) / (T2 * L0)))
      have h2 : δ * R1 ^ (2 : ℕ) / (T2 * L0) ≤ R1 * Real.sqrt (δ / T2) := by
        rw [div_le_iff₀ (by positivity)]
        have hsq : Real.sqrt (δ / T2) * Real.sqrt (δ / T2) = δ / T2 := Real.mul_self_sqrt (by positivity)
        have h3 := mul_le_mul_of_nonneg_left hL0_ge_sq (by positivity : 0 ≤ R1 * Real.sqrt (δ / T2) * T2)
        have h4 : R1 * Real.sqrt (δ / T2) * T2 * (R1 * Real.sqrt (δ / T2)) = δ * R1 ^ (2 : ℕ) := by
          calc
            R1 * Real.sqrt (δ / T2) * T2 * (R1 * Real.sqrt (δ / T2))
                = R1 ^ (2 : ℕ) * T2 * (Real.sqrt (δ / T2) * Real.sqrt (δ / T2)) := by ring
            _ = R1 ^ (2 : ℕ) * T2 * (δ / T2) := by rw [hsq]
            _ = δ * R1 ^ (2 : ℕ) := by field_simp [hT2_pos.ne']
        linarith
      linarith
    exact add_le_add (add_le_add (add_le_add hs1 hs2) hs3) hs4
  exact hsum_rhs

/-- Case 2 (stationary point) helper for `two_monomial_frac_bound`. -/
private lemma two_monomial_case2 {R1 R2 c1 c2 δ : ℝ} {S : Finset ℕ}
    (hR1 : 1 ≤ R1) (hR12 : R1 ≤ R2) (hR2_le : R2 ≤ 100 * R1)
    (hc2 : 0 < c2) (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 2)
    (hS : ∀ r ∈ S, R1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ R2 ∧
      ∃ k : ℤ, |c1 * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (k : ℝ)| ≤ δ)
    (hcase1a : ¬ (c2 * R1 ^ (-(9 : ℝ) / 4)) * R1 / 100000 ≤ -c1 - (9 : ℝ) / 4 * c2 * R1 ^ (-(5 : ℝ) / 4))
    (hcase1b : ¬ -c1 - (9 : ℝ) / 4 * c2 * R2 ^ (-(5 : ℝ) / 4) ≤ -((c2 * R1 ^ (-(9 : ℝ) / 4)) * R1 / 100000)) :
    (S.card : ℝ) ≤ 10 ^ (13 : ℕ) *
      (max (|c1| / R1) (c2 * R1 ^ (-(9 : ℝ) / 4)) + R2 * δ +
        R1 * Real.sqrt (δ / (c2 * R1 ^ (-(9 : ℝ) / 4))) + Real.log (R2 + 2) + 1) := by
  classical
  set T2 : ℝ := c2 * R1 ^ (-(9 : ℝ) / 4)
  set T : ℝ := max (|c1| / R1) T2
  have hR1_pos : 0 < R1 := by linarith
  have hR2_pos : 0 < R2 := by linarith
  have hT2_pos : 0 < T2 := by dsimp only [T2]; positivity
  have hT_ge_T2 : T2 ≤ T := le_max_right _ _
  have hT_pos : 0 < T := lt_of_lt_of_le hT2_pos hT_ge_T2
  let φ : ℝ → ℝ := fun t => c1 * t⁻¹ + c2 * t ^ (-(9 : ℝ) / 4)
  let φ' : ℝ → ℝ := fun t => -c1 * t ^ (-(2 : ℝ)) - (9 : ℝ) / 4 * c2 * t ^ (-(13 : ℝ) / 4)
  let g : ℝ → ℝ := fun t => -c1 - (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4)
  let g' : ℝ → ℝ := fun t => (45 : ℝ) / 16 * c2 * t ^ (-(9 : ℝ) / 4)
  have hφ_deriv : ∀ t ∈ Set.Icc (R1 / 2) (2 * R2), HasDerivAt φ (φ' t) t :=
    fun t ht => hasDerivAt_two_monomial c1 c2 t (by linarith [ht.1])
  have hg_deriv : ∀ t ∈ Set.Icc (R1 / 2) (2 * R2), HasDerivAt g (g' t) t :=
    fun t ht => hasDerivAt_g_monomial c1 c2 t (by linarith [ht.1])
  -- Case 2: stationary point r0 ∈ [R1 / 2, 2 * R2] with g(r0) = 0
  push Not at hcase1a hcase1b
  have h1a : g R1 < T2 * R1 / 100000 := hcase1a
  have h1b : -(T2 * R1 / 100000) < g R2 := hcase1b
  have hg_lo : g (R1 / 2) ≤ 0 := by
    have hpow : (R1 / 2) ^ (-(5 : ℝ) / 4) = 2 ^ ((5 : ℝ) / 4) * R1 ^ (-(5 : ℝ) / 4) := by
      rw [Real.div_rpow hR1_pos.le (by norm_num : (0 : ℝ) ≤ 2),
        show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    have h25 : (2 : ℝ) ≤ 2 ^ ((5 : ℝ) / 4) := by
      conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hT2R1 : T2 * R1 = c2 * R1 ^ (-(5 : ℝ) / 4) := by
      dsimp only [T2]
      have : R1 ^ (-(9 : ℝ) / 4) * R1 = R1 ^ (-(5 : ℝ) / 4) := by
        rw [← Real.rpow_add_one hR1_pos.ne']; norm_num
      rw [mul_assoc, this]
    have hdiff : g (R1 / 2) - g R1 = -(9 : ℝ) / 4 * (2 ^ ((5 : ℝ) / 4) - 1) * (T2 * R1) := by
      dsimp only [g]; rw [hpow, hT2R1]; try ring
    have hT2R1_pos : 0 < T2 * R1 := mul_pos hT2_pos hR1_pos
    have hmul := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 ^ ((5 : ℝ) / 4) - 1 by linarith) hT2R1_pos.le
    linarith
  have hg_hi : 0 ≤ g (2 * R2) := by
    have hpow : (2 * R2) ^ (-(5 : ℝ) / 4) = 2 ^ (-(5 : ℝ) / 4) * R2 ^ (-(5 : ℝ) / 4) :=
      Real.mul_rpow (by norm_num) hR2_pos.le
    have h2m : 2 ^ (-(5 : ℝ) / 4) ≤ (1 : ℝ) / 2 := by
      rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        one_div]
      refine inv_anti₀ (by norm_num) ?_
      conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hR2_lb : (1 : ℝ) / 1000 * (T2 * R1) ≤ c2 * R2 ^ (-(5 : ℝ) / 4) := by
      have h1 : (100 * R1) ^ (-(5 : ℝ) / 4) ≤ R2 ^ (-(5 : ℝ) / 4) := by
        rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_neg hR2_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hR2_pos _)
          (Real.rpow_le_rpow hR2_pos.le hR2_le (by norm_num))
      have h100 : (100 : ℝ) ^ ((5 : ℝ) / 4) ≤ 1000 := by
        have h4 : ((100 : ℝ) ^ ((5 : ℝ) / 4)) ^ (4 : ℕ) ≤ (1000 : ℝ) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]; norm_num
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0); linarith
      have h100inv : (1 : ℝ) / 1000 ≤ (100 : ℝ) ^ (-(5 : ℝ) / 4) := by
        rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 100),
          one_div]
        exact inv_anti₀ (by positivity) h100
      have hmul : (100 * R1) ^ (-(5 : ℝ) / 4) = (100 : ℝ) ^ (-(5 : ℝ) / 4) * R1 ^ (-(5 : ℝ) / 4) :=
        Real.mul_rpow (by norm_num) hR1_pos.le
      have hT2R1 : T2 * R1 = c2 * R1 ^ (-(5 : ℝ) / 4) := by
        dsimp only [T2]
        have : R1 ^ (-(9 : ℝ) / 4) * R1 = R1 ^ (-(5 : ℝ) / 4) := by
          rw [← Real.rpow_add_one hR1_pos.ne']; norm_num
        rw [mul_assoc, this]
      rw [hT2R1]
      have hstep := mul_le_mul_of_nonneg_right h100inv (Real.rpow_nonneg hR1_pos.le (-(5 : ℝ) / 4))
      rw [← hmul] at hstep
      have := mul_le_mul_of_nonneg_left (hstep.trans h1) hc2.le
      linarith
    have hdiff : g (2 * R2) - g R2 = (9 : ℝ) / 4 * (1 - 2 ^ (-(5 : ℝ) / 4)) * (c2 * R2 ^ (-(5 : ℝ) / 4)) := by
      dsimp only [g]; rw [hpow]; try ring
    have hT2R1_pos : 0 < T2 * R1 := mul_pos hT2_pos hR1_pos
    have hm1 : (1 : ℝ) / 2 * ((1 : ℝ) / 1000 * (T2 * R1)) ≤
        (1 - 2 ^ (-(5 : ℝ) / 4)) * (c2 * R2 ^ (-(5 : ℝ) / 4)) :=
      mul_le_mul (by linarith) hR2_lb (by positivity) (by linarith)
    linarith
  -- IVT gives r0 ∈ [R1/2, 2*R2] with g r0 = 0
  have hg_cont : ContinuousOn g (Set.Icc (R1 / 2) (2 * R2)) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨r0, hr0_Icc, hr0_zero⟩ := intermediate_value_Icc (by linarith : R1 / 2 ≤ 2 * R2)
    hg_cont ⟨hg_lo, hg_hi⟩
  -- Bounds on g'(t) on [R1/2, 2*R2]: T2 / 200000 <= g'(t) <= 20 * T2
  have hg'_bounds : ∀ t ∈ Set.Icc (R1 / 2) (2 * R2), T2 / 200000 ≤ g' t ∧ g' t ≤ 20 * T2 := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    dsimp only [g', T2]
    constructor
    · have h200 : (200 : ℝ) ^ ((9 : ℝ) / 4) ≤ 200000 := by
        have h4 : ((200 : ℝ) ^ ((9 : ℝ) / 4)) ^ (4 : ℕ) ≤ (200000 : ℝ) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 200)]; norm_num
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0); linarith
      have h1 : (200 * R1) ^ (-(9 : ℝ) / 4) ≤ t ^ (-(9 : ℝ) / 4) := by
        rw [show -(9 : ℝ) / 4 = -((9 : ℝ) / 4) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_neg ht_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
          (Real.rpow_le_rpow ht_pos.le (by linarith [ht.2]) (by norm_num))
      rw [Real.mul_rpow (by norm_num) hR1_pos.le] at h1
      have hinv : (1 : ℝ) / 200000 ≤ (200 : ℝ) ^ (-(9 : ℝ) / 4) := by
        rw [show -(9 : ℝ) / 4 = -((9 : ℝ) / 4) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 200),
          one_div]
        exact inv_anti₀ (by positivity) h200
      have h2 := mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hR1_pos.le (-(9 : ℝ) / 4))
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hc2.le
      have hpos : 0 < c2 * R1 ^ (-(9 : ℝ) / 4) := mul_pos hc2 (Real.rpow_pos_of_pos hR1_pos _)
      have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 45 / 16)
      linarith
    · have h1 : t ^ (-(9 : ℝ) / 4) ≤ (R1 / 2) ^ (-(9 : ℝ) / 4) := by
        rw [show -(9 : ℝ) / 4 = -((9 : ℝ) / 4) by norm_num, Real.rpow_neg ht_pos.le,
          Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) ht.1 (by norm_num))
      have h2 : (R1 / 2) ^ (-(9 : ℝ) / 4) = 2 ^ ((9 : ℝ) / 4) * R1 ^ (-(9 : ℝ) / 4) := by
        rw [Real.div_rpow hR1_pos.le (by norm_num),
          show -(9 : ℝ) / 4 = -((9 : ℝ) / 4) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]
      have h29 : (2 : ℝ) ^ ((9 : ℝ) / 4) ≤ 5 := by
        have h4 : ((2 : ℝ) ^ ((9 : ℝ) / 4)) ^ (4 : ℕ) ≤ (5 : ℝ) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0); linarith
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 hc2.le
      have h4 := mul_le_mul_of_nonneg_right h29 (Real.rpow_nonneg hR1_pos.le (-(9 : ℝ) / 4))
      have h5 := mul_le_mul_of_nonneg_left h4 hc2.le
      have h6 := mul_le_mul_of_nonneg_left (h3.trans (by linarith : c2 * (2 ^ ((9 : ℝ) / 4) * R1 ^ (-(9 : ℝ) / 4)) ≤ 5 * (c2 * R1 ^ (-(9 : ℝ) / 4)))) (by norm_num : (0 : ℝ) ≤ 45 / 16)
      have hpos : 0 < c2 * R1 ^ (-(9 : ℝ) / 4) := mul_pos hc2 (Real.rpow_pos_of_pos hR1_pos _)
      linarith
  -- Dyadic splitting around r0 with scale L0 = max 1 (R1 * sqrt(δ / T2))
  set L0 : ℝ := max 1 (R1 * Real.sqrt (δ / T2))
  have hL0_ge1 : 1 ≤ L0 := le_max_left _ _
  have hL0_ge_sq : R1 * Real.sqrt (δ / T2) ≤ L0 := le_max_right _ _
  have hL0_pos : 0 < L0 := by linarith
  set K : ℕ := Nat.log 2 ⌈2 * R2⌉₊ + 2
  -- Partition S into: center (|r - r0| <= L0), right dyadic j < K, left dyadic j < K
  set Sc : Finset ℕ := S.filter (fun r : ℕ => |(r : ℝ) - r0| ≤ L0)
  let Sr : ℕ → Finset ℕ := fun j => S.filter (fun r =>
    r0 + (2 : ℝ) ^ j * L0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ r0 + (2 : ℝ) ^ (j + 1) * L0)
  let Sl : ℕ → Finset ℕ := fun j => S.filter (fun r =>
    r0 - (2 : ℝ) ^ (j + 1) * L0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ r0 - (2 : ℝ) ^ j * L0)
  have hcover : S ⊆ Sc ∪ (Finset.range K).biUnion Sr ∪ (Finset.range K).biUnion Sl := by
    intro r hr
    by_cases hc : |(r : ℝ) - r0| ≤ L0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hc⟩))
    · push Not at hc
      have hr_Icc := hS r hr
      have hdist_le : |(r : ℝ) - r0| ≤ 2 * R2 := by
        rw [abs_le]; constructor <;> linarith [hr_Icc.1, hr_Icc.2.1, hr0_Icc.1, hr0_Icc.2]
      set q := ⌊|(r : ℝ) - r0| / L0⌋₊
      have hq_ge1 : 1 ≤ q := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hL0_pos).mpr hc.le)
      set j := Nat.log 2 q
      have hj_lo : (2 : ℝ) ^ j ≤ |(r : ℝ) - r0| / L0 :=
        le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)) (Nat.floor_le (by positivity))
      have hj_hi : |(r : ℝ) - r0| / L0 ≤ (2 : ℝ) ^ (j + 1) := by
        have h1 : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
        have h2 : |(r : ℝ) - r0| / L0 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : (q : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast (show q + 1 ≤ 2 ^ (j + 1) by omega)
        linarith
      have hj_lt_K : j < K := by
        have hq_le : q ≤ ⌈2 * R2⌉₊ := by
          have h1 : (q : ℝ) ≤ |(r : ℝ) - r0| / L0 := Nat.floor_le (by positivity)
          have h2 : |(r : ℝ) - r0| / L0 ≤ 2 * R2 := (div_le_self (abs_nonneg _) hL0_ge1).trans hdist_le
          exact_mod_cast (h1.trans (h2.trans (Nat.le_ceil _)))
        have : j ≤ Nat.log 2 ⌈2 * R2⌉₊ := Nat.log_mono_right hq_le
        dsimp only [K]; omega
      have hlo_m : (2 : ℝ) ^ j * L0 ≤ |(r : ℝ) - r0| := (le_div_iff₀ hL0_pos).mp hj_lo
      have hhi_m : |(r : ℝ) - r0| ≤ (2 : ℝ) ^ (j + 1) * L0 := (div_le_iff₀ hL0_pos).mp hj_hi
      rcases le_total r0 (r : ℝ) with hle | hle
      · rw [abs_of_nonneg (by linarith)] at hlo_m hhi_m
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt_K,
          Finset.mem_filter.mpr ⟨hr, by linarith, by linarith⟩⟩
      · rw [abs_of_nonpos (by linarith)] at hlo_m hhi_m
        refine Finset.mem_union_right _ ?_
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt_K,
          Finset.mem_filter.mpr ⟨hr, by linarith, by linarith⟩⟩
  -- Center bound: Sc.card <= 2 * L0 + 2
  have hSc_le : (Sc.card : ℝ) ≤ 2 * L0 + 3 := by
    have hsub : Sc ⊆ Finset.Icc ⌊r0 - L0⌋₊ ⌈r0 + L0⌉₊ := by
      intro r hr
      have hrc := (Finset.mem_filter.mp hr).2
      rw [abs_le] at hrc
      rw [Finset.mem_Icc]
      refine ⟨Nat.floor_le_of_le (by linarith), ?_⟩
      have : (r : ℝ) ≤ (⌈r0 + L0⌉₊ : ℝ) := le_trans (by linarith) (Nat.le_ceil (r0 + L0))
      exact_mod_cast this
    have hfl : r0 - L0 - 1 < (⌊r0 - L0⌋₊ : ℝ) := by
      by_cases h0 : 0 ≤ r0 - L0
      · linarith [Nat.lt_floor_add_one (r0 - L0)]
      · push Not at h0
        have : (⌊r0 - L0⌋₊ : ℝ) = 0 := by rw [Nat.floor_of_nonpos h0.le]; simp
        linarith
    have hcl : (⌈r0 + L0⌉₊ : ℝ) < r0 + L0 + 1 := Nat.ceil_lt_add_one (by linarith [hr0_Icc.1])
    by_cases hle : ⌊r0 - L0⌋₊ ≤ ⌈r0 + L0⌉₊
    · have hc : Sc.card ≤ ⌈r0 + L0⌉₊ - ⌊r0 - L0⌋₊ + 1 := by
        have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
      have hc_r : (Sc.card : ℝ) ≤ (⌈r0 + L0⌉₊ : ℝ) - (⌊r0 - L0⌋₊ : ℝ) + 1 := by
        have h1 : (Sc.card : ℝ) ≤ ((⌈r0 + L0⌉₊ - ⌊r0 - L0⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast hc
        rw [Nat.cast_sub hle] at h1; exact h1
      linarith
    · have : Sc.card = 0 := by
        have h0 : Finset.Icc ⌊r0 - L0⌋₊ ⌈r0 + L0⌉₊ = ∅ := Finset.Icc_eq_empty (by omega)
        rw [h0] at hsub; exact Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
      rw [this, Nat.cast_zero]; linarith
  have hSr_le : ∀ j ∈ Finset.range K,
      ((Sr j).card : ℝ) ≤ (80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) + 3) *
        (1 + 4 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0))) :=
    fun j _ => two_monomial_dyadic_right hR1 hR12 hR2_le hc2 hδ0 hδ1 hL0_pos hr0_Icc hr0_zero hg'_bounds hS j
  have hSl_le : ∀ j ∈ Finset.range K,
      ((Sl j).card : ℝ) ≤ (80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) + 3) *
        (1 + 4 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0))) :=
    fun j _ => two_monomial_dyadic_left hR1 hR12 hR2_le hc2 hδ0 hδ1 hL0_pos hr0_Icc hr0_zero hg'_bounds hS j
  -- Notice: for j >= 0 in range K, 2^j * L0 <= 2^K * L0?
  -- Wait: if L0 > 1, we only needed j with 2^j * L0 <= 2 * R2!
  -- Even better: if Sr j is nonempty, 2^j * L0 <= 2 * R2!
  have hSr_le' : ∀ j ∈ Finset.range K,
      ((Sr j).card : ℝ) ≤ 80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) *
          (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) +
        320 * 10 ^ (9 : ℕ) * δ * ((2 : ℝ) ^ j * L0) *
          (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) +
        3 + 12 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0)) := by
    intro j hj
    by_cases hbig : (2 : ℝ) ^ j * L0 ≤ 2 * R2
    · rw [if_pos hbig, mul_one, mul_one]
      have h1 := hSr_le j hj
      have hrew : (80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) + 3) *
          (1 + 4 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0))) =
          80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) +
          320 * 10 ^ (9 : ℕ) * δ * ((2 : ℝ) ^ j * L0) +
          3 + 12 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0)) := by
        field_simp [hT2_pos.ne', hR1_pos.ne', hL0_pos.ne']; try ring
      linarith
    · push Not at hbig
      have hempty : Sr j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        have hrf := Finset.mem_filter.mp hr
        have hrS := hS r hrf.1
        linarith [hr0_Icc.1, hrS.2.1, hrf.2.1]
      rw [hempty, Finset.card_empty, Nat.cast_zero, if_neg (not_le.mpr hbig)]
      simp; positivity
  have hSl_le' : ∀ j ∈ Finset.range K,
      ((Sl j).card : ℝ) ≤ 80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) *
          (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) +
        320 * 10 ^ (9 : ℕ) * δ * ((2 : ℝ) ^ j * L0) *
          (if (2 : ℝ) ^ j * L0 ≤ 2 * R2 then 1 else 0) +
        3 + 12 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0)) := by
    intro j hj
    by_cases hbig : (2 : ℝ) ^ j * L0 ≤ 2 * R2
    · rw [if_pos hbig, mul_one, mul_one]
      have h1 := hSl_le j hj
      have hrew : (80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) + 3) *
          (1 + 4 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0))) =
          80 * T2 / R1 ^ (2 : ℕ) * ((2 : ℝ) ^ j * L0) ^ (2 : ℕ) +
          320 * 10 ^ (9 : ℕ) * δ * ((2 : ℝ) ^ j * L0) +
          3 + 12 * 10 ^ (9 : ℕ) * δ * R1 ^ (2 : ℕ) / (T2 * ((2 : ℝ) ^ j * L0)) := by
        field_simp [hT2_pos.ne', hR1_pos.ne', hL0_pos.ne']; try ring
      linarith
    · push Not at hbig
      have hempty : Sl j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        have hrf := Finset.mem_filter.mp hr
        have hrS := hS r hrf.1
        linarith [hr0_Icc.2, hrS.1, hrf.2.2]
      rw [hempty, Finset.card_empty, Nat.cast_zero, if_neg (not_le.mpr hbig)]
      simp; positivity
  have hsum_rhs := two_monomial_case2_sum hR1 hR12 hR2_le hT2_pos hδ0 hL0_pos hL0_ge_sq rfl
  -- Put cover bound together
  have hcard_tot : (S.card : ℝ) ≤ (Sc.card : ℝ) +
      ∑ j ∈ Finset.range K, ((Sr j).card : ℝ) + ∑ j ∈ Finset.range K, ((Sl j).card : ℝ) := by
    have h1 : S.card ≤ Sc.card + ((Finset.range K).biUnion Sr).card + ((Finset.range K).biUnion Sl).card := by
      have hc := Finset.card_le_card hcover
      have hu1 := Finset.card_union_le (Sc ∪ (Finset.range K).biUnion Sr) ((Finset.range K).biUnion Sl)
      have hu2 := Finset.card_union_le Sc ((Finset.range K).biUnion Sr)
      omega
    have h2 : ((Finset.range K).biUnion Sr).card ≤ ∑ j ∈ Finset.range K, (Sr j).card :=
      Finset.card_biUnion_le
    have h3 : ((Finset.range K).biUnion Sl).card ≤ ∑ j ∈ Finset.range K, (Sl j).card :=
      Finset.card_biUnion_le
    exact_mod_cast (show S.card ≤ Sc.card + (∑ j ∈ Finset.range K, (Sr j).card) +
      (∑ j ∈ Finset.range K, (Sl j).card) by omega)
  have hsum_r := (Finset.sum_le_sum hSr_le').trans hsum_rhs
  have hsum_l := (Finset.sum_le_sum hSl_le').trans hsum_rhs
  have hL0_le : L0 ≤ 1 + R1 * Real.sqrt (δ / T2) := by
    dsimp only [L0]
    have hnn : 0 ≤ R1 * Real.sqrt (δ / T2) := by positivity
    exact max_le (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log (R2 + 2) := Real.log_nonneg (by linarith)
  have hR2δ_nn : 0 ≤ R2 * δ := by positivity
  have hsq_nn : 0 ≤ R1 * Real.sqrt (δ / T2) := by positivity
  linarith

/-- Stationary-point fractional-part bound for `φ(r) = c1 * r⁻¹ + c2 * r ^ (-9/4)` on `[R1, R2]`. -/
private lemma two_monomial_frac_bound {R1 R2 c1 c2 δ : ℝ} {S : Finset ℕ}
    (hR1 : 1 ≤ R1) (hR12 : R1 ≤ R2) (hR2_le : R2 ≤ 100 * R1)
    (hc2 : 0 < c2) (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 2)
    (hδT2 : δ ≤ c2 * R1 ^ (-(9 : ℝ) / 4))
    (hS : ∀ r ∈ S, R1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ R2 ∧
      ∃ k : ℤ, |c1 * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (k : ℝ)| ≤ δ) :
    (S.card : ℝ) ≤ 10 ^ (13 : ℕ) *
      (max (|c1| / R1) (c2 * R1 ^ (-(9 : ℝ) / 4)) + R2 * δ +
        R1 * Real.sqrt (δ / (c2 * R1 ^ (-(9 : ℝ) / 4))) + Real.log (R2 + 2) + 1) := by
  classical
  set T2 : ℝ := c2 * R1 ^ (-(9 : ℝ) / 4)
  set T : ℝ := max (|c1| / R1) T2
  have hR1_pos : 0 < R1 := by linarith
  have hR2_pos : 0 < R2 := by linarith
  have hT2_pos : 0 < T2 := by dsimp only [T2]; positivity
  have hT_ge_T2 : T2 ≤ T := le_max_right _ _
  have hT_ge_c1 : |c1| / R1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := lt_of_lt_of_le hT2_pos hT_ge_T2
  let φ : ℝ → ℝ := fun t => c1 * t⁻¹ + c2 * t ^ (-(9 : ℝ) / 4)
  let φ' : ℝ → ℝ := fun t => -c1 * t ^ (-(2 : ℝ)) - (9 : ℝ) / 4 * c2 * t ^ (-(13 : ℝ) / 4)
  let g : ℝ → ℝ := fun t => -c1 - (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4)
  let g' : ℝ → ℝ := fun t => (45 : ℝ) / 16 * c2 * t ^ (-(9 : ℝ) / 4)
  have hφ_deriv : ∀ t ∈ Set.Icc (R1 / 2) (2 * R2), HasDerivAt φ (φ' t) t :=
    fun t ht => hasDerivAt_two_monomial c1 c2 t (by linarith [ht.1])
  have hg_deriv : ∀ t ∈ Set.Icc (R1 / 2) (2 * R2), HasDerivAt g (g' t) t :=
    fun t ht => hasDerivAt_g_monomial c1 c2 t (by linarith [ht.1])
  have hg_mono : MonotoneOn g (Set.Icc (R1 / 2) (2 * R2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hxi := interior_subset hx
    rw [(hg_deriv x hxi).deriv]
    have hx_pos : 0 < x := by linarith [hxi.1]
    dsimp only [g']; positivity
  have hvar_all : |φ R2 - φ R1| ≤ 4 * T := by
    have h1 : |c1 * R2⁻¹| ≤ |c1| / R1 := by
      rw [abs_mul, abs_inv, abs_of_pos hR2_pos, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (abs_nonneg c1) hR1_pos hR12
    have h2 : |c1 * R1⁻¹| = |c1| / R1 := by rw [abs_mul, abs_inv, abs_of_pos hR1_pos, div_eq_mul_inv]
    have h3 : c2 * R2 ^ (-(9 : ℝ) / 4) ≤ T2 := by
      dsimp only [T2]
      refine mul_le_mul_of_nonneg_left ?_ hc2.le
      rw [show -(9 : ℝ) / 4 = -((9 : ℝ) / 4) by norm_num, Real.rpow_neg hR2_pos.le, Real.rpow_neg hR1_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hR1_pos _) (Real.rpow_le_rpow hR1_pos.le hR12 (by norm_num))
    have h4 : |φ R2| ≤ 2 * T := by
      dsimp only [φ]
      calc
        |c1 * R2⁻¹ + c2 * R2 ^ (-(9 : ℝ) / 4)| ≤ |c1 * R2⁻¹| + |c2 * R2 ^ (-(9 : ℝ) / 4)| := abs_add_le _ _
        _ = |c1 * R2⁻¹| + c2 * R2 ^ (-(9 : ℝ) / 4) := by rw [abs_of_pos (show 0 < c2 * R2 ^ (-(9 : ℝ) / 4) by positivity)]
        _ ≤ 2 * T := by linarith
    have h5 : |φ R1| ≤ 2 * T := by
      dsimp only [φ]
      calc
        |c1 * R1⁻¹ + c2 * R1 ^ (-(9 : ℝ) / 4)| ≤ |c1 * R1⁻¹| + |c2 * R1 ^ (-(9 : ℝ) / 4)| := abs_add_le _ _
        _ = |c1| / R1 + T2 := by rw [h2, abs_of_pos (show 0 < c2 * R1 ^ (-(9 : ℝ) / 4) by positivity)]
        _ ≤ 2 * T := by linarith
    exact (abs_sub _ _).trans (by linarith)
  have hδT_le_sqrt : R1 * (δ / T2) ≤ R1 * Real.sqrt (δ / T2) := by
    have hle1 : δ / T2 ≤ 1 := (div_le_one hT2_pos).mpr hδT2
    have hsq : δ / T2 ≤ Real.sqrt (δ / T2) := by
      have hnn : 0 ≤ δ / T2 := by positivity
      have h1 : (δ / T2) ^ (2 : ℕ) ≤ δ / T2 := by
        have := mul_le_mul_of_nonneg_left hle1 hnn
        linarith [sq (δ / T2)]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hnn] at h2
    exact mul_le_mul_of_nonneg_left hsq hR1_pos.le
  -- Case split on whether g(r) stays bounded away from 0 on [R1, R2]
  by_cases hcase1a : T2 * R1 / 100000 ≤ g R1
  · -- Case 1a: g(t) >= T * R1 / 300000 everywhere on [R1, R2]
    have hgR1_eq : g R1 = -c1 - (9 : ℝ) / 4 * (T2 * R1) := by
      dsimp only [g, T2]
      have : R1 ^ (-(9 : ℝ) / 4) * R1 = R1 ^ (-(5 : ℝ) / 4) := by
        rw [← Real.rpow_add_one hR1_pos.ne']; norm_num
      linarith [show c2 * R1 ^ (-(9 : ℝ) / 4) * R1 = c2 * R1 ^ (-(5 : ℝ) / 4) by rw [mul_assoc, this]]
    have hT2R1_pos : 0 < T2 * R1 := mul_pos hT2_pos hR1_pos
    have hc1_neg : c1 ≤ 0 := by linarith
    have habsc1 : |c1| = -c1 := abs_of_nonpos hc1_neg
    have hT_le_g : T * R1 / 300000 ≤ g R1 := by
      have h1 : |c1| / R1 * R1 = -c1 := by rw [habsc1, div_mul_cancel₀ _ hR1_pos.ne']
      have h2 : (-c1) / 300000 ≤ g R1 := by linarith
      have h3 : T2 * R1 / 300000 ≤ g R1 := by linarith
      dsimp only [T]
      rcases le_total (|c1| / R1) T2 with hle | hle
      · rw [max_eq_right hle]; exact h3
      · rw [max_eq_left hle]; linarith
    set F0 : ℝ := T / (300000 * 10000 * R1)
    have hF0_pos : 0 < F0 := by positivity
    have hφ'_ge : ∀ t ∈ Set.Icc R1 R2, F0 ≤ φ' t := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [show φ' t = g t / t ^ (2 : ℕ) from deriv_eq_g_div_sq c1 c2 t ht_pos]
      have hgt : g R1 ≤ g t := hg_mono ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1
      have ht2 : t ^ (2 : ℕ) ≤ 10000 * R1 ^ (2 : ℕ) := by
        have := pow_le_pow_left₀ ht_pos.le (ht.2.trans hR2_le) 2
        linarith [show (100 * R1) ^ (2 : ℕ) = 10000 * R1 ^ (2 : ℕ) by ring]
      have hstep : T * R1 / 300000 / (10000 * R1 ^ (2 : ℕ)) ≤ g t / t ^ (2 : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) (pow_pos ht_pos 2)]
        have h1 := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ T * R1 / 300000)
        have h2 := mul_le_mul_of_nonneg_right (hT_le_g.trans hgt) (by positivity : 0 ≤ 10000 * R1 ^ (2 : ℕ))
        linarith
      have hlhs : T * R1 / 300000 / (10000 * R1 ^ (2 : ℕ)) = F0 := by
        dsimp only [F0]; field_simp [hR1_pos.ne']; try ring
      linarith
    have hcrude := crude_frac_bound hF0_pos (by positivity) hδ0 hδ1
      (fun t ht => hφ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Or.inl hφ'_ge) hvar_all hS
    have hR1_le_R2 : R1 * δ ≤ R2 * δ := mul_le_mul_of_nonneg_right hR12 hδ0.le
    have hlog_nn : 0 ≤ Real.log (R2 + 2) := Real.log_nonneg (by linarith)
    have hdivT : δ / F0 = 3000000000 * (R1 * (δ / T)) := by
      dsimp only [F0]; field_simp [hT_pos.ne', hR1_pos.ne']; try ring
    have hT_div : T * (δ / F0) = 3000000000 * (R1 * δ) := by
      rw [hdivT]; field_simp [hT_pos.ne']
    have hdivT2 : R1 * (δ / T) ≤ R1 * (δ / T2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hδ0.le hT2_pos hT_ge_T2) hR1_pos.le
    have hexp : (4 * T + 3) * (1 + 2 * δ / F0) = 4 * T + 3 + 8 * (T * (δ / F0)) + 6 * (δ / F0) := by ring
    rw [hexp, hT_div, hdivT] at hcrude
    have hR1_sqrt_nn : 0 ≤ R1 * Real.sqrt (δ / T2) := by positivity
    have hR2δ_nn : 0 ≤ R2 * δ := by positivity
    linarith [hδT_le_sqrt]
  · by_cases hcase1b : g R2 ≤ -(T2 * R1 / 100000)
    · -- Case 1b: -g(t) >= c * T * R1 everywhere on [R1, R2]
      have hgR2_eq : -g R2 = c1 + (9 : ℝ) / 4 * c2 * R2 ^ (-(5 : ℝ) / 4) := by dsimp only [g]; try ring
      have hterm2_le : (9 : ℝ) / 4 * c2 * R2 ^ (-(5 : ℝ) / 4) ≤ (9 : ℝ) / 4 * (T2 * R1) := by
        have h1 : R2 ^ (-(5 : ℝ) / 4) ≤ R1 ^ (-(5 : ℝ) / 4) := by
          rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by norm_num, Real.rpow_neg hR2_pos.le, Real.rpow_neg hR1_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hR1_pos _) (Real.rpow_le_rpow hR1_pos.le hR12 (by norm_num))
        have h2 : T2 * R1 = c2 * R1 ^ (-(5 : ℝ) / 4) := by
          dsimp only [T2]
          have : R1 ^ (-(9 : ℝ) / 4) * R1 = R1 ^ (-(5 : ℝ) / 4) := by
            rw [← Real.rpow_add_one hR1_pos.ne']; norm_num
          rw [mul_assoc, this]
        rw [h2]
        have := mul_le_mul_of_nonneg_left h1 hc2.le
        linarith
      have hT_le_ng : T * R1 / 300000 ≤ -g R2 := by
        have hng_ge : T2 * R1 / 100000 ≤ -g R2 := by linarith
        have hc1_le : |c1| / 300000 ≤ -g R2 := by
          by_cases hc1_nn : 0 ≤ c1
          · rw [abs_of_nonneg hc1_nn]
            have : 0 ≤ (9 : ℝ) / 4 * c2 * R2 ^ (-(5 : ℝ) / 4) := by positivity
            linarith
          · rw [abs_of_neg (lt_of_not_ge hc1_nn)]
            linarith
        dsimp only [T]
        have hT2R1_pos : 0 < T2 * R1 := mul_pos hT2_pos hR1_pos
        rcases le_total (|c1| / R1) T2 with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]
          rw [div_mul_cancel₀ _ hR1_pos.ne']; exact hc1_le
      set F0 : ℝ := T / (300000 * 10000 * R1)
      have hF0_pos : 0 < F0 := by positivity
      have hφ'_le : ∀ t ∈ Set.Icc R1 R2, φ' t ≤ -F0 := by
        intro t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [show φ' t = g t / t ^ (2 : ℕ) from deriv_eq_g_div_sq c1 c2 t ht_pos]
        have hgt : g t ≤ g R2 := hg_mono ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith, by linarith⟩ ht.2
        have ht2 : t ^ (2 : ℕ) ≤ 10000 * R1 ^ (2 : ℕ) := by
          have := pow_le_pow_left₀ ht_pos.le (ht.2.trans hR2_le) 2
          linarith [show (100 * R1) ^ (2 : ℕ) = 10000 * R1 ^ (2 : ℕ) by ring]
        have hstep : T * R1 / 300000 / (10000 * R1 ^ (2 : ℕ)) ≤ (-g t) / t ^ (2 : ℕ) := by
          rw [div_le_div_iff₀ (by positivity) (pow_pos ht_pos 2)]
          have h1 := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ T * R1 / 300000)
          have h2 := mul_le_mul_of_nonneg_right (by linarith : T * R1 / 300000 ≤ -g t)
            (by positivity : 0 ≤ 10000 * R1 ^ (2 : ℕ))
          linarith
        have hlhs : T * R1 / 300000 / (10000 * R1 ^ (2 : ℕ)) = F0 := by
          dsimp only [F0]; field_simp [hR1_pos.ne']; try ring
        have hneg : (-g t) / t ^ (2 : ℕ) = -(g t / t ^ (2 : ℕ)) := by ring
        linarith
      have hcrude := crude_frac_bound hF0_pos (by positivity) hδ0 hδ1
        (fun t ht => hφ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (Or.inr hφ'_le) hvar_all hS
      have hR1_le_R2 : R1 * δ ≤ R2 * δ := mul_le_mul_of_nonneg_right hR12 hδ0.le
      have hlog_nn : 0 ≤ Real.log (R2 + 2) := Real.log_nonneg (by linarith)
      have hdivT : δ / F0 = 3000000000 * (R1 * (δ / T)) := by
        dsimp only [F0]; field_simp [hT_pos.ne', hR1_pos.ne']; try ring
      have hT_div : T * (δ / F0) = 3000000000 * (R1 * δ) := by
        rw [hdivT]; field_simp [hT_pos.ne']
      have hdivT2 : R1 * (δ / T) ≤ R1 * (δ / T2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hδ0.le hT2_pos hT_ge_T2) hR1_pos.le
      have hexp : (4 * T + 3) * (1 + 2 * δ / F0) = 4 * T + 3 + 8 * (T * (δ / F0)) + 6 * (δ / F0) := by ring
      rw [hexp, hT_div, hdivT] at hcrude
      have hR1_sqrt_nn : 0 ≤ R1 * Real.sqrt (δ / T2) := by positivity
      have hR2δ_nn : 0 ≤ R2 * δ := by positivity
      linarith [hδT_le_sqrt]
    · exact two_monomial_case2 hR1 hR12 hR2_le hc2 hδ0 hδ1 hS hcase1a hcase1b
/-- Approximation of `d ∈ (D, 2*D]` by `u(ρ) - a/2` where `u(ρ) = (m*a^3 / ρ)^(1/4)`. -/
private lemma u_approx_d {m D a d : ℕ} {ρ : ℝ}
    (hm : 1 ≤ m) (hD_pos : 1 ≤ D) (ha_pos : 1 ≤ a)
    (hd_gt : D < d) (hd_le : d ≤ 2 * D) (ha_le : 4 * (a : ℝ) ≤ (D : ℝ))
    (hρ_lo : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)) / 40 ≤ ρ)
    (hρ_hi : ρ ≤ 4 * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)))
    (hΔ_small : 10 / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ≤
      ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)) / 100)
    (hclose : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ρ| ≤
      10 / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5))) :
    let u := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ρ) ^ ((1 : ℝ) / 4)
    |(d : ℝ) + (a : ℝ) / 2 - u| ≤
      28000 * (D : ℝ) / (((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)) *
        ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5))) +
      (a : ℝ) ^ (2 : ℕ) / (4 * (D : ℝ)) := by
  intro u
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set Δ : ℝ := (D : ℝ) / H
  set R0 : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)
  set val : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  have hR0_pos : 0 < R0 := by dsimp only [R0]; positivity
  have hρ_pos : 0 < ρ := by linarith
  have hval_ge : R0 / 70 ≤ val := by
    have h1 := (abs_le.mp hclose).1
    linarith
  have hval_pos : 0 < val := by linarith
  have hu4 : u ^ (4 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ρ := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hu_nn : 0 ≤ u := Real.rpow_nonneg (by positivity) _
  have hdd_eq : ((d : ℝ) * ((d : ℝ) + (a : ℝ))) ^ (2 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / val := by
    dsimp only [val]
    have hda_pos : 0 < (d : ℝ) * ((d : ℝ) + (a : ℝ)) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      positivity
    rw [mul_pow]
    field_simp [hda_pos.ne', hm_pos.ne', ha_rpos.ne']
  have hdiff4 : |((d : ℝ) * ((d : ℝ) + (a : ℝ))) ^ (2 : ℕ) - u ^ (4 : ℕ)| ≤
      28000 * (D : ℝ) ^ (4 : ℕ) / (R0 * Δ) := by
    rw [hdd_eq, hu4]
    have hrew : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / val - (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ρ =
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (ρ - val) / (val * ρ) := by
      field_simp [hval_pos.ne', hρ_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (m : ℝ) * (a : ℝ) ^ (3 : ℕ)),
      abs_of_pos (mul_pos hval_pos hρ_pos), abs_sub_comm]
    have hma3 : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) = R0 * (D : ℝ) ^ (4 : ℕ) := by
      dsimp only [R0]; field_simp [hD_rpos.ne']
    have hnum : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) * |val - ρ| ≤ R0 * (D : ℝ) ^ (4 : ℕ) * (10 / Δ) := by
      rw [hma3]; exact mul_le_mul_of_nonneg_left hclose (by positivity)
    have hden : R0 * R0 / 2800 ≤ val * ρ := by nlinarith
    have hstep : R0 * (D : ℝ) ^ (4 : ℕ) * (10 / Δ) / (R0 * R0 / 2800) =
        28000 * (D : ℝ) ^ (4 : ℕ) / (R0 * Δ) := by
      field_simp [hR0_pos.ne', hΔ_pos.ne']; try ring
    have hdiv := (div_le_div_of_nonneg_right hnum (mul_pos hval_pos hρ_pos).le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    linarith
  have hd_ge : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt.le
  have hdd_ge : (D : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) * ((d : ℝ) + (a : ℝ)) := by nlinarith
  have hdiff2 : |(d : ℝ) * ((d : ℝ) + (a : ℝ)) - u ^ (2 : ℕ)| ≤
      28000 * (D : ℝ) ^ (2 : ℕ) / (R0 * Δ) := by
    have hfac : ((d : ℝ) * ((d : ℝ) + (a : ℝ))) ^ (2 : ℕ) - u ^ (4 : ℕ) =
        ((d : ℝ) * ((d : ℝ) + (a : ℝ)) - u ^ (2 : ℕ)) * ((d : ℝ) * ((d : ℝ) + (a : ℝ)) + u ^ (2 : ℕ)) := by
      ring
    rw [hfac, abs_mul] at hdiff4
    have hsum_ge : (D : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) * ((d : ℝ) + (a : ℝ)) + u ^ (2 : ℕ) := by
      nlinarith [sq_nonneg u]
    rw [abs_of_pos (by linarith [pow_pos hD_rpos 2] : 0 < (d : ℝ) * ((d : ℝ) + (a : ℝ)) + u ^ (2 : ℕ))] at hdiff4
    have h1 : |(d : ℝ) * ((d : ℝ) + (a : ℝ)) - u ^ (2 : ℕ)| * (D : ℝ) ^ (2 : ℕ) ≤
        28000 * (D : ℝ) ^ (4 : ℕ) / (R0 * Δ) :=
      (mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)).trans hdiff4
    rw [le_div_iff₀ (mul_pos hR0_pos hΔ_pos)]
    rw [le_div_iff₀ (mul_pos hR0_pos hΔ_pos)] at h1
    nlinarith [pow_pos hD_rpos 2]
  have hdiff_sq : |((d : ℝ) + (a : ℝ) / 2) ^ (2 : ℕ) - u ^ (2 : ℕ)| ≤
      28000 * (D : ℝ) ^ (2 : ℕ) / (R0 * Δ) + (a : ℝ) ^ (2 : ℕ) / 4 := by
    have hrew : ((d : ℝ) + (a : ℝ) / 2) ^ (2 : ℕ) - u ^ (2 : ℕ) =
        ((d : ℝ) * ((d : ℝ) + (a : ℝ)) - u ^ (2 : ℕ)) + (a : ℝ) ^ (2 : ℕ) / 4 := by ring
    rw [hrew]
    calc
      |((d : ℝ) * ((d : ℝ) + (a : ℝ)) - u ^ (2 : ℕ)) + (a : ℝ) ^ (2 : ℕ) / 4|
          ≤ |(d : ℝ) * ((d : ℝ) + (a : ℝ)) - u ^ (2 : ℕ)| + |(a : ℝ) ^ (2 : ℕ) / 4| := abs_add_le _ _
      _ = |(d : ℝ) * ((d : ℝ) + (a : ℝ)) - u ^ (2 : ℕ)| + (a : ℝ) ^ (2 : ℕ) / 4 := by
            rw [abs_of_nonneg (show 0 ≤ (a : ℝ) ^ (2 : ℕ) / 4 by positivity)]
      _ ≤ 28000 * (D : ℝ) ^ (2 : ℕ) / (R0 * Δ) + (a : ℝ) ^ (2 : ℕ) / 4 := by linarith
  have hfac1 : ((d : ℝ) + (a : ℝ) / 2) ^ (2 : ℕ) - u ^ (2 : ℕ) =
      ((d : ℝ) + (a : ℝ) / 2 - u) * ((d : ℝ) + (a : ℝ) / 2 + u) := by ring
  rw [hfac1, abs_mul, abs_of_pos (by linarith : 0 < (d : ℝ) + (a : ℝ) / 2 + u)] at hdiff_sq
  have h1 : |(d : ℝ) + (a : ℝ) / 2 - u| * (D : ℝ) ≤
      28000 * (D : ℝ) ^ (2 : ℕ) / (R0 * Δ) + (a : ℝ) ^ (2 : ℕ) / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hdiff_sq
  have hdiv := div_le_div_of_nonneg_right h1 hD_rpos.le
  rw [mul_div_cancel_right₀ _ hD_rpos.ne'] at hdiv
  have hrhs : (28000 * (D : ℝ) ^ (2 : ℕ) / (R0 * Δ) + (a : ℝ) ^ (2 : ℕ) / 4) / (D : ℝ) =
      28000 * (D : ℝ) / (R0 * Δ) + (a : ℝ) ^ (2 : ℕ) / (4 * (D : ℝ)) := by
    field_simp [hD_rpos.ne', hR0_pos.ne', hΔ_pos.ne']
  linarith

/-- Approximation of `(u(r + l1) - u(r)) / l1` by `u'(r) = -u(r) / (4*r)`. -/
private lemma u_secant_approx {C r l1 : ℝ} (hC : 0 < C) (hr : 0 < r) (hl1 : 0 < l1) :
    |(C * (r + l1) ^ (-(1 : ℝ) / 4) - C * r ^ (-(1 : ℝ) / 4)) / l1 -
      (-(1 : ℝ) / 4 * C * r ^ (-(5 : ℝ) / 4))| ≤
      (5 : ℝ) / 16 * l1 * C * r ^ (-(9 : ℝ) / 4) := by
  let u : ℝ → ℝ := fun t => C * t ^ (-(1 : ℝ) / 4)
  let u' : ℝ → ℝ := fun t => -(1 : ℝ) / 4 * C * t ^ (-(5 : ℝ) / 4)
  let u'' : ℝ → ℝ := fun t => (5 : ℝ) / 16 * C * t ^ (-(9 : ℝ) / 4)
  have hu1 : ∀ t ∈ Set.Icc r (r + l1), HasDerivAt u (u' t) t := by
    intro t ht
    have h := (Real.hasDerivAt_rpow_const (x := t) (p := -(1 : ℝ) / 4) (Or.inl (by linarith [ht.1]))).const_mul C
    exact h.congr_deriv (by dsimp only [u']; rw [show -(1 : ℝ) / 4 - 1 = -(5 : ℝ) / 4 by norm_num]; ring)
  have hu2 : ∀ t ∈ Set.Icc r (r + l1), HasDerivAt u' (u'' t) t := by
    intro t ht
    have h := (Real.hasDerivAt_rpow_const (x := t) (p := -(5 : ℝ) / 4) (Or.inl (by linarith [ht.1]))).const_mul (-(1 : ℝ) / 4 * C)
    exact h.congr_deriv (by dsimp only [u'']; rw [show -(5 : ℝ) / 4 - 1 = -(9 : ℝ) / 4 by norm_num]; ring)
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope u u' (by linarith : r < r + l1)
    (fun t ht => (hu1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => hu1 t ⟨ht.1.le, ht.2.le⟩)
  rw [show r + l1 - r = l1 by ring] at hslope1
  rw [← hslope1]
  obtain ⟨ζ, hζ, hslope2⟩ := exists_hasDerivAt_eq_slope u' u'' hξ.1
    (fun t ht => (hu2 t ⟨ht.1, ht.2.trans hξ.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht => hu2 t ⟨ht.1.le, ht.2.le.trans hξ.2.le⟩)
  have hdiff : u' ξ - u' r = u'' ζ * (ξ - r) := by
    rw [hslope2, div_mul_cancel₀ _ (sub_ne_zero.mpr hξ.1.ne')]
  have hu''_pos : 0 < u'' ζ := by
    dsimp only [u'']
    have hζ_pos : 0 < ζ := by linarith [hζ.1]
    exact mul_pos (mul_pos (by norm_num) hC) (Real.rpow_pos_of_pos hζ_pos _)
  rw [hdiff, abs_mul, abs_of_pos hu''_pos, abs_of_pos (by linarith [hξ.1] : 0 < ξ - r)]
  have hζ_ge : r ≤ ζ := hζ.1.le
  have hpow : ζ ^ (-(9 : ℝ) / 4) ≤ r ^ (-(9 : ℝ) / 4) := by
    rw [show -(9 : ℝ) / 4 = -((9 : ℝ) / 4) by norm_num, Real.rpow_neg (by linarith), Real.rpow_neg hr.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hr _) (Real.rpow_le_rpow hr.le hζ_ge (by norm_num))
  have hu2_le : u'' ζ ≤ (5 : ℝ) / 16 * C * r ^ (-(9 : ℝ) / 4) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  have hmul := mul_le_mul hu2_le (by linarith [hξ.2] : ξ - r ≤ l1) (by linarith [hξ.1]) (by positivity)
  linarith

/-- Polynomial bound helper for `Fab_remainder_bound`. -/
private lemma Fab_poly_bound {d a b : ℝ} (hd : 0 < d) (ha : |a| ≤ d / 4) (hb : |b| ≤ d / 4) :
    |10 * (2 * a ^ 2 + 3 * a * b + 2 * b ^ 2) * d ^ 5 +
     10 * (a + b) * (5 * a ^ 2 + 9 * a * b + 5 * b ^ 2) * d ^ 4 +
     (42 * a ^ 4 + 205 * a ^ 3 * b + 320 * a ^ 2 * b ^ 2 + 205 * a * b ^ 3 + 42 * b ^ 4) * d ^ 3 +
     12 * (a + b) ^ 3 * (a ^ 2 + 7 * a * b + b ^ 2) * d ^ 2 +
     6 * a * b * (a + b) ^ 2 * (4 * a ^ 2 + 11 * a * b + 4 * b ^ 2) * d +
     12 * a ^ 2 * b ^ 2 * (a + b) ^ 3| ≤ 230 * (|a| + |b|) ^ (2 : ℕ) * d ^ (5 : ℕ) := by
  set s := |a| + |b|
  have hs_nn : 0 ≤ s := by positivity
  have hs_le : s ≤ d / 2 := by linarith
  have ha_le_s : |a| ≤ s := le_add_of_nonneg_right (abs_nonneg b)
  have hb_le_s : |b| ≤ s := le_add_of_nonneg_left (abs_nonneg a)
  have hab_le_s : |a + b| ≤ s := abs_add_le a b
  have hs_sq : s ^ 2 = |a| ^ 2 + 2 * |a| * |b| + |b| ^ 2 := by dsimp only [s]; ring
  have hab_nn : 0 ≤ |a| * |b| := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  have hq1 : |2 * a ^ 2 + 3 * a * b + 2 * b ^ 2| ≤ 2 * s ^ 2 := by
    have h1 : |2 * a ^ 2 + 3 * a * b + 2 * b ^ 2| ≤ 2 * |a| ^ 2 + 3 * |a| * |b| + 2 * |b| ^ 2 := by
      have ha1 := abs_add_le (2 * a ^ 2 + 3 * a * b) (2 * b ^ 2)
      have ha2 := abs_add_le (2 * a ^ 2) (3 * a * b)
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ha1 ha2
      linarith
    linarith
  have hq2 : |5 * a ^ 2 + 9 * a * b + 5 * b ^ 2| ≤ 5 * s ^ 2 := by
    have h1 : |5 * a ^ 2 + 9 * a * b + 5 * b ^ 2| ≤ 5 * |a| ^ 2 + 9 * |a| * |b| + 5 * |b| ^ 2 := by
      have ha1 := abs_add_le (5 * a ^ 2 + 9 * a * b) (5 * b ^ 2)
      have ha2 := abs_add_le (5 * a ^ 2) (9 * a * b)
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos (by norm_num : (0 : ℝ) < 9)] at ha1 ha2
      linarith
    linarith
  have hq3 : |42 * a ^ 4 + 205 * a ^ 3 * b + 320 * a ^ 2 * b ^ 2 + 205 * a * b ^ 3 + 42 * b ^ 4| ≤
      60 * s ^ 4 := by
    have h1 : |42 * a ^ 4 + 205 * a ^ 3 * b + 320 * a ^ 2 * b ^ 2 + 205 * a * b ^ 3 + 42 * b ^ 4| ≤
        42 * |a| ^ 4 + 205 * |a| ^ 3 * |b| + 320 * |a| ^ 2 * |b| ^ 2 + 205 * |a| * |b| ^ 3 + 42 * |b| ^ 4 := by
      have ha1 := abs_add_le (42 * a ^ 4 + 205 * a ^ 3 * b + 320 * a ^ 2 * b ^ 2 + 205 * a * b ^ 3) (42 * b ^ 4)
      have ha2 := abs_add_le (42 * a ^ 4 + 205 * a ^ 3 * b + 320 * a ^ 2 * b ^ 2) (205 * a * b ^ 3)
      have ha3 := abs_add_le (42 * a ^ 4 + 205 * a ^ 3 * b) (320 * a ^ 2 * b ^ 2)
      have ha4 := abs_add_le (42 * a ^ 4) (205 * a ^ 3 * b)
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 42),
        abs_of_pos (by norm_num : (0 : ℝ) < 205), abs_of_pos (by norm_num : (0 : ℝ) < 320)] at ha1 ha2 ha3 ha4
      linarith
    have h2 : 42 * |a| ^ 4 + 205 * |a| ^ 3 * |b| + 320 * |a| ^ 2 * |b| ^ 2 + 205 * |a| * |b| ^ 3 + 42 * |b| ^ 4 ≤
        60 * s ^ 4 := by
      have hdiff : 60 * s ^ 4 - (42 * |a| ^ 4 + 205 * |a| ^ 3 * |b| + 320 * |a| ^ 2 * |b| ^ 2 + 205 * |a| * |b| ^ 3 + 42 * |b| ^ 4) =
          18 * |a| ^ 4 + 35 * |a| ^ 3 * |b| + 40 * |a| ^ 2 * |b| ^ 2 + 35 * |a| * |b| ^ 3 + 18 * |b| ^ 4 := by
        dsimp only [s]; try ring
      have hnn : 0 ≤ 18 * |a| ^ 4 + 35 * |a| ^ 3 * |b| + 40 * |a| ^ 2 * |b| ^ 2 + 35 * |a| * |b| ^ 3 + 18 * |b| ^ 4 := by
        positivity
      linarith
    exact h1.trans h2
  have hq4 : |a ^ 2 + 7 * a * b + b ^ 2| ≤ 4 * s ^ 2 := by
    have h1 : |a ^ 2 + 7 * a * b + b ^ 2| ≤ |a| ^ 2 + 7 * |a| * |b| + |b| ^ 2 := by
      have ha1 := abs_add_le (a ^ 2 + 7 * a * b) (b ^ 2)
      have ha2 := abs_add_le (a ^ 2) (7 * a * b)
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 7)] at ha1 ha2
      linarith
    linarith [sq_nonneg |a|, sq_nonneg |b|]
  have hq5 : |4 * a ^ 2 + 11 * a * b + 4 * b ^ 2| ≤ 6 * s ^ 2 := by
    have h1 : |4 * a ^ 2 + 11 * a * b + 4 * b ^ 2| ≤ 4 * |a| ^ 2 + 11 * |a| * |b| + 4 * |b| ^ 2 := by
      have ha1 := abs_add_le (4 * a ^ 2 + 11 * a * b) (4 * b ^ 2)
      have ha2 := abs_add_le (4 * a ^ 2) (11 * a * b)
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 11)] at ha1 ha2
      linarith
    linarith [sq_nonneg |a|, sq_nonneg |b|]
  have ht1 : |10 * (2 * a ^ 2 + 3 * a * b + 2 * b ^ 2) * d ^ 5| ≤ 20 * s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_pos (pow_pos hd 5)]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 (by norm_num : (0 : ℝ) ≤ 10)) (pow_pos hd 5).le
    linarith
  have ht2 : |10 * (a + b) * (5 * a ^ 2 + 9 * a * b + 5 * b ^ 2) * d ^ 4| ≤ 25 * s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_pos (pow_pos hd 4)]
    have h1 := mul_le_mul hab_le_s hq2 (abs_nonneg _) hs_nn
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_le (by positivity : 0 ≤ 5 * s ^ 2)) (pow_pos hd 4).le
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10)) (pow_pos hd 4).le
    linarith [show 10 * (d / 2 * (5 * s ^ 2) * d ^ 4) = 25 * s ^ 2 * d ^ 5 by ring]
  have ht3 : |(42 * a ^ 4 + 205 * a ^ 3 * b + 320 * a ^ 2 * b ^ 2 + 205 * a * b ^ 3 + 42 * b ^ 4) * d ^ 3| ≤
      15 * s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_of_pos (pow_pos hd 3)]
    have hs2 : s ^ 2 ≤ d ^ 2 / 4 := by
      have := pow_le_pow_left₀ hs_nn hs_le 2; linarith [show (d / 2) ^ 2 = d ^ 2 / 4 by ring]
    have h1 := mul_le_mul_of_nonneg_right hq3 (pow_pos hd 3).le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 60 * s ^ 2)) (pow_pos hd 3).le
    linarith [show 60 * s ^ 4 * d ^ 3 = 60 * s ^ 2 * s ^ 2 * d ^ 3 by ring,
      show 60 * s ^ 2 * (d ^ 2 / 4) * d ^ 3 = 15 * s ^ 2 * d ^ 5 by ring]
  have ht4 : |12 * (a + b) ^ 3 * (a ^ 2 + 7 * a * b + b ^ 2) * d ^ 2| ≤ 6 * s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos (pow_pos hd 2)]
    have h1 : |a + b| ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hab_le_s 3
    have h2 := mul_le_mul h1 hq4 (abs_nonneg _) (by positivity)
    have hs3 : s ^ 3 ≤ d ^ 3 / 8 := by
      have := pow_le_pow_left₀ hs_nn hs_le 3; linarith [show (d / 2) ^ 3 = d ^ 3 / 8 by ring]
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 12)) (pow_pos hd 2).le
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs3 (by positivity : 0 ≤ 48 * s ^ 2)) (pow_pos hd 2).le
    linarith [show 12 * (s ^ 3 * (4 * s ^ 2)) * d ^ 2 = s ^ 3 * (48 * s ^ 2) * d ^ 2 by ring,
      show d ^ 3 / 8 * (48 * s ^ 2) * d ^ 2 = 6 * s ^ 2 * d ^ 5 by ring]
  have ht5 : |6 * a * b * (a + b) ^ 2 * (4 * a ^ 2 + 11 * a * b + 4 * b ^ 2) * d| ≤ 3 * s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hd]
    have h1 : |a| * |b| ≤ s ^ 2 := mul_le_mul ha_le_s hb_le_s (abs_nonneg b) hs_nn |> fun h => by linarith [sq s]
    have h2 : |a + b| ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab_le_s 2
    have h3 : |a| * |b| * |a + b| ^ 2 ≤ s ^ 4 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have h4 := mul_le_mul h3 hq5 (abs_nonneg _) (by positivity)
    have hs4 : s ^ 4 ≤ d ^ 4 / 16 := by
      have := pow_le_pow_left₀ hs_nn hs_le 4; linarith [show (d / 2) ^ 4 = d ^ 4 / 16 by ring]
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 6)) hd.le
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs4 (by positivity : 0 ≤ 36 * s ^ 2)) hd.le
    have hnn : 0 ≤ s ^ 2 * d ^ 5 := by positivity
    linarith [show 6 * (s ^ 4 * (6 * s ^ 2)) * d = s ^ 4 * (36 * s ^ 2) * d by ring,
      show d ^ 4 / 16 * (36 * s ^ 2) * d = (9 / 4) * (s ^ 2 * d ^ 5) by ring]
  have ht6 : |12 * a ^ 2 * b ^ 2 * (a + b) ^ 3| ≤ s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    have h1 : |a| ^ 2 * |b| ^ 2 ≤ s ^ 4 := by
      have ha2 : |a| ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha_le_s 2
      have hb2 : |b| ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb_le_s 2
      have := mul_le_mul ha2 hb2 (sq_nonneg _) (sq_nonneg _); linarith
    have h2 : |a + b| ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hab_le_s 3
    have h3 : |a| ^ 2 * |b| ^ 2 * |a + b| ^ 3 ≤ s ^ 7 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have hs5 : s ^ 5 ≤ d ^ 5 / 32 := by
      have := pow_le_pow_left₀ hs_nn hs_le 5; linarith [show (d / 2) ^ 5 = d ^ 5 / 32 by ring]
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 12)
    have h5 := mul_le_mul_of_nonneg_left hs5 (by positivity : 0 ≤ 12 * s ^ 2)
    have hnn : 0 ≤ s ^ 2 * d ^ 5 := by positivity
    linarith [show 12 * s ^ 7 = 12 * s ^ 2 * s ^ 5 by ring,
      show 12 * s ^ 2 * (d ^ 5 / 32) = (3 / 8) * (s ^ 2 * d ^ 5) by ring]
  set P1 := 10 * (2 * a ^ 2 + 3 * a * b + 2 * b ^ 2) * d ^ 5
  set P2 := 10 * (a + b) * (5 * a ^ 2 + 9 * a * b + 5 * b ^ 2) * d ^ 4
  set P3 := (42 * a ^ 4 + 205 * a ^ 3 * b + 320 * a ^ 2 * b ^ 2 + 205 * a * b ^ 3 + 42 * b ^ 4) * d ^ 3
  set P4 := 12 * (a + b) ^ 3 * (a ^ 2 + 7 * a * b + b ^ 2) * d ^ 2
  set P5 := 6 * a * b * (a + b) ^ 2 * (4 * a ^ 2 + 11 * a * b + 4 * b ^ 2) * d
  set P6 := 12 * a ^ 2 * b ^ 2 * (a + b) ^ 3
  have ha1 := abs_add_le (P1 + P2 + P3 + P4 + P5) P6
  have ha2 := abs_add_le (P1 + P2 + P3 + P4) P5
  have ha3 := abs_add_le (P1 + P2 + P3) P4
  have ha4 := abs_add_le (P1 + P2) P3
  have ha5 := abs_add_le P1 P2
  have hnn : 0 ≤ s ^ 2 * d ^ 5 := by positivity
  linarith

/-- Exact rational remainder bound for `F_{a, b}(d) - (6*m*a*b/d^4 - 12*m*a*b*(a+b)/d^5)`. -/
private lemma Fab_remainder_bound {m d a b : ℝ}
    (hm : 0 < m) (hd : 0 < d) (ha : |a| ≤ d / 4) (hb : |b| ≤ d / 4) :
    |((m / d ^ 2 - m / (d + a) ^ 2) - (m / (d + b) ^ 2 - m / (d + a + b) ^ 2)) -
      (6 * m * a * b / d ^ 4 - 12 * m * a * b * (a + b) / d ^ 5)| ≤
      15000 * m * |a| * |b| * (|a| + |b|) ^ (2 : ℕ) / d ^ (6 : ℕ) := by
  have hda : d / 2 ≤ d + a := by linarith [(abs_le.mp ha).1]
  have hdb : d / 2 ≤ d + b := by linarith [(abs_le.mp hb).1]
  have hdab : d / 2 ≤ d + a + b := by linarith [(abs_le.mp ha).1, (abs_le.mp hb).1]
  have hda_pos : 0 < d + a := by linarith
  have hdb_pos : 0 < d + b := by linarith
  have hdab_pos : 0 < d + a + b := by linarith
  have hid : ((m / d ^ 2 - m / (d + a) ^ 2) - (m / (d + b) ^ 2 - m / (d + a + b) ^ 2)) -
      (6 * m * a * b / d ^ 4 - 12 * m * a * b * (a + b) / d ^ 5) =
      m * a * b *
        (10 * (2 * a ^ 2 + 3 * a * b + 2 * b ^ 2) * d ^ 5 +
         10 * (a + b) * (5 * a ^ 2 + 9 * a * b + 5 * b ^ 2) * d ^ 4 +
         (42 * a ^ 4 + 205 * a ^ 3 * b + 320 * a ^ 2 * b ^ 2 + 205 * a * b ^ 3 + 42 * b ^ 4) * d ^ 3 +
         12 * (a + b) ^ 3 * (a ^ 2 + 7 * a * b + b ^ 2) * d ^ 2 +
         6 * a * b * (a + b) ^ 2 * (4 * a ^ 2 + 11 * a * b + 4 * b ^ 2) * d +
         12 * a ^ 2 * b ^ 2 * (a + b) ^ 3) /
        (d ^ 5 * (d + a) ^ 2 * (d + b) ^ 2 * (d + a + b) ^ 2) := by
    field_simp [hd.ne', hda_pos.ne', hdb_pos.ne', hdab_pos.ne']
    ring
  rw [hid, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hm,
    abs_of_pos (by positivity : 0 < d ^ 5 * (d + a) ^ 2 * (d + b) ^ 2 * (d + a + b) ^ 2)]
  set s := |a| + |b|
  have hs_nn : 0 ≤ s := by positivity
  have hs_le : s ≤ d / 2 := by linarith
  have ha_le_s : |a| ≤ s := le_add_of_nonneg_right (abs_nonneg b)
  have hb_le_s : |b| ≤ s := le_add_of_nonneg_left (abs_nonneg a)
  have hab_le_s : |a + b| ≤ s := abs_add_le a b
  have hs_sq : s ^ 2 = |a| ^ 2 + 2 * |a| * |b| + |b| ^ 2 := by dsimp only [s]; try ring
  have hab_nn : 0 ≤ |a| * |b| := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  have hpoly_le := Fab_poly_bound hd ha hb
  change _ ≤ 230 * s ^ (2 : ℕ) * d ^ (5 : ℕ) at hpoly_le
  have hden_ge : d ^ (11 : ℕ) / 64 ≤ d ^ 5 * (d + a) ^ 2 * (d + b) ^ 2 * (d + a + b) ^ 2 := by
    have h1 : d ^ 2 / 4 ≤ (d + a) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hda 2; linarith [show (d / 2) ^ 2 = d ^ 2 / 4 by ring]
    have h2 : d ^ 2 / 4 ≤ (d + b) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hdb 2; linarith [show (d / 2) ^ 2 = d ^ 2 / 4 by ring]
    have h3 : d ^ 2 / 4 ≤ (d + a + b) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hdab 2; linarith [show (d / 2) ^ 2 = d ^ 2 / 4 by ring]
    have h12 : d ^ 4 / 16 ≤ (d + a) ^ 2 * (d + b) ^ 2 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith [show d ^ 2 / 4 * (d ^ 2 / 4) = d ^ 4 / 16 by ring]
    have h123 : d ^ 6 / 64 ≤ (d + a) ^ 2 * (d + b) ^ 2 * (d + a + b) ^ 2 := by
      have := mul_le_mul h12 h3 (by positivity) (by positivity)
      linarith [show d ^ 4 / 16 * (d ^ 2 / 4) = d ^ 6 / 64 by ring]
    have := mul_le_mul_of_nonneg_left h123 (pow_pos hd 5).le
    linarith [show d ^ 5 * (d ^ 6 / 64) = d ^ 11 / 64 by ring]
  have hnum_le := mul_le_mul_of_nonneg_left hpoly_le (by positivity : 0 ≤ m * |a| * |b|)
  have hdiv := (div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ d ^ 5 * (d + a) ^ 2 * (d + b) ^ 2 * (d + a + b) ^ 2)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
  have hrhs : m * |a| * |b| * (230 * s ^ 2 * d ^ 5) / (d ^ 11 / 64) =
      14720 * m * |a| * |b| * s ^ 2 / d ^ 6 := by
    field_simp [hd.ne']; try ring
  have hnn : 0 ≤ m * |a| * |b| * s ^ 2 / d ^ 6 := by positivity
  have h14 : 14720 * m * |a| * |b| * s ^ 2 / d ^ 6 = 14720 * (m * |a| * |b| * s ^ 2 / d ^ 6) := by ring
  have h15 : 15000 * m * |a| * |b| * s ^ 2 / d ^ 6 = 15000 * (m * |a| * |b| * s ^ 2 / d ^ 6) := by ring
  linarith

/-- Helper: if `m` is large and `(m, D, a, l1, l2)` are valid, `hit_approx` for any `d > D`. -/
private lemma hit_approx_H1 {m D d : ℕ} (hD_pos : 1 ≤ D) (hd_gt : D < d)
    (hhit : ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊) :
    ∃ q : ℕ, 0 ≤ (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ∧
      (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) / (D : ℝ) ^ (2 : ℕ) :=
  OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1.hit_approx hD_pos hd_gt hhit

/-- Shared scale inequalities for H1 (with `H, U, Δ, Ω, R0` explicit). -/
private lemma h1_scale_bounds {m D a : ℕ} {H U Δ Ω R0 : ℝ}
    (hm : 100 ≤ m) (hD_pos : 1 ≤ D) (ha_pos : 1 ≤ a)
    (hH_def : H = (m : ℝ) ^ ((1 : ℝ) / 5))
    (_hU_def : U = (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hΔ_def : Δ = (D : ℝ) / H)
    (hΩ_def : Ω = (a : ℝ) / Δ)
    (hR0_def : R0 = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ))
    (hU_ge1000 : 1000 ≤ U)
    (hΔ_lo : (m : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ Δ)
    (hΔ_hi : Δ ≤ (m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ))
    (ha_lo : Δ / U ^ ((3 : ℝ) / 4) ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ Δ * U)
    (hsmall1 : 10 ^ (10 : ℕ) * U ^ (40 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / 200))
    (hsmall2 : 10 ^ (10 : ℕ) * U ^ (50 : ℕ) ≤ (Real.log (m : ℝ)) ^ (260 : ℕ)) :
    U ^ (-(3 : ℝ) / 4) ≤ Ω ∧
    Ω ≤ U ∧
    1 / Ω ≤ U ∧
    (D : ℝ) = H * Δ ∧
    (a : ℝ) = Δ * Ω ∧
    (m : ℝ) = H ^ (5 : ℕ) ∧
    R0 = H * Ω ^ (3 : ℕ) / Δ ∧
    Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ 1 ∧
    10 ^ (9 : ℕ) * U ^ (40 : ℕ) ≤ Real.sqrt Δ ∧
    10 ^ (18 : ℕ) * U ^ (80 : ℕ) ≤ Δ ∧
    Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ H ∧
    10 ^ (10 : ℕ) * U ^ (40 : ℕ) ≤ R0 ∧
    4 * (a : ℝ) ≤ (D : ℝ) ∧
    10 / Δ ≤ R0 / 100 := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hH_pos : 0 < H := by rw [hH_def]; exact Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := by linarith
  have hU_ge1 : 1 ≤ U := by linarith
  have hΔ_pos : 0 < Δ := by rw [hΔ_def]; exact div_pos hD_rpos hH_pos
  have hΩ_pos : 0 < Ω := by rw [hΩ_def]; exact div_pos ha_rpos hΔ_pos
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hm200_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 200) := Real.rpow_pos_of_pos hm_pos _
  have hm100_eq : (m : ℝ) ^ ((1 : ℝ) / 100) = ((m : ℝ) ^ ((1 : ℝ) / 200)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
  have hΩ_lo : U ^ (-(3 : ℝ) / 4) ≤ Ω := by
    rw [hΩ_def, le_div_iff₀ hΔ_pos, show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by norm_num,
      Real.rpow_neg hU_pos.le, inv_mul_eq_div]
    exact ha_lo
  have hΩ_hi : Ω ≤ U := by rw [hΩ_def, div_le_iff₀ hΔ_pos]; linarith
  have hΩ_inv : 1 / Ω ≤ U := by
    rw [div_le_iff₀ hΩ_pos]
    have h1 : U ^ (-(3 : ℝ) / 4) * U = U ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add_one hU_pos.ne']; norm_num
    have h2 : 1 ≤ U ^ ((1 : ℝ) / 4) := Real.one_le_rpow hU_ge1 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right hΩ_lo hU_pos.le
    linarith
  have hD_eq : (D : ℝ) = H * Δ := by rw [hΔ_def]; field_simp [hH_pos.ne']
  have ha_eq : (a : ℝ) = Δ * Ω := by rw [hΩ_def]; field_simp [hΔ_pos.ne']
  have hm_eq : (m : ℝ) = H ^ (5 : ℕ) := by
    rw [hH_def, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
  have hR0_eq : R0 = H * Ω ^ (3 : ℕ) / Δ := by
    rw [hR0_def, hm_eq, hD_eq, ha_eq, mul_pow, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
  have hΔ2H : Δ ^ (2 : ℕ) / H ≤ 1 / (Real.log (m : ℝ)) ^ (260 : ℕ) := by
    have h1 := pow_le_pow_left₀ hΔ_pos.le hΔ_hi 2
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ)) ^ (2 : ℕ) =
        H / (Real.log (m : ℝ)) ^ (260 : ℕ) := by
      rw [div_pow, ← pow_mul]
      have : ((m : ℝ) ^ ((1 : ℝ) / 10)) ^ (2 : ℕ) = H := by
        rw [hH_def, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      rw [this]
    rw [h2] at h1
    have h3 := div_le_div_of_nonneg_right h1 hH_pos.le
    rwa [div_div, mul_comm, ← div_div, div_self hH_pos.ne'] at h3
  have hΔ2H_U : Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hΔ2H (by positivity : 0 ≤ 10 ^ (10 : ℕ) * U ^ (50 : ℕ))
    have h2 : 1 / (Real.log (m : ℝ)) ^ (260 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (pow_pos hlog_pos 260)]
      exact hsmall2
    exact h1.trans h2
  have hsqrtΔ_big : 10 ^ (9 : ℕ) * U ^ (40 : ℕ) ≤ Real.sqrt Δ := by
    have hsq := Real.sqrt_le_sqrt hΔ_lo
    rw [Real.sqrt_div (by positivity), hm100_eq, Real.sqrt_sq hm200_pos.le] at hsq
    have hrt2 : Real.sqrt 2 ≤ 2 := by
      have : (Real.sqrt 2) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (2 : ℕ) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      have hnn := Real.sqrt_nonneg 2
      by_contra hlt; have hlt' := not_le.mp hlt
      have := pow_lt_pow_left₀ hlt' (by norm_num) (by norm_num : 2 ≠ 0); linarith
    have hdiv : (m : ℝ) ^ ((1 : ℝ) / 200) / 2 ≤ (m : ℝ) ^ ((1 : ℝ) / 200) / Real.sqrt 2 :=
      div_le_div_of_nonneg_left hm200_pos.le (Real.sqrt_pos.mpr (by norm_num)) hrt2
    linarith [hsmall1]
  have hΔ_big : 10 ^ (18 : ℕ) * U ^ (80 : ℕ) ≤ Δ := by
    have h1 := pow_le_pow_left₀ (by positivity) hsqrtΔ_big 2
    rw [Real.sq_sqrt hΔ_pos.le, mul_pow] at h1
    have h2 : (U ^ (40 : ℕ)) ^ (2 : ℕ) = U ^ (80 : ℕ) := by ring
    rw [h2] at h1; norm_num at h1 ⊢; exact h1
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80)]
  have hH_ge_Δ2 : Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ H := by
    have h1 : Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) / H ≤ 1 := by
      linarith [show Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) =
        Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) / H by ring]
    have := (div_le_iff₀ hH_pos).mp h1
    linarith
  have hR0_big : 10 ^ (10 : ℕ) * U ^ (40 : ℕ) ≤ R0 := by
    rw [hR0_eq, le_div_iff₀ hΔ_pos]
    have hΩ3 : 1 / U ^ (3 : ℕ) ≤ Ω ^ (3 : ℕ) := by
      have h1 : 1 / U ≤ Ω := by
        have := (div_le_iff₀ hΩ_pos).mp hΩ_inv; rw [div_le_iff₀ hU_pos]; linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 3; rwa [div_pow, one_pow] at h2
    have h1 := mul_le_mul hH_ge_Δ2 hΩ3 (by positivity) (by positivity)
    have hrew : Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) * (1 / U ^ (3 : ℕ)) =
        10 ^ (10 : ℕ) * U ^ (47 : ℕ) * Δ ^ (2 : ℕ) := by field_simp [hU_pos.ne']; try ring
    have hU40 : U ^ (40 : ℕ) ≤ U ^ (47 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have hΔ2 : Δ ≤ Δ ^ (2 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hΔ_ge1 hΔ_pos.le; linarith [sq Δ]
    have hstep : 10 ^ (10 : ℕ) * U ^ (40 : ℕ) * Δ ≤ 10 ^ (10 : ℕ) * U ^ (47 : ℕ) * Δ ^ (2 : ℕ) := by
      have := mul_le_mul hU40 hΔ2 hΔ_pos.le (by positivity)
      have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 10 ^ (10 : ℕ))
      linarith
    linarith
  have ha_le_D4 : 4 * (a : ℝ) ≤ (D : ℝ) := by
    rw [ha_eq, hD_eq]
    have hU_le_H : 4 * U ≤ H := by
      have hΔsq1 : (1 : ℝ) ≤ Δ ^ (2 : ℕ) := one_le_pow₀ hΔ_ge1
      have hU50 : U ≤ U ^ (50 : ℕ) := by
        have := pow_le_pow_right₀ hU_ge1 (show 1 ≤ 50 by omega); rwa [pow_one] at this
      have h1 := mul_le_mul hΔsq1 hU50 hU_pos.le (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10 ^ (10 : ℕ))
      linarith [hH_ge_Δ2]
    have h1 := mul_le_mul_of_nonneg_right hU_le_H hΔ_pos.le
    have h2 := mul_le_mul_of_nonneg_left hΩ_hi hΔ_pos.le
    linarith
  have hΔ_small : 10 / Δ ≤ R0 / 100 := by
    have h1 : 10 / Δ ≤ 10 := div_le_self (by norm_num) hΔ_ge1
    have h2 : 1000 ≤ R0 := by linarith [one_le_pow₀ hU_ge1 (n := 40)]
    linarith
  exact ⟨hΩ_lo, hΩ_hi, hΩ_inv, hD_eq, ha_eq, hm_eq, hR0_eq, hΔ2H_U,
    hsqrtΔ_big, hΔ_big, hH_ge_Δ2, hR0_big, ha_le_D4, hΔ_small⟩

/-- Error term 4 helper for `qoppa_concl1`. -/
private lemma qoppa_concl1_err4 {D l1 l2 d0 : ℕ}
    {H U Δ Ω u0 b0 b0_mod δ : ℝ}
    (hD_rpos : (0 : ℝ) < (D : ℝ))
    (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hd0_ge : (D : ℝ) ≤ (d0 : ℝ)) (hd0_le : d0 ≤ 2 * D)
    (hH_pos : 0 < H) (hU_ge1000 : 1000 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω) (hu0_pos : 0 < u0)
    (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ)) (hD_eq : (D : ℝ) = H * Δ)
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ 1)
    (hΔ_le_sq : Δ ≤ Δ ^ (2 : ℕ))
    (hδ_def : δ = Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ))
    (hu0_lo : (D : ℝ) / 2 ≤ u0) (hu0_hi : u0 ≤ 3 * (D : ℝ))
    (hd0_u0 : |(d0 : ℝ) - u0| ≤ 30001 * Δ * U ^ (3 : ℕ))
    (hb0_err : |b0 - b0_mod| ≤ 61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)))
    (hb0_mod_abs : |b0_mod| ≤ 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb0_abs : |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) :
    |2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
      (b0_mod ^ (2 : ℕ) / u0 - u0 ^ (4 : ℕ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ))| ≤ δ / 4 := by
  have hU_pos : 0 < U := by linarith
  have hU_ge1 : 1 ≤ U := by linarith
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by linarith
  have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
  have hU_pow : ∀ k : ℕ, (1000 : ℝ) ^ k ≤ U ^ k := fun k => pow_le_pow_left₀ (by norm_num) hU_ge1000 k
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hdecomp : b0_mod ^ (2 : ℕ) / u0 - u0 ^ (4 : ℕ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ) =
      (b0_mod - b0) * (b0_mod + b0) / u0 +
      b0 ^ (2 : ℕ) * ((d0 : ℝ) ^ (5 : ℕ) - u0 ^ (5 : ℕ)) / (u0 * (d0 : ℝ) ^ (5 : ℕ)) := by
    field_simp [hu0_pos.ne', hd0_pos.ne']; try ring
  have hl2_sub_pos : 0 < (l2 : ℝ) - (l1 : ℝ) := by
    have : (l1 : ℝ) < (l2 : ℝ) := by exact_mod_cast hl12
    linarith
  have hl2_prod : (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 25 * U ^ (10 : ℕ) := by
    have hsub : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := by linarith
    have := mul_le_mul hl2_hi hsub hl2_sub_pos.le (by positivity)
    linarith [show 5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ)) = 25 * U ^ (10 : ℕ) by ring]
  have h4a : |2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * ((b0_mod - b0) * (b0_mod + b0) / u0)| ≤ δ / 8 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))),
      abs_div, abs_mul, abs_of_pos hu0_pos, abs_sub_comm b0_mod b0]
    have hsum : |b0_mod + b0| ≤ 61 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) :=
      (abs_add_le b0_mod b0).trans (by
        have hadd : 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) + 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 61 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by ring
        linarith [hb0_mod_abs, hb0_abs])
    have hl1_err : (l1 : ℝ) * |b0 - b0_mod| ≤ 61000 * Δ / Ω ^ (3 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hb0_err hl1_rpos.le
      have hrew : (l1 : ℝ) * (61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ))) = 61000 * Δ / Ω ^ (3 : ℕ) := by
        field_simp [hl1_rpos.ne', hΩ_pos.ne']
      linarith
    have hnum : 2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (|b0 - b0_mod| * |b0_mod + b0|) ≤
        2 * (25 * U ^ (10 : ℕ)) * ((61000 * Δ / Ω ^ (3 : ℕ)) * (61 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))) := by
      have hrew : 2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (|b0 - b0_mod| * |b0_mod + b0|) =
          2 * ((l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) * (((l1 : ℝ) * |b0 - b0_mod|) * |b0_mod + b0|) := by ring
      rw [hrew]
      have hp1 := mul_le_mul hl1_err hsum (abs_nonneg _) (by positivity)
      have hp2 := mul_le_mul (mul_le_mul_of_nonneg_left hl2_prod (by norm_num : (0 : ℝ) ≤ 2)) hp1 (by positivity) (by positivity)
      linarith
    have hdiv : 2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (|b0 - b0_mod| * |b0_mod + b0| / u0) ≤
        2 * (25 * U ^ (10 : ℕ)) * ((61000 * Δ / Ω ^ (3 : ℕ)) * (61 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))) / ((D : ℝ) / 2) := by
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right hnum hu0_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hu0_lo)
    have hrew : 2 * (25 * U ^ (10 : ℕ)) * ((61000 * Δ / Ω ^ (3 : ℕ)) * (61 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))) / ((D : ℝ) / 2) =
        (372100000 / U ^ (15 : ℕ)) * δ := by
      rw [hδ_def]; rw [hD_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hU_pos.ne']; try ring
    have hfac : (372100000 : ℝ) / U ^ (15 : ℕ) ≤ (1 : ℝ) / 8 := by
      rw [div_le_iff₀ (pow_pos hU_pos 15)]
      have h15 := hU_pow 15
      norm_num at h15 ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_right hfac hδ_pos.le
    rw [hrew] at hdiv; linarith
  have h4b : |2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
      (b0 ^ (2 : ℕ) * ((d0 : ℝ) ^ (5 : ℕ) - u0 ^ (5 : ℕ)) / (u0 * (d0 : ℝ) ^ (5 : ℕ)))| ≤ δ / 8 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))),
      abs_div, abs_mul, abs_of_nonneg (sq_nonneg b0), abs_of_pos (by positivity : 0 < u0 * (d0 : ℝ) ^ (5 : ℕ))]
    have hpow5 : |(d0 : ℝ) ^ (5 : ℕ) - u0 ^ (5 : ℕ)| ≤ 211 * (D : ℝ) ^ (4 : ℕ) * |(d0 : ℝ) - u0| := by
      have hfac : (d0 : ℝ) ^ (5 : ℕ) - u0 ^ (5 : ℕ) =
          ((d0 : ℝ) - u0) * ((d0 : ℝ) ^ (4 : ℕ) + (d0 : ℝ) ^ (3 : ℕ) * u0 +
            (d0 : ℝ) ^ (2 : ℕ) * u0 ^ (2 : ℕ) + (d0 : ℝ) * u0 ^ (3 : ℕ) + u0 ^ (4 : ℕ)) := by ring
      have hpos4 : 0 < (d0 : ℝ) ^ (4 : ℕ) + (d0 : ℝ) ^ (3 : ℕ) * u0 +
          (d0 : ℝ) ^ (2 : ℕ) * u0 ^ (2 : ℕ) + (d0 : ℝ) * u0 ^ (3 : ℕ) + u0 ^ (4 : ℕ) := by positivity
      rw [hfac, abs_mul, abs_of_pos hpos4]
      have hd0_le_r : (d0 : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hd0_le
      have h4_0 : (d0 : ℝ) ^ (4 : ℕ) ≤ 16 * (D : ℝ) ^ (4 : ℕ) := by
        have := pow_le_pow_left₀ hd0_pos.le hd0_le_r 4
        linarith [show (2 * (D : ℝ)) ^ (4 : ℕ) = 16 * (D : ℝ) ^ (4 : ℕ) by ring]
      have h4_1 : (d0 : ℝ) ^ (3 : ℕ) * u0 ≤ 24 * (D : ℝ) ^ (4 : ℕ) := by
        have hd3 : (d0 : ℝ) ^ (3 : ℕ) ≤ 8 * (D : ℝ) ^ (3 : ℕ) := by
          have := pow_le_pow_left₀ hd0_pos.le hd0_le_r 3
          linarith [show (2 * (D : ℝ)) ^ (3 : ℕ) = 8 * (D : ℝ) ^ (3 : ℕ) by ring]
        have := mul_le_mul hd3 hu0_hi hu0_pos.le (by positivity)
        linarith [show 8 * (D : ℝ) ^ (3 : ℕ) * (3 * (D : ℝ)) = 24 * (D : ℝ) ^ (4 : ℕ) by ring]
      have h4_2 : (d0 : ℝ) ^ (2 : ℕ) * u0 ^ (2 : ℕ) ≤ 36 * (D : ℝ) ^ (4 : ℕ) := by
        have hd2 : (d0 : ℝ) ^ (2 : ℕ) ≤ 4 * (D : ℝ) ^ (2 : ℕ) := by
          have := pow_le_pow_left₀ hd0_pos.le hd0_le_r 2
          linarith [show (2 * (D : ℝ)) ^ (2 : ℕ) = 4 * (D : ℝ) ^ (2 : ℕ) by ring]
        have hu2 : u0 ^ (2 : ℕ) ≤ 9 * (D : ℝ) ^ (2 : ℕ) := by
          have := pow_le_pow_left₀ hu0_pos.le hu0_hi 2
          linarith [show (3 * (D : ℝ)) ^ (2 : ℕ) = 9 * (D : ℝ) ^ (2 : ℕ) by ring]
        have := mul_le_mul hd2 hu2 (by positivity) (by positivity)
        linarith [show 4 * (D : ℝ) ^ (2 : ℕ) * (9 * (D : ℝ) ^ (2 : ℕ)) = 36 * (D : ℝ) ^ (4 : ℕ) by ring]
      have h4_3 : (d0 : ℝ) * u0 ^ (3 : ℕ) ≤ 54 * (D : ℝ) ^ (4 : ℕ) := by
        have hu3 : u0 ^ (3 : ℕ) ≤ 27 * (D : ℝ) ^ (3 : ℕ) := by
          have := pow_le_pow_left₀ hu0_pos.le hu0_hi 3
          linarith [show (3 * (D : ℝ)) ^ (3 : ℕ) = 27 * (D : ℝ) ^ (3 : ℕ) by ring]
        have := mul_le_mul hd0_le_r hu3 (by positivity) (by positivity)
        linarith [show 2 * (D : ℝ) * (27 * (D : ℝ) ^ (3 : ℕ)) = 54 * (D : ℝ) ^ (4 : ℕ) by ring]
      have h4_4 : u0 ^ (4 : ℕ) ≤ 81 * (D : ℝ) ^ (4 : ℕ) := by
        have := pow_le_pow_left₀ hu0_pos.le hu0_hi 4
        linarith [show (3 * (D : ℝ)) ^ (4 : ℕ) = 81 * (D : ℝ) ^ (4 : ℕ) by ring]
      have hsum4 : (d0 : ℝ) ^ (4 : ℕ) + (d0 : ℝ) ^ (3 : ℕ) * u0 + (d0 : ℝ) ^ (2 : ℕ) * u0 ^ (2 : ℕ) +
          (d0 : ℝ) * u0 ^ (3 : ℕ) + u0 ^ (4 : ℕ) ≤ 211 * (D : ℝ) ^ (4 : ℕ) := by linarith
      have := mul_le_mul_of_nonneg_left hsum4 (abs_nonneg ((d0 : ℝ) - u0))
      linarith
    have hpre_l : 2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 250 * U ^ (15 : ℕ) := by
      have := mul_le_mul hl1_le hl2_prod (by positivity) (by positivity)
      linarith [show 2 * (5 * U ^ (5 : ℕ) * (25 * U ^ (10 : ℕ))) = 250 * U ^ (15 : ℕ) by ring]
    have hb02 : b0 ^ (2 : ℕ) ≤ 961 * Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg b0) hb0_abs 2
      rw [sq_abs, div_pow, mul_pow, show (31 : ℝ) ^ (2 : ℕ) = 961 by norm_num,
        show (Δ ^ (2 : ℕ)) ^ (2 : ℕ) = Δ ^ (4 : ℕ) by ring,
        show (Ω ^ (3 : ℕ)) ^ (2 : ℕ) = Ω ^ (6 : ℕ) by ring] at h1
      exact h1
    have hden : (D : ℝ) ^ (6 : ℕ) / 2 ≤ u0 * (d0 : ℝ) ^ (5 : ℕ) := by
      have hd5 : (D : ℝ) ^ (5 : ℕ) ≤ (d0 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 5
      have := mul_le_mul hu0_lo hd5 (pow_pos hD_rpos 5).le (by positivity)
      linarith [show (D : ℝ) / 2 * (D : ℝ) ^ (5 : ℕ) = (D : ℝ) ^ (6 : ℕ) / 2 by ring]
    have hratio5 : b0 ^ (2 : ℕ) * |(d0 : ℝ) ^ (5 : ℕ) - u0 ^ (5 : ℕ)| / (u0 * (d0 : ℝ) ^ (5 : ℕ)) ≤
        (961 * Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ)) * (211 * (D : ℝ) ^ (4 : ℕ) * (30001 * Δ * U ^ (3 : ℕ))) / ((D : ℝ) ^ (6 : ℕ) / 2) := by
      have hnum := mul_le_mul hb02 (hpow5.trans (mul_le_mul_of_nonneg_left hd0_u0 (by positivity)))
        (abs_nonneg _) (by positivity)
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hprod := mul_le_mul hpre_l hratio5 (by positivity) (by positivity)
    have hrew : 250 * U ^ (15 : ℕ) *
        ((961 * Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ)) * (211 * (D : ℝ) ^ (4 : ℕ) * (30001 * Δ * U ^ (3 : ℕ))) / ((D : ℝ) ^ (6 : ℕ) / 2)) =
        (250 * 961 * 211 * 30001 * 2 * (Δ / H) / U ^ (7 : ℕ)) * δ := by
      rw [hδ_def]; rw [hD_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hU_pos.ne']; try ring
    have hfac : (250 * 961 * 211 * 30001 * 2 : ℝ) * (Δ / H) / U ^ (7 : ℕ) ≤ (1 : ℝ) / 8 := by
      have hΔH : Δ / H ≤ Δ ^ (2 : ℕ) / H := div_le_div_of_nonneg_right hΔ_le_sq hH_pos.le
      have hstep : Δ ^ (2 : ℕ) / H ≤ 1 / (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) := by
        rw [le_div_iff₀ (by positivity)]; exact hΔ2H_U
      have hU57 : (1 : ℝ) / (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) / U ^ (7 : ℕ) = 1 / (10 ^ (10 : ℕ) * U ^ (57 : ℕ)) := by
        field_simp [hU_pos.ne']; try ring
      have hle1 : (250 * 961 * 211 * 30001 * 2 : ℝ) * (Δ / H) / U ^ (7 : ℕ) ≤
          (250 * 961 * 211 * 30001 * 2 : ℝ) * (1 / (10 ^ (10 : ℕ) * U ^ (57 : ℕ))) := by
        have hstep1 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hΔH.trans hstep) (by norm_num : (0 : ℝ) ≤ 250 * 961 * 211 * 30001 * 2))
          (pow_pos hU_pos 7).le
        have hrewR : (250 * 961 * 211 * 30001 * 2 : ℝ) * (1 / (10 ^ (10 : ℕ) * U ^ (50 : ℕ))) / U ^ (7 : ℕ) =
            (250 * 961 * 211 * 30001 * 2 : ℝ) * (1 / (10 ^ (10 : ℕ) * U ^ (57 : ℕ))) := by
          field_simp [hU_pos.ne']; try ring
        linarith
      have hU7_big : (250 * 961 * 211 * 30001 * 2 * 8 : ℝ) ≤ 10 ^ (10 : ℕ) * U ^ (57 : ℕ) := by
        have h10 := hU_pow 10
        have hle57 : U ^ (10 : ℕ) ≤ U ^ (57 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        norm_num at h10 ⊢; linarith
      have hle2 : (250 * 961 * 211 * 30001 * 2 : ℝ) * (1 / (10 ^ (10 : ℕ) * U ^ (57 : ℕ))) ≤ (1 : ℝ) / 8 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      exact hle1.trans hle2
    have hmul := mul_le_mul_of_nonneg_right hfac hδ_pos.le
    rw [hrew] at hprod; linarith
  rw [hdecomp, mul_add]
  exact (abs_add_le _ _).trans (by linarith)

/-- Error term 3 helper for `qoppa_concl1`. -/
private lemma qoppa_concl1_err3 {D l1 l2 d0 : ℕ}
    {H U Δ Ω u0 v Vcut δ : ℝ}
    (hD_rpos : (0 : ℝ) < (D : ℝ)) (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl12 : l1 < l2)
    (hd0_ge : (D : ℝ) ≤ (d0 : ℝ)) (hd0_le : d0 ≤ 2 * D)
    (hH_pos : 0 < H) (hU_ge1000 : 1000 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω) (hu0_pos : 0 < u0)
    (hΩ_hi : Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ)
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ 1)
    (hsqrtΔ_big : 10 ^ (9 : ℕ) * U ^ (40 : ℕ) ≤ Real.sqrt Δ)
    (hΔ_big : 10 ^ (18 : ℕ) * U ^ (80 : ℕ) ≤ Δ)
    (hVcut_def : Vcut = Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ))
    (hδ_def : δ = Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ))
    (hu0_hi : u0 ≤ 3 * (D : ℝ))
    (hd0_u0 : |(d0 : ℝ) - u0| ≤ 30001 * Δ * U ^ (3 : ℕ))
    (hv_le : |v| ≤ Vcut) :
    |(l1 : ℝ) * v * (u0 ^ (4 : ℕ) / (d0 : ℝ) ^ (4 : ℕ) - 1)| ≤ δ / 4 := by
  have hU_pos : 0 < U := by linarith
  have hU_ge1 : 1 ≤ U := by linarith
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by linarith
  have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
  have hΔ_ge1 : 1 ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80)]
  have hΔ_le_sq : Δ ≤ Δ ^ (2 : ℕ) := by
    have := mul_le_mul_of_nonneg_left hΔ_ge1 hΔ_pos.le; linarith [sq Δ]
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hratio : |u0 ^ (4 : ℕ) / (d0 : ℝ) ^ (4 : ℕ) - 1| ≤ 2 * 10 ^ (6 : ℕ) * U ^ (3 : ℕ) / H := by
    have hfac : u0 ^ (4 : ℕ) / (d0 : ℝ) ^ (4 : ℕ) - 1 =
        (u0 - (d0 : ℝ)) * (u0 ^ (3 : ℕ) + u0 ^ (2 : ℕ) * (d0 : ℝ) + u0 * (d0 : ℝ) ^ (2 : ℕ) + (d0 : ℝ) ^ (3 : ℕ)) /
          (d0 : ℝ) ^ (4 : ℕ) := by
      field_simp [hd0_pos.ne']; try ring
    rw [hfac, abs_div, abs_mul, abs_of_pos (pow_pos hd0_pos 4), abs_sub_comm u0 (d0 : ℝ)]
    have hd0_le_r : (d0 : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hd0_le
    have hcub_le : |u0 ^ (3 : ℕ) + u0 ^ (2 : ℕ) * (d0 : ℝ) + u0 * (d0 : ℝ) ^ (2 : ℕ) + (d0 : ℝ) ^ (3 : ℕ)| ≤
        65 * (D : ℝ) ^ (3 : ℕ) := by
      rw [abs_of_pos (by positivity)]
      have hu3 : u0 ^ (3 : ℕ) ≤ 27 * (D : ℝ) ^ (3 : ℕ) := by
        have := pow_le_pow_left₀ hu0_pos.le hu0_hi 3
        linarith [show (3 * (D : ℝ)) ^ (3 : ℕ) = 27 * (D : ℝ) ^ (3 : ℕ) by ring]
      have hu2d : u0 ^ (2 : ℕ) * (d0 : ℝ) ≤ 18 * (D : ℝ) ^ (3 : ℕ) := by
        have h1 : u0 ^ (2 : ℕ) ≤ 9 * (D : ℝ) ^ (2 : ℕ) := by
          have := pow_le_pow_left₀ hu0_pos.le hu0_hi 2
          linarith [show (3 * (D : ℝ)) ^ (2 : ℕ) = 9 * (D : ℝ) ^ (2 : ℕ) by ring]
        have := mul_le_mul h1 hd0_le_r hd0_pos.le (by positivity)
        linarith [show 9 * (D : ℝ) ^ (2 : ℕ) * (2 * (D : ℝ)) = 18 * (D : ℝ) ^ (3 : ℕ) by ring]
      have hud2 : u0 * (d0 : ℝ) ^ (2 : ℕ) ≤ 12 * (D : ℝ) ^ (3 : ℕ) := by
        have h1 : (d0 : ℝ) ^ (2 : ℕ) ≤ 4 * (D : ℝ) ^ (2 : ℕ) := by
          have := pow_le_pow_left₀ hd0_pos.le hd0_le_r 2
          linarith [show (2 * (D : ℝ)) ^ (2 : ℕ) = 4 * (D : ℝ) ^ (2 : ℕ) by ring]
        have := mul_le_mul hu0_hi h1 (by positivity) (by positivity)
        linarith [show 3 * (D : ℝ) * (4 * (D : ℝ) ^ (2 : ℕ)) = 12 * (D : ℝ) ^ (3 : ℕ) by ring]
      have hd3 : (d0 : ℝ) ^ (3 : ℕ) ≤ 8 * (D : ℝ) ^ (3 : ℕ) := by
        have := pow_le_pow_left₀ hd0_pos.le hd0_le_r 3
        linarith [show (2 * (D : ℝ)) ^ (3 : ℕ) = 8 * (D : ℝ) ^ (3 : ℕ) by ring]
      linarith
    have hden : (D : ℝ) ^ (4 : ℕ) ≤ (d0 : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 4
    have h1 : |(d0 : ℝ) - u0| * |u0 ^ (3 : ℕ) + u0 ^ (2 : ℕ) * (d0 : ℝ) + u0 * (d0 : ℝ) ^ (2 : ℕ) + (d0 : ℝ) ^ (3 : ℕ)| /
          (d0 : ℝ) ^ (4 : ℕ) ≤
        (30001 * Δ * U ^ (3 : ℕ)) * (65 * (D : ℝ) ^ (3 : ℕ)) / (D : ℝ) ^ (4 : ℕ) :=
      (div_le_div_of_nonneg_right (mul_le_mul hd0_u0 hcub_le (abs_nonneg _) (by positivity)) (pow_pos hd0_pos 4).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 4) hden)
    have hrew : (30001 * Δ * U ^ (3 : ℕ)) * (65 * (D : ℝ) ^ (3 : ℕ)) / (D : ℝ) ^ (4 : ℕ) =
        (30001 * 65) * (U ^ (3 : ℕ) / H) := by
      rw [hD_eq]; field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
    rw [hrew] at h1
    have h2 : (30001 * 65 : ℝ) * (U ^ (3 : ℕ) / H) ≤ 2 * 10 ^ (6 : ℕ) * U ^ (3 : ℕ) / H := by
      have : 2 * 10 ^ (6 : ℕ) * U ^ (3 : ℕ) / H = (2 * 10 ^ (6 : ℕ)) * (U ^ (3 : ℕ) / H) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact h1.trans h2
  rw [abs_mul, abs_mul, abs_of_pos hl1_rpos]
  have hVcut_nn : 0 ≤ Vcut := le_trans (abs_nonneg v) hv_le
  have hprod : (l1 : ℝ) * |v| * |u0 ^ (4 : ℕ) / (d0 : ℝ) ^ (4 : ℕ) - 1| ≤
      (5 * U ^ (5 : ℕ)) * Vcut * (2 * 10 ^ (6 : ℕ) * U ^ (3 : ℕ) / H) :=
    mul_le_mul (mul_le_mul hl1_le hv_le (abs_nonneg v) (by positivity)) hratio (abs_nonneg _) (by positivity)
  have hsplit : (5 * U ^ (5 : ℕ)) * Vcut * (2 * 10 ^ (6 : ℕ) * U ^ (3 : ℕ) / H) =
      10 ^ (7 : ℕ) * (Δ ^ (3 : ℕ) / H ^ (2 : ℕ)) * U ^ (36 : ℕ) +
      10 ^ (7 : ℕ) * (Real.sqrt Δ / H) * U ^ (20 : ℕ) := by
    rw [hVcut_def]; try ring
  have hΩ6 : Ω ^ (6 : ℕ) ≤ U ^ (6 : ℕ) := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 6
  have h3a : 10 ^ (7 : ℕ) * (Δ ^ (3 : ℕ) / H ^ (2 : ℕ)) * U ^ (36 : ℕ) ≤ δ / 8 := by
    have hrew : 10 ^ (7 : ℕ) * (Δ ^ (3 : ℕ) / H ^ (2 : ℕ)) * U ^ (36 : ℕ) =
        (10 ^ (7 : ℕ) * (Δ / H) * U ^ (11 : ℕ) * Ω ^ (6 : ℕ)) * δ := by
      rw [hδ_def]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hU_pos.ne']; try ring
    rw [hrew]
    have hfac : 10 ^ (7 : ℕ) * (Δ / H) * U ^ (11 : ℕ) * Ω ^ (6 : ℕ) ≤ (1 : ℝ) / 8 := by
      have h1 : Δ / H ≤ Δ ^ (2 : ℕ) / H := div_le_div_of_nonneg_right hΔ_le_sq hH_pos.le
      have h2 : U ^ (11 : ℕ) * Ω ^ (6 : ℕ) ≤ U ^ (50 : ℕ) := by
        have ha := mul_le_mul_of_nonneg_left hΩ6 (pow_pos hU_pos 11).le
        have hb : U ^ (17 : ℕ) ≤ U ^ (50 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        linarith [show U ^ (11 : ℕ) * U ^ (6 : ℕ) = U ^ (17 : ℕ) by ring]
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 10 ^ (7 : ℕ))
      have hrew2 : 10 ^ (7 : ℕ) * (Δ ^ (2 : ℕ) / H * U ^ (50 : ℕ)) =
          (10 ^ (7 : ℕ) / 10 ^ (10 : ℕ)) * (Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ))) := by ring
      have hrew3 : 10 ^ (7 : ℕ) * (Δ / H) * U ^ (11 : ℕ) * Ω ^ (6 : ℕ) =
          10 ^ (7 : ℕ) * ((Δ / H) * (U ^ (11 : ℕ) * Ω ^ (6 : ℕ))) := by ring
      rw [hrew3]; linarith [hΔ2H_U]
    have := mul_le_mul_of_nonneg_right hfac hδ_pos.le; linarith
  have h3b : 10 ^ (7 : ℕ) * (Real.sqrt Δ / H) * U ^ (20 : ℕ) ≤ δ / 8 := by
    have hrew : 10 ^ (7 : ℕ) * (Real.sqrt Δ / H) * U ^ (20 : ℕ) =
        (10 ^ (7 : ℕ) * Ω ^ (6 : ℕ) / (Δ * Real.sqrt Δ * U ^ (5 : ℕ))) * δ := by
      rw [hδ_def]
      have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ_pos.le
      have hrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hU_pos.ne', hrt_pos.ne']
      rw [Real.sq_sqrt hΔ_pos.le]
    rw [hrew]
    have hfac : 10 ^ (7 : ℕ) * Ω ^ (6 : ℕ) / (Δ * Real.sqrt Δ * U ^ (5 : ℕ)) ≤ (1 : ℝ) / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 10 ^ (7 : ℕ) * Ω ^ (6 : ℕ) ≤ Real.sqrt Δ := by
        have hU6 : U ^ (6 : ℕ) ≤ U ^ (40 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        linarith [hsqrtΔ_big, hΩ6, hU6, pow_pos hU_pos 40]
      have h2 : (8 : ℝ) ≤ Δ * U ^ (5 : ℕ) := by
        have hΔ8 : (8 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80), hΔ_big]
        have hU5 : (1 : ℝ) ≤ U ^ (5 : ℕ) := one_le_pow₀ hU_ge1
        have := mul_le_mul hΔ8 hU5 (by norm_num) (by positivity); linarith
      have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right hfac hδ_pos.le; linarith
  linarith

/-- Conclusion 1 of `qoppa_reduction_pointwise` (modular helper). -/
private lemma qoppa_concl1 {m D a l1 l2 r d0 : ℕ}
    {H U Δ Ω R0 Cma u0 b0 b0_mod v Vcut Qoppa Qmain c2 δ : ℝ} {fz kz : ℤ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hD_rpos : (0 : ℝ) < (D : ℝ)) (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hr_pos : (0 : ℝ) < (r : ℝ)) (hd0_ge : (D : ℝ) ≤ (d0 : ℝ)) (hd0_le : d0 ≤ 2 * D)
    (hH_pos : 0 < H) (hU_ge1000 : 1000 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hCma_pos : 0 < Cma) (hu0_pos : 0 < u0)
    (hΩ_hi : Ω ≤ U) (hΩ_inv : 1 / Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (ha_eq : (a : ℝ) = Δ * Ω) (hm_eq : (m : ℝ) = H ^ (5 : ℕ))
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ 1)
    (hsqrtΔ_big : 10 ^ (9 : ℕ) * U ^ (40 : ℕ) ≤ Real.sqrt Δ)
    (hΔ_big : 10 ^ (18 : ℕ) * U ^ (80 : ℕ) ≤ Δ)
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ H)
    (hVcut_def : Vcut = Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ))
    (hc2_def : c2 = (1 : ℝ) / 8 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * Cma)
    (hδ_def : δ = Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ))
    (hQmain_def : Qmain = 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * v / (d0 : ℝ) ^ (4 : ℕ) -
      12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ))
    (hu0_eq : u0 = Cma * (r : ℝ) ^ (-(1 : ℝ) / 4))
    (hu0_pow4 : u0 ^ (4 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ))
    (hu0_lo : (D : ℝ) / 2 ≤ u0) (hu0_hi : u0 ≤ 3 * (D : ℝ))
    (hb0_mod_def : b0_mod = -(1 : ℝ) / 4 * u0 / (r : ℝ))
    (hd0_ap : |(d0 : ℝ) + (a : ℝ) / 2 - u0| ≤ 30000 * Δ / Ω ^ (3 : ℕ))
    (hb0_err : |b0 - b0_mod| ≤ 61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)))
    (hb0_mod_abs : |b0_mod| ≤ 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb0_abs : |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hv_le : |v| ≤ Vcut)
    (hkz_eq : (kz : ℝ) = (l1 : ℝ) * v)
    (hQ_close_f : |Qoppa - (fz : ℝ)| ≤ 4 * (l2 : ℝ) * H / (D : ℝ) ^ (2 : ℕ))
    (hQ_err : |Qoppa - Qmain| ≤ 10 ^ (13 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
      (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ))) :
    |((a : ℝ) ^ (2 : ℕ) * (fz : ℝ) / 6) * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (kz : ℝ)| ≤ δ := by
  have hU_pos : 0 < U := by linarith
  have hU_ge1 : 1 ≤ U := by linarith
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by linarith
  -- Multiply (Qmain - fz) by u0^4 / (6*m*a) = a^2 / (6*r)
  have hmul_id : u0 ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ)) = (a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ)) := by
    rw [hu0_pow4]; field_simp [hm_pos.ne', ha_rpos.ne', hr_pos.ne']; try ring
  have hc2_eq : c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) =
      2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (b0_mod ^ (2 : ℕ) / u0) := by
    rw [hc2_def, hb0_mod_def, hu0_eq]
    have hpow : (r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ) ^ (2 : ℕ) = (r : ℝ) ^ (-(9 : ℝ) / 4) := by
      rw [← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_sub hr_pos]; norm_num
    have hCne : Cma ≠ 0 := hCma_pos.ne'
    have hrne : (r : ℝ) ^ (-(1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    rw [← hpow]
    field_simp [hCne, hrne, hr_pos.ne']; try ring
  have hmain_decomp : ((a : ℝ) ^ (2 : ℕ) * (fz : ℝ) / 6) * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (kz : ℝ) =
      (u0 ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ))) * ((fz : ℝ) - Qoppa) +
      (u0 ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ))) * (Qoppa - Qmain) +
      (l1 : ℝ) * v * (u0 ^ (4 : ℕ) / (d0 : ℝ) ^ (4 : ℕ) - 1) +
      2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (b0_mod ^ (2 : ℕ) / u0 - u0 ^ (4 : ℕ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ)) := by
    rw [hkz_eq, hc2_eq]
    have h1 : ((a : ℝ) ^ (2 : ℕ) * (fz : ℝ) / 6) * (r : ℝ)⁻¹ =
        (u0 ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ))) * (fz : ℝ) := by
      rw [hmul_id]; try ring
    rw [h1]
    rw [hQmain_def]
    field_simp [hm_pos.ne', ha_rpos.ne', hd0_pos.ne', hu0_pos.ne']
    ring
  -- Bound each of the 4 error terms by δ / 4!
  have hu4_ma : u0 ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ)) ≤ 14 * (D : ℝ) ^ (4 : ℕ) / ((m : ℝ) * (a : ℝ)) := by
    have hu4 : u0 ^ (4 : ℕ) ≤ 81 * (D : ℝ) ^ (4 : ℕ) := by
      have := pow_le_pow_left₀ hu0_pos.le hu0_hi 4
      linarith [show (3 * (D : ℝ)) ^ (4 : ℕ) = 81 * (D : ℝ) ^ (4 : ℕ) by ring]
    have h1 := div_le_div_of_nonneg_right hu4 (by positivity : 0 ≤ 6 * (m : ℝ) * (a : ℝ))
    have h2 : 81 * (D : ℝ) ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ)) ≤ 14 * (D : ℝ) ^ (4 : ℕ) / ((m : ℝ) * (a : ℝ)) := by
      have : 81 * (D : ℝ) ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ)) = (81 / 6) * ((D : ℝ) ^ (4 : ℕ) / ((m : ℝ) * (a : ℝ))) := by ring
      have : 14 * (D : ℝ) ^ (4 : ℕ) / ((m : ℝ) * (a : ℝ)) = 14 * ((D : ℝ) ^ (4 : ℕ) / ((m : ℝ) * (a : ℝ))) := by ring
      linarith [show (0 : ℝ) ≤ (D : ℝ) ^ (4 : ℕ) / ((m : ℝ) * (a : ℝ)) by positivity]
    exact h1.trans h2
  have hma_D4 : (m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ) = H * Ω / Δ ^ (3 : ℕ) := by
    rw [hm_eq, ha_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
  have hΩ_ge_invU : 1 / U ≤ Ω := by
    have := (div_le_iff₀ hΩ_pos).mp hΩ_inv
    rw [div_le_iff₀ hU_pos]; linarith
  have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
  have hU_pow : ∀ k : ℕ, (1000 : ℝ) ^ k ≤ U ^ k := fun k => pow_le_pow_left₀ (by norm_num) hU_ge1000 k
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80), hΔ_big]
  have hΔ_le_sq : Δ ≤ Δ ^ (2 : ℕ) := by
    have := mul_le_mul_of_nonneg_left hΔ_ge1 hΔ_pos.le; linarith [sq Δ]
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hd0_u0 : |(d0 : ℝ) - u0| ≤ 30001 * Δ * U ^ (3 : ℕ) := by
    have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
    have h1 : 30000 * Δ / Ω ^ (3 : ℕ) ≤ 30000 * Δ * U ^ (3 : ℕ) := by
      rw [div_eq_mul_inv, ← one_div]
      have := mul_le_mul_of_nonneg_left hΩinv3 (by positivity : 0 ≤ 30000 * Δ)
      linarith [show 30000 * Δ * U ^ (3 : ℕ) = 30000 * Δ * U ^ (3 : ℕ) by rfl]
    have h2 : (a : ℝ) / 2 ≤ Δ * U ^ (3 : ℕ) := by
      rw [ha_eq]
      have hΩ_u3 : Ω ≤ U ^ (3 : ℕ) := hΩ_hi.trans (by
        have := pow_le_pow_right₀ hU_ge1 (show 1 ≤ 3 by omega); rwa [pow_one] at this)
      have := mul_le_mul_of_nonneg_left hΩ_u3 hΔ_pos.le
      linarith [show (0 : ℝ) ≤ Δ * Ω by positivity]
    have htri : |(d0 : ℝ) - u0| ≤ |(d0 : ℝ) + (a : ℝ) / 2 - u0| + |(a : ℝ) / 2| := by
      have hsub := abs_sub ((d0 : ℝ) + (a : ℝ) / 2 - u0) ((a : ℝ) / 2)
      rw [show ((d0 : ℝ) + (a : ℝ) / 2 - u0) - (a : ℝ) / 2 = (d0 : ℝ) - u0 by ring] at hsub
      exact hsub
    rw [abs_of_pos (by positivity : (0 : ℝ) < (a : ℝ) / 2)] at htri
    linarith [hd0_ap]
  -- Error term 1: (u0^4 / (6*m*a)) * |fz - Qoppa| <= δ / 4
  have herr1 : |(u0 ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ))) * ((fz : ℝ) - Qoppa)| ≤ δ / 4 := by
    rw [abs_mul, abs_of_pos (by positivity), abs_sub_comm]
    have h1 := mul_le_mul hu4_ma hQ_close_f (abs_nonneg _) (by positivity)
    have hrew : 14 * (D : ℝ) ^ (4 : ℕ) / ((m : ℝ) * (a : ℝ)) * (4 * (l2 : ℝ) * H / (D : ℝ) ^ (2 : ℕ)) =
        (56 * (l2 : ℝ) * Ω ^ (5 : ℕ) / (H * Δ * U ^ (25 : ℕ))) * δ := by
      rw [hδ_def]; rw [hm_eq, ha_eq, hD_eq]
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hU_pos.ne']; try ring
    have hfac : 56 * (l2 : ℝ) * Ω ^ (5 : ℕ) / (H * Δ * U ^ (25 : ℕ)) ≤ (1 : ℝ) / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hΩ5 : Ω ^ (5 : ℕ) ≤ U ^ (5 : ℕ) := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 5
      have hnum : 56 * (l2 : ℝ) * Ω ^ (5 : ℕ) ≤ 280 * U ^ (10 : ℕ) := by
        have := mul_le_mul hl2_hi hΩ5 (by positivity) (by positivity)
        linarith [show 5 * U ^ (5 : ℕ) * U ^ (5 : ℕ) = 5 * U ^ (10 : ℕ) by ring]
      have hU10 : U ^ (10 : ℕ) ≤ U ^ (25 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hHD : (1120 : ℝ) ≤ H * Δ := by
        have hH1 : (1 : ℝ) ≤ H := by
          have h1 : (1 : ℝ) ≤ Δ ^ (2 : ℕ) := one_le_pow₀ hΔ_ge1
          have h2 : (1 : ℝ) ≤ U ^ (50 : ℕ) := one_le_pow₀ hU_ge1
          have := mul_le_mul h1 h2 (by norm_num) (by positivity)
          linarith [hH_ge_Δ2]
        have hΔ1120 : (1120 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80), hΔ_big]
        have := mul_le_mul hH1 hΔ1120 (by norm_num) (by positivity)
        linarith
      have hden := mul_le_mul hHD hU10 (by positivity) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hfac hδ_pos.le
    rw [hrew] at h1; linarith
  -- Error term 2: (u0^4 / (6*m*a)) * |Qoppa - Qmain| <= δ / 4
  have herr2 : |(u0 ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ))) * (Qoppa - Qmain)| ≤ δ / 4 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have h1 := mul_le_mul hu4_ma hQ_err (abs_nonneg _) (by positivity)
    have hrew : 14 * (D : ℝ) ^ (4 : ℕ) / ((m : ℝ) * (a : ℝ)) *
        (10 ^ (13 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
          (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ))) =
        (14 * 10 ^ (13 : ℕ) / U ^ (10 : ℕ)) * δ := by
      rw [hδ_def]; field_simp [hm_pos.ne', ha_rpos.ne', hD_rpos.ne', hH_pos.ne', hΩ_pos.ne', hU_pos.ne']; try ring
    have hfac : (14 * 10 ^ (13 : ℕ) : ℝ) / U ^ (10 : ℕ) ≤ (1 : ℝ) / 4 := by
      rw [div_le_iff₀ (pow_pos hU_pos 10)]
      have h10 := hU_pow 10
      norm_num at h10 ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_right hfac hδ_pos.le
    rw [hrew] at h1; linarith
  have herr3 := qoppa_concl1_err3 hD_rpos hl1_rpos hl12 hd0_ge hd0_le hH_pos hU_ge1000 hΔ_pos hΩ_pos hu0_pos hΩ_hi hl2_hi hD_eq hΔ2H_U hsqrtΔ_big hΔ_big hVcut_def hδ_def hu0_hi hd0_u0 hv_le
  have herr4 := qoppa_concl1_err4 hD_rpos hl1_rpos hl2_rpos hl12 hd0_ge hd0_le hH_pos hU_ge1000 hΔ_pos hΩ_pos hu0_pos hl2_hi hD_eq hΔ2H_U hΔ_le_sq hδ_def hu0_lo hu0_hi hd0_u0 hb0_err hb0_mod_abs hb0_abs
  rw [hmain_decomp]
  set T1 := (u0 ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ))) * ((fz : ℝ) - Qoppa)
  set T2 := (u0 ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ))) * (Qoppa - Qmain)
  set T3 := (l1 : ℝ) * v * (u0 ^ (4 : ℕ) / (d0 : ℝ) ^ (4 : ℕ) - 1)
  set T4 := 2 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
    (b0_mod ^ (2 : ℕ) / u0 - u0 ^ (4 : ℕ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ))
  have ha1 := abs_add_le (T1 + T2 + T3) T4
  have ha2 := abs_add_le (T1 + T2) T3
  have ha3 := abs_add_le T1 T2
  linarith

/-- Conclusion 2 of `qoppa_reduction_pointwise` (modular helper). -/
private lemma qoppa_concl2 {m D a l1 l2 d0 : ℕ}
    {H U Δ Ω b0 v V0 Qoppa Qmain : ℝ} {fz : ℤ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hD_rpos : (0 : ℝ) < (D : ℝ)) (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hd0_ge : (D : ℝ) ≤ (d0 : ℝ))
    (hH_pos : 0 < H) (hU_ge1000 : 1000 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hΩ_hi : Ω ≤ U) (hΩ_inv : 1 / Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (ha_eq : (a : ℝ) = Δ * Ω) (hm_eq : (m : ℝ) = H ^ (5 : ℕ))
    (hΔ_big : 10 ^ (18 : ℕ) * U ^ (80 : ℕ) ≤ Δ)
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ H)
    (hV0_def : V0 = Δ ^ (3 : ℕ) / H * U ^ (20 : ℕ))
    (hQmain_def : Qmain = 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * v / (d0 : ℝ) ^ (4 : ℕ) -
      12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ))
    (hb0_abs : |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hQ_close_f : |Qoppa - (fz : ℝ)| ≤ 4 * (l2 : ℝ) * H / (D : ℝ) ^ (2 : ℕ))
    (hQ_err : |Qoppa - Qmain| ≤ 10 ^ (13 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
      (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ))) :
    |v| ≤ V0 → |(fz : ℝ)| ≤ U ^ (28 : ℕ) := by
  have hU_pos : 0 < U := by linarith
  have hU_ge1 : 1 ≤ U := by linarith
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by linarith
  intro hv0
  have hV0_nn : 0 ≤ V0 := by rw [hV0_def]; positivity
  have hma_D4 : (m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ) = H * Ω / Δ ^ (3 : ℕ) := by
    rw [hm_eq, ha_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
  have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
  have hΩinv5 : 1 / Ω ^ (5 : ℕ) ≤ U ^ (5 : ℕ) := by
    have := pow_le_pow_left₀ (by positivity) hΩ_inv 5; rwa [div_pow, one_pow] at this
  have hQA : |6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * v / (d0 : ℝ) ^ (4 : ℕ)| ≤ 30 * U ^ (26 : ℕ) := by
    rw [abs_div, abs_of_pos (pow_pos hd0_pos 4), abs_mul, abs_of_pos (by positivity : 0 < 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ))]
    have hd4 : (D : ℝ) ^ (4 : ℕ) ≤ (d0 : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 4
    have h1 : 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * |v| / (d0 : ℝ) ^ (4 : ℕ) ≤
        6 * (5 * U ^ (5 : ℕ)) * (m : ℝ) * (a : ℝ) * V0 / (D : ℝ) ^ (4 : ℕ) := by
      have hnum1 : 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) ≤ 6 * (5 * U ^ (5 : ℕ)) * (m : ℝ) * (a : ℝ) := by
        have := mul_le_mul_of_nonneg_right hl1_le (by positivity : 0 ≤ (m : ℝ) * (a : ℝ)); linarith
      have hnum := mul_le_mul hnum1 hv0 (abs_nonneg v) (by positivity)
      exact (div_le_div_of_nonneg_right hnum (pow_pos hd0_pos 4).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 4) hd4)
    have hrew : 6 * (5 * U ^ (5 : ℕ)) * (m : ℝ) * (a : ℝ) * V0 / (D : ℝ) ^ (4 : ℕ) =
        30 * Ω * U ^ (25 : ℕ) := by
      rw [hV0_def]
      have : 6 * (5 * U ^ (5 : ℕ)) * (m : ℝ) * (a : ℝ) * (Δ ^ (3 : ℕ) / H * U ^ (20 : ℕ)) / (D : ℝ) ^ (4 : ℕ) =
          30 * U ^ (5 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) * (Δ ^ (3 : ℕ) / H * U ^ (20 : ℕ)) := by ring
      rw [this, hma_D4]; field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ_hi (by norm_num : (0 : ℝ) ≤ 30)) (pow_pos hU_pos 25).le
    linarith [show 30 * U * U ^ (25 : ℕ) = 30 * U ^ (26 : ℕ) by ring]
  have hQB : |12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ)| ≤
      1500000 * U ^ (20 : ℕ) := by
    have hl2_sub_pos : 0 < (l2 : ℝ) - (l1 : ℝ) := by
      have : (l1 : ℝ) < (l2 : ℝ) := by exact_mod_cast hl12
      linarith
    rw [abs_div, abs_of_pos (pow_pos hd0_pos 5), abs_mul, abs_of_nonneg (sq_nonneg b0),
      abs_of_pos (by positivity : 0 < 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ))]
    have hpre : 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 1500 * U ^ (15 : ℕ) := by
      have hsub : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := by linarith
      have h2 := mul_le_mul hl2_hi hsub hl2_sub_pos.le (by positivity)
      have h3 := mul_le_mul hl1_le h2 (by positivity) (by positivity)
      linarith [show 12 * (5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ)))) = 1500 * U ^ (15 : ℕ) by ring]
    have hb02 : b0 ^ (2 : ℕ) ≤ 961 * Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg b0) hb0_abs 2
      rw [sq_abs, div_pow, mul_pow, show (31 : ℝ) ^ (2 : ℕ) = 961 by norm_num,
        show (Δ ^ (2 : ℕ)) ^ (2 : ℕ) = Δ ^ (4 : ℕ) by ring,
        show (Ω ^ (3 : ℕ)) ^ (2 : ℕ) = Ω ^ (6 : ℕ) by ring] at h1
      exact h1
    have hd5 : (D : ℝ) ^ (5 : ℕ) ≤ (d0 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 5
    have h1 : 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ) ≤
        1500 * U ^ (15 : ℕ) * ((m : ℝ) * (a : ℝ)) * (961 * Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ)) / (D : ℝ) ^ (5 : ℕ) := by
      have hn1 := mul_le_mul_of_nonneg_right hpre (by positivity : 0 ≤ (m : ℝ) * (a : ℝ))
      have hn2 := mul_le_mul hn1 hb02 (sq_nonneg b0) (by positivity)
      have hrewL : 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) =
          (12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * ((m : ℝ) * (a : ℝ))) * b0 ^ (2 : ℕ) := by ring
      rw [hrewL]
      exact (div_le_div_of_nonneg_right hn2 (pow_pos hd0_pos 5).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 5) hd5)
    have hrew : 1500 * U ^ (15 : ℕ) * ((m : ℝ) * (a : ℝ)) * (961 * Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ)) / (D : ℝ) ^ (5 : ℕ) =
        (1500 * 961) * U ^ (15 : ℕ) * (1 / Ω ^ (5 : ℕ)) := by
      rw [hm_eq, ha_eq, hD_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left hΩinv5 (by positivity : 0 ≤ (1500 * 961 : ℝ) * U ^ (15 : ℕ))
    linarith [show (1500 * 961 : ℝ) * U ^ (15 : ℕ) * U ^ (5 : ℕ) = 1441500 * U ^ (20 : ℕ) by ring,
      pow_pos hU_pos 20]
  have hQe1 : |Qoppa - Qmain| ≤ 1 := by
    have hrew : 10 ^ (13 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
        (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ)) =
        10 ^ (13 : ℕ) * U ^ (15 : ℕ) * (1 / Ω ^ (5 : ℕ)) / Δ := by
      rw [hma_D4]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew] at hQ_err
    have hnum : 10 ^ (13 : ℕ) * U ^ (15 : ℕ) * (1 / Ω ^ (5 : ℕ)) ≤ Δ := by
      have h1 := mul_le_mul_of_nonneg_left hΩinv5 (by positivity : 0 ≤ (10 ^ (13 : ℕ) : ℝ) * U ^ (15 : ℕ))
      have hU20 : U ^ (20 : ℕ) ≤ U ^ (80 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      linarith [hΔ_big, show (10 ^ (13 : ℕ) : ℝ) * U ^ (15 : ℕ) * U ^ (5 : ℕ) = 10 ^ (13 : ℕ) * U ^ (20 : ℕ) by ring]
    exact hQ_err.trans ((div_le_one hΔ_pos).mpr hnum)
  have hQf1 : |Qoppa - (fz : ℝ)| ≤ 1 := by
    have hrew : 4 * (l2 : ℝ) * H / (D : ℝ) ^ (2 : ℕ) = 4 * (l2 : ℝ) / (H * Δ ^ (2 : ℕ)) := by
      rw [hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
    rw [hrew] at hQ_close_f
    have hnum : 4 * (l2 : ℝ) ≤ H * Δ ^ (2 : ℕ) := by
      have hH1 : (1 : ℝ) ≤ H := by
        have h1 : (1 : ℝ) ≤ Δ ^ (2 : ℕ) := one_le_pow₀ (by linarith [one_le_pow₀ hU_ge1 (n := 80), hΔ_big])
        have h2 : (1 : ℝ) ≤ U ^ (50 : ℕ) := one_le_pow₀ hU_ge1
        have := mul_le_mul h1 h2 (by norm_num) (by positivity)
        linarith [hH_ge_Δ2]
      have hΔ1 : (1 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80), hΔ_big]
      have hΔ2 : Δ ≤ Δ ^ (2 : ℕ) := by have := mul_le_mul_of_nonneg_left hΔ1 hΔ_pos.le; linarith [sq Δ]
      have hU5 : U ^ (5 : ℕ) ≤ U ^ (80 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hmul := mul_le_mul hH1 hΔ2 hΔ_pos.le (by positivity)
      linarith [hΔ_big, hl2_hi]
    exact hQ_close_f.trans ((div_le_one (by positivity)).mpr hnum)
  have htri : |(fz : ℝ)| ≤ |Qmain| + |Qoppa - Qmain| + |Qoppa - (fz : ℝ)| := by
    have h1 := abs_sub Qoppa (Qoppa - (fz : ℝ))
    have h2 := abs_add_le Qmain (Qoppa - Qmain)
    rw [sub_sub_cancel] at h1; rw [add_sub_cancel] at h2; linarith
  have hQm : |Qmain| ≤ 30 * U ^ (26 : ℕ) + 1500000 * U ^ (20 : ℕ) := by
    rw [hQmain_def]; exact (abs_sub _ _).trans (by linarith)
  have hU26 : 30 * U ^ (26 : ℕ) + 1500000 * U ^ (20 : ℕ) + 2 ≤ U ^ (28 : ℕ) := by
    have hU2 : (1000000 : ℝ) ≤ U ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hU_ge1000 2
      norm_num at this ⊢; exact this
    have hU8 : (10 ^ (8 : ℕ) : ℝ) ≤ U ^ (8 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hU_ge1000 8
      norm_num at this ⊢; linarith
    have ha : 1000000 * U ^ (26 : ℕ) ≤ U ^ (28 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hU2 (pow_pos hU_pos 26).le
      linarith [show U ^ (26 : ℕ) * U ^ (2 : ℕ) = U ^ (28 : ℕ) by ring]
    have hb : 10 ^ (8 : ℕ) * U ^ (20 : ℕ) ≤ U ^ (28 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hU8 (pow_pos hU_pos 20).le
      linarith [show U ^ (20 : ℕ) * U ^ (8 : ℕ) = U ^ (28 : ℕ) by ring]
    have hc : (1000 : ℝ) ≤ U ^ (28 : ℕ) := by
      have := pow_le_pow_right₀ hU_ge1 (show 1 ≤ 28 by omega); rw [pow_one] at this; linarith
    linarith
  linarith

/-- Conclusion 3 of `qoppa_reduction_pointwise` (modular helper). -/
private lemma qoppa_concl3 {m D a l1 l2 d0 : ℕ}
    {H U Δ Ω R0 Cma b0 v V0 Vcut Qoppa Qmain c2 : ℝ} {fz : ℤ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hD_rpos : (0 : ℝ) < (D : ℝ)) (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hl1 : 1 ≤ l1) (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hd0_ge : (D : ℝ) ≤ (d0 : ℝ)) (hd0_le : d0 ≤ 2 * D)
    (hH_pos : 0 < H) (hU_ge1000 : 1000 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω) (hR0_pos : 0 < R0)
    (hΩ_inv : 1 / Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (ha_eq : (a : ℝ) = Δ * Ω) (hm_eq : (m : ℝ) = H ^ (5 : ℕ))
    (hR0_def : R0 = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ))
    (hR0_eq : R0 = H * Ω ^ (3 : ℕ) / Δ)
    (hCma_def : Cma = ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4))
    (hΔ_big : 10 ^ (18 : ℕ) * U ^ (80 : ℕ) ≤ Δ)
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ H)
    (hV0_def : V0 = Δ ^ (3 : ℕ) / H * U ^ (20 : ℕ))
    (hc2_def : c2 = (1 : ℝ) / 8 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * Cma)
    (hQmain_def : Qmain = 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * v / (d0 : ℝ) ^ (4 : ℕ) -
      12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ))
    (hb0_abs : |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hv_le : |v| ≤ Vcut)
    (hQ_close_f : |Qoppa - (fz : ℝ)| ≤ 4 * (l2 : ℝ) * H / (D : ℝ) ^ (2 : ℕ))
    (hQ_err : |Qoppa - Qmain| ≤ 10 ^ (13 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
      (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ))) :
    V0 < |v| →
      100 * (c2 * (R0 / 40) ^ (-(9 : ℝ) / 4)) * (R0 / 40) ≤ |(a : ℝ) ^ (2 : ℕ) * (fz : ℝ) / 6| ∧
      |(fz : ℝ)| ≤ 100 * (l1 : ℝ) * (H * Ω / Δ ^ (3 : ℕ)) * Vcut := by
  have hU_pos : 0 < U := by linarith
  have hU_ge1 : 1 ≤ U := by linarith
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by linarith
  intro hv_gt
  have hVcut_nn : 0 ≤ Vcut := le_trans (abs_nonneg v) hv_le
  have hma_D4 : (m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ) = H * Ω / Δ ^ (3 : ℕ) := by
    rw [hm_eq, ha_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
  have hΩinv5 : 1 / Ω ^ (5 : ℕ) ≤ U ^ (5 : ℕ) := by
    have := pow_le_pow_left₀ (by positivity) hΩ_inv 5; rwa [div_pow, one_pow] at this
  have hΩ_ge_invU : 1 / U ≤ Ω := by
    have := (div_le_iff₀ hΩ_pos).mp hΩ_inv
    rw [div_le_iff₀ hU_pos]; linarith
  have hl1_ge1 : (1 : ℝ) ≤ (l1 : ℝ) := by exact_mod_cast hl1
  set QA : ℝ := 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * v / (d0 : ℝ) ^ (4 : ℕ)
  set QB : ℝ := 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ)
  have hQA_lo : (3 : ℝ) / 8 * (l1 : ℝ) * (H * Ω / Δ ^ (3 : ℕ)) * |v| ≤ |QA| := by
    dsimp only [QA]
    rw [abs_div, abs_of_pos (pow_pos hd0_pos 4), abs_mul, abs_of_pos (by positivity : 0 < 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ))]
    have hd0_le_r : (d0 : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hd0_le
    have hd4 : (d0 : ℝ) ^ (4 : ℕ) ≤ 16 * (D : ℝ) ^ (4 : ℕ) := by
      have := pow_le_pow_left₀ hd0_pos.le hd0_le_r 4
      linarith [show (2 * (D : ℝ)) ^ (4 : ℕ) = 16 * (D : ℝ) ^ (4 : ℕ) by ring]
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * |v|) (pow_pos hd0_pos 4) hd4
    have hrew : 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * |v| / (16 * (D : ℝ) ^ (4 : ℕ)) =
        (3 : ℝ) / 8 * (l1 : ℝ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) * |v| := by ring
    rw [hrew, hma_D4] at h1; exact h1
  have hQA_hi : |QA| ≤ 6 * (l1 : ℝ) * (H * Ω / Δ ^ (3 : ℕ)) * Vcut := by
    dsimp only [QA]
    rw [abs_div, abs_of_pos (pow_pos hd0_pos 4), abs_mul, abs_of_pos (by positivity : 0 < 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ))]
    have hd4 : (D : ℝ) ^ (4 : ℕ) ≤ (d0 : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 4
    have h1 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le (by positivity : 0 ≤ 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ)))
        (pow_pos hd0_pos 4).le).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 4) hd4)
    have hrew : 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * Vcut / (D : ℝ) ^ (4 : ℕ) =
        6 * (l1 : ℝ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) * Vcut := by ring
    rw [hrew, hma_D4] at h1; exact h1
  have hQA_V0 : (3 : ℝ) / 8 * (l1 : ℝ) * Ω * U ^ (20 : ℕ) ≤ |QA| := by
    have h1 := mul_le_mul_of_nonneg_left hv_gt.le (by positivity : 0 ≤ (3 : ℝ) / 8 * (l1 : ℝ) * (H * Ω / Δ ^ (3 : ℕ)))
    have hrew : (3 : ℝ) / 8 * (l1 : ℝ) * (H * Ω / Δ ^ (3 : ℕ)) * V0 = (3 : ℝ) / 8 * (l1 : ℝ) * Ω * U ^ (20 : ℕ) := by
      rw [hV0_def]; field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
    rw [hrew] at h1; exact h1.trans hQA_lo
  have hQB_le : |QB| ≤ 300000 * (l1 : ℝ) * U ^ (15 : ℕ) := by
    dsimp only [QB]
    have hl2_sub_pos : 0 < (l2 : ℝ) - (l1 : ℝ) := by
      have : (l1 : ℝ) < (l2 : ℝ) := by exact_mod_cast hl12
      linarith
    rw [abs_div, abs_of_pos (pow_pos hd0_pos 5), abs_mul, abs_of_nonneg (sq_nonneg b0),
      abs_of_pos (by positivity : 0 < 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ))]
    have hsub : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := by linarith
    have hl2p : (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 25 * U ^ (10 : ℕ) := by
      have := mul_le_mul hl2_hi hsub hl2_sub_pos.le (by positivity)
      linarith [show 5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ)) = 25 * U ^ (10 : ℕ) by ring]
    have hb02 : b0 ^ (2 : ℕ) ≤ 961 * Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg b0) hb0_abs 2
      rw [sq_abs, div_pow, mul_pow, show (31 : ℝ) ^ (2 : ℕ) = 961 by norm_num,
        show (Δ ^ (2 : ℕ)) ^ (2 : ℕ) = Δ ^ (4 : ℕ) by ring,
        show (Ω ^ (3 : ℕ)) ^ (2 : ℕ) = Ω ^ (6 : ℕ) by ring] at h1
      exact h1
    have hd5 : (D : ℝ) ^ (5 : ℕ) ≤ (d0 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 5
    have h1 : 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ) ≤
        12 * (l1 : ℝ) * (25 * U ^ (10 : ℕ)) * ((m : ℝ) * (a : ℝ)) * (961 * Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ)) / (D : ℝ) ^ (5 : ℕ) := by
      have hn1 : 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 12 * (l1 : ℝ) * (25 * U ^ (10 : ℕ)) := by
        have := mul_le_mul_of_nonneg_left hl2p (by positivity : 0 ≤ 12 * (l1 : ℝ)); linarith
      have hn2 := mul_le_mul (mul_le_mul_of_nonneg_right hn1 (by positivity : 0 ≤ (m : ℝ) * (a : ℝ))) hb02
        (sq_nonneg b0) (by positivity)
      have hrewL : 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) =
          (12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * ((m : ℝ) * (a : ℝ))) * b0 ^ (2 : ℕ) := by ring
      rw [hrewL]
      exact (div_le_div_of_nonneg_right hn2 (pow_pos hd0_pos 5).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 5) hd5)
    have hrew : 12 * (l1 : ℝ) * (25 * U ^ (10 : ℕ)) * ((m : ℝ) * (a : ℝ)) * (961 * Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ)) / (D : ℝ) ^ (5 : ℕ) =
        (300 * 961) * (l1 : ℝ) * U ^ (10 : ℕ) * (1 / Ω ^ (5 : ℕ)) := by
      rw [hm_eq, ha_eq, hD_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left hΩinv5 (by positivity : 0 ≤ (300 * 961 : ℝ) * (l1 : ℝ) * U ^ (10 : ℕ))
    linarith [show (300 * 961 : ℝ) * (l1 : ℝ) * U ^ (10 : ℕ) * U ^ (5 : ℕ) = 288300 * (l1 : ℝ) * U ^ (15 : ℕ) by ring,
      show (0 : ℝ) ≤ (l1 : ℝ) * U ^ (15 : ℕ) by positivity]
  have hQe1 : |Qoppa - Qmain| ≤ 1 := by
    have hrew : 10 ^ (13 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
        (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ)) =
        10 ^ (13 : ℕ) * U ^ (15 : ℕ) * (1 / Ω ^ (5 : ℕ)) / Δ := by
      rw [hma_D4]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew] at hQ_err
    have hnum : 10 ^ (13 : ℕ) * U ^ (15 : ℕ) * (1 / Ω ^ (5 : ℕ)) ≤ Δ := by
      have h1 := mul_le_mul_of_nonneg_left hΩinv5 (by positivity : 0 ≤ (10 ^ (13 : ℕ) : ℝ) * U ^ (15 : ℕ))
      have hU20 : U ^ (20 : ℕ) ≤ U ^ (80 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      linarith [hΔ_big, show (10 ^ (13 : ℕ) : ℝ) * U ^ (15 : ℕ) * U ^ (5 : ℕ) = 10 ^ (13 : ℕ) * U ^ (20 : ℕ) by ring]
    exact hQ_err.trans ((div_le_one hΔ_pos).mpr hnum)
  have hQf1 : |Qoppa - (fz : ℝ)| ≤ 1 := by
    have hrew : 4 * (l2 : ℝ) * H / (D : ℝ) ^ (2 : ℕ) = 4 * (l2 : ℝ) / (H * Δ ^ (2 : ℕ)) := by
      rw [hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
    rw [hrew] at hQ_close_f
    have hnum : 4 * (l2 : ℝ) ≤ H * Δ ^ (2 : ℕ) := by
      have hH1 : (1 : ℝ) ≤ H := by
        have h1 : (1 : ℝ) ≤ Δ ^ (2 : ℕ) := one_le_pow₀ (by linarith [one_le_pow₀ hU_ge1 (n := 80), hΔ_big])
        have h2 : (1 : ℝ) ≤ U ^ (50 : ℕ) := one_le_pow₀ hU_ge1
        have := mul_le_mul h1 h2 (by norm_num) (by positivity)
        linarith [hH_ge_Δ2]
      have hΔ1 : (1 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80), hΔ_big]
      have hΔ2 : Δ ≤ Δ ^ (2 : ℕ) := by have := mul_le_mul_of_nonneg_left hΔ1 hΔ_pos.le; linarith [sq Δ]
      have hU5 : U ^ (5 : ℕ) ≤ U ^ (80 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hmul := mul_le_mul hH1 hΔ2 hΔ_pos.le (by positivity)
      linarith [hΔ_big, hl2_hi]
    exact hQ_close_f.trans ((div_le_one (by positivity)).mpr hnum)
  have hnoise_small : |QB| + |Qoppa - Qmain| + |Qoppa - (fz : ℝ)| ≤ (1 : ℝ) / 8 * |QA| := by
    have hQA_U19 : (3 : ℝ) / 8 * (l1 : ℝ) * U ^ (19 : ℕ) ≤ |QA| := by
      have h1 := mul_le_mul_of_nonneg_left hΩ_ge_invU (by positivity : 0 ≤ (3 : ℝ) / 8 * (l1 : ℝ))
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hU_pos 20).le
      have hrew : (3 : ℝ) / 8 * (l1 : ℝ) * (1 / U) * U ^ (20 : ℕ) = (3 : ℝ) / 8 * (l1 : ℝ) * U ^ (19 : ℕ) := by
        field_simp [hU_pos.ne']; try ring
      rw [hrew] at h2; exact h2.trans hQA_V0
    have hU4 : (10 ^ (12 : ℕ) : ℝ) ≤ U ^ (4 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hU_ge1000 4
      norm_num at this ⊢; exact this
    have hstep := mul_le_mul_of_nonneg_left hU4 (by positivity : 0 ≤ (l1 : ℝ) * U ^ (15 : ℕ))
    have hrew : (l1 : ℝ) * U ^ (15 : ℕ) * U ^ (4 : ℕ) = (l1 : ℝ) * U ^ (19 : ℕ) := by ring
    have h1_le : (1 : ℝ) ≤ (l1 : ℝ) * U ^ (15 : ℕ) := by
      have := mul_le_mul hl1_ge1 (one_le_pow₀ hU_ge1 (n := 15)) (by norm_num) (by positivity)
      linarith
    linarith
  have hfz_lo : (1 : ℝ) / 4 * (l1 : ℝ) * Ω * U ^ (20 : ℕ) ≤ |(fz : ℝ)| := by
    have htri : |QA| ≤ |(fz : ℝ)| + |QB| + |Qoppa - Qmain| + |Qoppa - (fz : ℝ)| := by
      have h1 : QA = (fz : ℝ) + QB + (Qmain - Qoppa) + (Qoppa - (fz : ℝ)) := by
        rw [hQmain_def]; dsimp only [QA, QB]; try ring
      rw [h1]
      have ha1 := abs_add_le ((fz : ℝ) + QB + (Qmain - Qoppa)) (Qoppa - (fz : ℝ))
      have ha2 := abs_add_le ((fz : ℝ) + QB) (Qmain - Qoppa)
      have ha3 := abs_add_le (fz : ℝ) QB
      rw [abs_sub_comm Qmain Qoppa] at ha2
      linarith
    have h38 : (1 : ℝ) / 4 * (l1 : ℝ) * Ω * U ^ (20 : ℕ) ≤ (7 : ℝ) / 8 * |QA| := by
      have hpos : 0 ≤ (l1 : ℝ) * Ω * U ^ (20 : ℕ) := by positivity
      linarith [hQA_V0]
    linarith
  constructor
  · -- 100 * (c2 * (R0 / 40)^(-9/4)) * (R0 / 40) <= |a^2 * fz / 6|
    have hpow_comb : (R0 / 40) ^ (-(9 : ℝ) / 4) * (R0 / 40) = (40 : ℝ) ^ ((5 : ℝ) / 4) * R0 ^ (-(5 : ℝ) / 4) := by
      have h1 : (R0 / 40) ^ (-(9 : ℝ) / 4) * (R0 / 40) = (R0 / 40) ^ (-(5 : ℝ) / 4) := by
        rw [← Real.rpow_add_one (by positivity : R0 / 40 ≠ 0)]; norm_num
      rw [h1, Real.div_rpow hR0_pos.le (by norm_num), show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 40), div_inv_eq_mul, mul_comm]
    have h40_le : (40 : ℝ) ^ ((5 : ℝ) / 4) ≤ 105 := by
      by_contra hlt
      have hlt' : (105 : ℝ) < (40 : ℝ) ^ ((5 : ℝ) / 4) := not_le.mp hlt
      have h4 := pow_lt_pow_left₀ hlt' (by norm_num) (by norm_num : 4 ≠ 0)
      have hrhs : ((40 : ℝ) ^ ((5 : ℝ) / 4)) ^ (4 : ℕ) = (40 : ℝ) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hrhs] at h4; norm_num at h4
    have hCma_R0 : Cma * R0 ^ (-(5 : ℝ) / 4) = Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
      have hCma_eq : Cma = R0 ^ ((1 : ℝ) / 4) * (D : ℝ) := by
        rw [hCma_def]
        have hma3 : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) = R0 * (D : ℝ) ^ (4 : ℕ) := by
          rw [hR0_def]; field_simp [hD_rpos.ne']
        rw [hma3, Real.mul_rpow hR0_pos.le (by positivity), ← Real.rpow_natCast (D : ℝ) 4,
          ← Real.rpow_mul hD_rpos.le]; norm_num
      rw [hCma_eq, mul_right_comm, ← Real.rpow_add hR0_pos]
      have hneg1 : ((1 : ℝ) / 4 + -(5 : ℝ) / 4) = -1 := by norm_num
      rw [hneg1, Real.rpow_neg_one, inv_mul_eq_div, hD_eq, hR0_eq]
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    have hlhs_le : 100 * (c2 * (R0 / 40) ^ (-(9 : ℝ) / 4)) * (R0 / 40) ≤
        35000 * (l1 : ℝ) * U ^ (10 : ℕ) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) := by
      have hl2_sub_pos : 0 < (l2 : ℝ) - (l1 : ℝ) := by
        have : (l1 : ℝ) < (l2 : ℝ) := by exact_mod_cast hl12
        linarith
      have hl2p : (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 25 * U ^ (10 : ℕ) := by
        have hsub : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := by linarith
        have := mul_le_mul hl2_hi hsub hl2_sub_pos.le (by positivity)
        linarith [show 5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ)) = 25 * U ^ (10 : ℕ) by ring]
      have hrew : 100 * (c2 * (R0 / 40) ^ (-(9 : ℝ) / 4)) * (R0 / 40) =
          (100 / 8) * (l1 : ℝ) * ((l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) *
            ((40 : ℝ) ^ ((5 : ℝ) / 4) * (Cma * R0 ^ (-(5 : ℝ) / 4))) := by
        calc
          100 * (c2 * (R0 / 40) ^ (-(9 : ℝ) / 4)) * (R0 / 40)
              = (100 / 8) * (l1 : ℝ) * ((l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) *
                  (Cma * ((R0 / 40) ^ (-(9 : ℝ) / 4) * (R0 / 40))) := by rw [hc2_def]; try ring
          _ = _ := by rw [hpow_comb]; try ring
      rw [hrew, hCma_R0]
      have h1 := mul_le_mul hl2p h40_le (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)))
        (by positivity : 0 ≤ (100 / 8 : ℝ) * (l1 : ℝ))
      have hrhs : (100 / 8 : ℝ) * (l1 : ℝ) * (25 * U ^ (10 : ℕ) * 105 * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))) =
          ((65625 : ℝ) / 2) * (l1 : ℝ) * U ^ (10 : ℕ) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) := by ring
      linarith [show (0 : ℝ) ≤ (l1 : ℝ) * U ^ (10 : ℕ) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) by positivity]
    have hrhs_ge : (1 : ℝ) / 24 * (l1 : ℝ) * Δ ^ (2 : ℕ) * Ω ^ (3 : ℕ) * U ^ (20 : ℕ) ≤
        |(a : ℝ) ^ (2 : ℕ) * (fz : ℝ) / 6| := by
      rw [abs_div, abs_mul, abs_of_pos (pow_pos ha_rpos 2), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfz_lo (pow_pos ha_rpos 2).le) (by norm_num : (0 : ℝ) ≤ 6)
      have hrew : (a : ℝ) ^ (2 : ℕ) * ((1 : ℝ) / 4 * (l1 : ℝ) * Ω * U ^ (20 : ℕ)) / 6 =
          (1 : ℝ) / 24 * (l1 : ℝ) * Δ ^ (2 : ℕ) * Ω ^ (3 : ℕ) * U ^ (20 : ℕ) := by
        rw [ha_eq, mul_pow]; try ring
      linarith
    have hΩ6_ge : 1 / U ^ (6 : ℕ) ≤ Ω ^ (6 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_ge_invU 6; rwa [div_pow, one_pow] at this
    have hcomp : 35000 * (l1 : ℝ) * U ^ (10 : ℕ) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) ≤
        (1 : ℝ) / 24 * (l1 : ℝ) * Δ ^ (2 : ℕ) * Ω ^ (3 : ℕ) * U ^ (20 : ℕ) := by
      have hU4 : (35000 * 24 : ℝ) ≤ U ^ (4 : ℕ) := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hU_ge1000 4
        norm_num at this ⊢; linarith
      have h1 : 35000 * U ^ (10 : ℕ) / Ω ^ (3 : ℕ) ≤ (1 : ℝ) / 24 * Ω ^ (3 : ℕ) * U ^ (20 : ℕ) := by
        rw [div_le_iff₀ (pow_pos hΩ_pos 3)]
        have hstep := mul_le_mul hΩ6_ge hU4 (by norm_num) (by positivity)
        have hstep2 := mul_le_mul_of_nonneg_right hstep (pow_pos hU_pos 16).le
        have hrew1 : 1 / U ^ (6 : ℕ) * (35000 * 24) * U ^ (16 : ℕ) = 35000 * 24 * U ^ (10 : ℕ) := by
          field_simp [hU_pos.ne']; try ring
        have hrew2 : Ω ^ (6 : ℕ) * U ^ (4 : ℕ) * U ^ (16 : ℕ) = Ω ^ (3 : ℕ) * Ω ^ (3 : ℕ) * U ^ (20 : ℕ) := by ring
        rw [hrew1, hrew2] at hstep2; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (l1 : ℝ) * Δ ^ (2 : ℕ))
      linarith [show (l1 : ℝ) * Δ ^ (2 : ℕ) * (35000 * U ^ (10 : ℕ) / Ω ^ (3 : ℕ)) =
          35000 * (l1 : ℝ) * U ^ (10 : ℕ) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) by ring,
        show (l1 : ℝ) * Δ ^ (2 : ℕ) * ((1 : ℝ) / 24 * Ω ^ (3 : ℕ) * U ^ (20 : ℕ)) =
          (1 : ℝ) / 24 * (l1 : ℝ) * Δ ^ (2 : ℕ) * Ω ^ (3 : ℕ) * U ^ (20 : ℕ) by ring]
    exact (hlhs_le.trans hcomp).trans hrhs_ge
  · -- |fz| <= 100 * l1 * (H * Ω / Δ^3) * Vcut
    have htri : |(fz : ℝ)| ≤ |QA| + |QB| + |Qoppa - Qmain| + |Qoppa - (fz : ℝ)| := by
      have h1 : (fz : ℝ) = QA - QB + (Qoppa - Qmain) - (Qoppa - (fz : ℝ)) := by
        rw [hQmain_def]; dsimp only [QA, QB]; try ring
      have ha1 := abs_sub (QA - QB + (Qoppa - Qmain)) (Qoppa - (fz : ℝ))
      have ha2 := abs_add_le (QA - QB) (Qoppa - Qmain)
      have ha3 := abs_sub QA QB
      calc
        |(fz : ℝ)| = |QA - QB + (Qoppa - Qmain) - (Qoppa - (fz : ℝ))| := by conv_lhs => rw [h1]
        _ ≤ |QA| + |QB| + |Qoppa - Qmain| + |Qoppa - (fz : ℝ)| := by linarith

    linarith [hQA_hi, hnoise_small, show (0 : ℝ) ≤ (l1 : ℝ) * (H * Ω / Δ ^ (3 : ℕ)) * Vcut by positivity]

/-- Error bound `|Qoppa - Qmain|` helper for `qoppa_reduction_pointwise`. -/
private lemma qoppa_err_bound {m D a l1 l2 d0 : ℕ}
    {H U Δ Ω b0 b1 b2 v Vcut Qoppa Qmain : ℝ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hD_rpos : (0 : ℝ) < (D : ℝ)) (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hd0_ge : (D : ℝ) ≤ (d0 : ℝ))
    (hH_pos : 0 < H) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hΩ_hi : Ω ≤ U) (hΩ_inv : 1 / Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (ha_eq : (a : ℝ) = Δ * Ω)
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ 1)
    (hΔ_big : 10 ^ (18 : ℕ) * U ^ (80 : ℕ) ≤ Δ)
    (hb0_abs : |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb1_abs : |b1| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb2_abs : |b2| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hv_le : |v| ≤ Vcut) (hVcut_le : Vcut ≤ Δ * U ^ (5 : ℕ) / Ω ^ (3 : ℕ))
    (hQoppa_def : Qoppa = (l1 : ℝ) * (((m : ℝ) / (d0 : ℝ) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
        ((m : ℝ) / ((d0 : ℝ) + b2) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ) + b2) ^ (2 : ℕ))) -
      (l2 : ℝ) * (((m : ℝ) / (d0 : ℝ) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
        ((m : ℝ) / ((d0 : ℝ) + b1) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ) + b1) ^ (2 : ℕ))))
    (hrem1 : |(((m : ℝ) / (d0 : ℝ) ^ 2 - (m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ 2) -
        ((m : ℝ) / ((d0 : ℝ) + b1) ^ 2 - (m : ℝ) / ((d0 : ℝ) + (a : ℝ) + b1) ^ 2)) -
      (6 * (m : ℝ) * (a : ℝ) * b1 / (d0 : ℝ) ^ 4 - 12 * (m : ℝ) * (a : ℝ) * b1 * ((a : ℝ) + b1) / (d0 : ℝ) ^ 5)| ≤
      15000 * (m : ℝ) * |(a : ℝ)| * |b1| * (|(a : ℝ)| + |b1|) ^ (2 : ℕ) / (d0 : ℝ) ^ (6 : ℕ))
    (hrem2 : |(((m : ℝ) / (d0 : ℝ) ^ 2 - (m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ 2) -
        ((m : ℝ) / ((d0 : ℝ) + b2) ^ 2 - (m : ℝ) / ((d0 : ℝ) + (a : ℝ) + b2) ^ 2)) -
      (6 * (m : ℝ) * (a : ℝ) * b2 / (d0 : ℝ) ^ 4 - 12 * (m : ℝ) * (a : ℝ) * b2 * ((a : ℝ) + b2) / (d0 : ℝ) ^ 5)| ≤
      15000 * (m : ℝ) * |(a : ℝ)| * |b2| * (|(a : ℝ)| + |b2|) ^ (2 : ℕ) / (d0 : ℝ) ^ (6 : ℕ))
    (hQ_alg : (l1 : ℝ) * (6 * (m : ℝ) * (a : ℝ) * b2 / (d0 : ℝ) ^ 4 -
          12 * (m : ℝ) * (a : ℝ) * b2 * ((a : ℝ) + b2) / (d0 : ℝ) ^ 5) -
        (l2 : ℝ) * (6 * (m : ℝ) * (a : ℝ) * b1 / (d0 : ℝ) ^ 4 -
          12 * (m : ℝ) * (a : ℝ) * b1 * ((a : ℝ) + b1) / (d0 : ℝ) ^ 5) - Qmain =
        -12 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * ((a : ℝ) * v + 2 * (l2 : ℝ) * b0 * v + v ^ (2 : ℕ)) / (d0 : ℝ) ^ (5 : ℕ)) :
    |Qoppa - Qmain| ≤ 10 ^ (13 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
      (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ)) := by
  have hU_pos : 0 < U := by linarith
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by linarith
  let fval : ℝ → ℝ := fun x => (m : ℝ) / x ^ (2 : ℕ)
  -- Helper: a <= Δ^2 / Ω^3
  have ha_le_B : (a : ℝ) ≤ Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    rw [ha_eq, le_div_iff₀ (pow_pos hΩ_pos 3)]
    have hΩ4 : Ω ^ (4 : ℕ) ≤ Δ := by
      have h1 : Ω ^ (4 : ℕ) ≤ U ^ (80 : ℕ) :=
        (pow_le_pow_left₀ hΩ_pos.le hΩ_hi 4).trans (pow_le_pow_right₀ hU_ge1 (by omega))
      linarith [hΔ_big]
    have := mul_le_mul_of_nonneg_left hΩ4 hΔ_pos.le
    linarith [show Δ * Ω * Ω ^ (3 : ℕ) = Δ * Ω ^ (4 : ℕ) by ring, sq Δ]
  have hB_pos : 0 < U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by positivity
  have ha_le_UB : (a : ℝ) ≤ U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    have h1 : (1 : ℝ) ≤ U ^ (5 : ℕ) := one_le_pow₀ hU_ge1
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    linarith [show U ^ (5 : ℕ) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) = U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) by ring]
  have hrem_comb :
      |(l1 : ℝ) * (((fval (d0 : ℝ) - fval ((d0 : ℝ) + (a : ℝ))) -
          (fval ((d0 : ℝ) + b2) - fval ((d0 : ℝ) + (a : ℝ) + b2))) -
        (6 * (m : ℝ) * (a : ℝ) * b2 / (d0 : ℝ) ^ 4 -
          12 * (m : ℝ) * (a : ℝ) * b2 * ((a : ℝ) + b2) / (d0 : ℝ) ^ 5))| +
      |(l2 : ℝ) * (((fval (d0 : ℝ) - fval ((d0 : ℝ) + (a : ℝ))) -
          (fval ((d0 : ℝ) + b1) - fval ((d0 : ℝ) + (a : ℝ) + b1))) -
        (6 * (m : ℝ) * (a : ℝ) * b1 / (d0 : ℝ) ^ 4 -
          12 * (m : ℝ) * (a : ℝ) * b1 * ((a : ℝ) + b1) / (d0 : ℝ) ^ 5))| ≤
      10 ^ (12 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
        (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ)) := by
    have hbound_one : ∀ b : ℝ, |b| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) →
        15000 * (m : ℝ) * |(a : ℝ)| * |b| * (|(a : ℝ)| + |b|) ^ (2 : ℕ) / (d0 : ℝ) ^ (6 : ℕ) ≤
        10 ^ (11 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
          (Δ ^ (4 : ℕ) / H ^ (2 : ℕ) * U ^ (15 : ℕ) / Ω ^ (9 : ℕ)) := by
      intro b hb
      rw [abs_of_pos ha_rpos]
      have hs : (a : ℝ) + |b| ≤ 161 * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) := by
        have hrewb : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 160 * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) := by ring
        linarith
      have hs2 : ((a : ℝ) + |b|) ^ (2 : ℕ) ≤ 161 ^ (2 : ℕ) * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) ^ (2 : ℕ) := by
        have := pow_le_pow_left₀ (by positivity) hs 2; rwa [mul_pow] at this
      have hprod : |b| * ((a : ℝ) + |b|) ^ (2 : ℕ) ≤
          (160 * 161 ^ (2 : ℕ)) * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) ^ (3 : ℕ) := by
        have := mul_le_mul hb hs2 (by positivity) (by positivity)
        linarith [show (160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) *
            (161 ^ (2 : ℕ) * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) ^ (2 : ℕ)) =
            (160 * 161 ^ (2 : ℕ)) * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) ^ (3 : ℕ) by ring]
      have hd06 : (D : ℝ) ^ (6 : ℕ) ≤ (d0 : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 6
      have h1 : 15000 * (m : ℝ) * (a : ℝ) * |b| * ((a : ℝ) + |b|) ^ (2 : ℕ) / (d0 : ℝ) ^ (6 : ℕ) ≤
          15000 * (m : ℝ) * (a : ℝ) * ((160 * 161 ^ (2 : ℕ)) * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) ^ (3 : ℕ)) /
            (D : ℝ) ^ (6 : ℕ) := by
        have hnum := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 15000 * (m : ℝ) * (a : ℝ))
        rw [← mul_assoc (15000 * (m : ℝ) * (a : ℝ)) |b|] at hnum
        exact (div_le_div_of_nonneg_right hnum (pow_pos hd0_pos 6).le).trans
          (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 6) hd06)
      have hrew : 15000 * (m : ℝ) * (a : ℝ) * ((160 * 161 ^ (2 : ℕ)) * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) ^ (3 : ℕ)) /
            (D : ℝ) ^ (6 : ℕ) =
          (15000 * 160 * 161 ^ (2 : ℕ)) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
            (Δ ^ (4 : ℕ) / H ^ (2 : ℕ) * U ^ (15 : ℕ) / Ω ^ (9 : ℕ)) := by
        have hD6 : (D : ℝ) ^ (6 : ℕ) = (D : ℝ) ^ (4 : ℕ) * (H ^ (2 : ℕ) * Δ ^ (2 : ℕ)) := by
          calc
            (D : ℝ) ^ (6 : ℕ) = (D : ℝ) ^ (4 : ℕ) * (D : ℝ) ^ (2 : ℕ) := by ring
            _ = (D : ℝ) ^ (4 : ℕ) * (H * Δ) ^ (2 : ℕ) := by congr 1; rw [hD_eq]
            _ = (D : ℝ) ^ (4 : ℕ) * (H ^ (2 : ℕ) * Δ ^ (2 : ℕ)) := by rw [mul_pow]
        rw [hD6, div_pow, mul_pow]
        field_simp [hD_rpos.ne', hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
      rw [hrew] at h1
      have hconst : (15000 * 160 * 161 ^ (2 : ℕ) : ℝ) ≤ 10 ^ (11 : ℕ) := by norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity))
    have hb1_r := hrem1.trans (hbound_one b1 hb1_abs)
    have hb2_r := hrem2.trans (hbound_one b2 hb2_abs)
    have hl2_factor : (l2 : ℝ) * (Δ ^ (4 : ℕ) / H ^ (2 : ℕ) * U ^ (15 : ℕ) / Ω ^ (9 : ℕ)) ≤
        Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ) := by
      have hrew : (l2 : ℝ) * (Δ ^ (4 : ℕ) / H ^ (2 : ℕ) * U ^ (15 : ℕ) / Ω ^ (9 : ℕ)) =
          ((l2 : ℝ) * (Δ ^ (2 : ℕ) / H) / Ω ^ (3 : ℕ)) * (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ)) := by
        field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
      rw [hrew]
      have hfac : (l2 : ℝ) * (Δ ^ (2 : ℕ) / H) / Ω ^ (3 : ℕ) ≤ 1 := by
        have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
          have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
        have hU8 : U ^ (8 : ℕ) ≤ U ^ (50 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        have hprod : (l2 : ℝ) / Ω ^ (3 : ℕ) ≤ 5 * U ^ (50 : ℕ) := by
          rw [div_eq_mul_inv, ← one_div]
          have := mul_le_mul hl2_hi hΩinv3 (by positivity) (by positivity)
          linarith [show 5 * U ^ (5 : ℕ) * U ^ (3 : ℕ) = 5 * U ^ (8 : ℕ) by ring]
        have hmul := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)
        have hrew2 : (l2 : ℝ) * (Δ ^ (2 : ℕ) / H) / Ω ^ (3 : ℕ) = (l2 : ℝ) / Ω ^ (3 : ℕ) * (Δ ^ (2 : ℕ) / H) := by ring
        rw [hrew2]; linarith [hΔ2H_U]
      exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans (by rw [one_mul])
    have hl1_le_l2 : (l1 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl12.le
    rw [abs_mul, abs_mul, abs_of_pos hl1_rpos, abs_of_pos hl2_rpos]
    have h1 := (mul_le_mul hl1_le_l2 hb2_r (abs_nonneg _) hl2_rpos.le)
    have h2 := mul_le_mul_of_nonneg_left hb1_r hl2_rpos.le
    have hmul := mul_le_mul_of_nonneg_left hl2_factor (by positivity : 0 ≤ 10 ^ (11 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)))
    have hrew3 : (l2 : ℝ) * (10 ^ (11 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
        (Δ ^ (4 : ℕ) / H ^ (2 : ℕ) * U ^ (15 : ℕ) / Ω ^ (9 : ℕ))) =
        10 ^ (11 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
          ((l2 : ℝ) * (Δ ^ (4 : ℕ) / H ^ (2 : ℕ) * U ^ (15 : ℕ) / Ω ^ (9 : ℕ))) := by ring
    dsimp only [fval]
    have hnn_rhs : 0 ≤ ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) * (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ)) := by positivity
    have h11 : 10 ^ (11 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) * (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ)) =
        10 ^ (11 : ℕ) * (((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) * (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ))) := by ring
    have h12 : 10 ^ (12 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) * (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ)) =
        10 ^ (12 : ℕ) * (((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) * (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ))) := by ring
    linarith
  -- Also bound the O(l1 * m*a * (a*|v| + 2*l2*|b0|*|v| + v^2) / d0^5) term
  have hmid_err : |-12 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * ((a : ℝ) * v + 2 * (l2 : ℝ) * b0 * v + v ^ (2 : ℕ)) / (d0 : ℝ) ^ (5 : ℕ)| ≤
      10 ^ (12 : ℕ) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) *
        (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ)) := by
    rw [abs_div, abs_of_pos (pow_pos hd0_pos 5), abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_neg (by norm_num : (-12 : ℝ) < 0), neg_neg, abs_of_pos hl1_rpos, abs_of_pos hm_pos, abs_of_pos ha_rpos]
    have hv_ub : |v| ≤ Δ * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) := hv_le.trans hVcut_le
    have hsum_le : |(a : ℝ) * v + 2 * (l2 : ℝ) * b0 * v + v ^ (2 : ℕ)| ≤
        312 * U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ) := by
      have ht1 : |(a : ℝ) * v| ≤ U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ) := by
        rw [abs_mul, abs_of_pos ha_rpos]
        have := mul_le_mul ha_le_UB hv_ub (abs_nonneg v) (by positivity)
        linarith [show (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * (Δ * U ^ (5 : ℕ) / Ω ^ (3 : ℕ)) =
          U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ) by ring]
      have ht2 : |2 * (l2 : ℝ) * b0 * v| ≤ 310 * U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hl2_rpos]
        have h1 : 2 * (l2 : ℝ) * |b0| ≤ 310 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
          have := mul_le_mul hl2_hi hb0_abs (abs_nonneg b0) (by positivity)
          linarith [show 2 * (5 * U ^ (5 : ℕ) * (31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))) =
            310 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) by ring]
        have h2 := mul_le_mul h1 hv_ub (abs_nonneg v) (by positivity)
        linarith [show (310 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * (Δ * U ^ (5 : ℕ) / Ω ^ (3 : ℕ)) =
          310 * U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ) by ring]
      have ht3 : |v ^ (2 : ℕ)| ≤ U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ) := by
        rw [abs_pow]
        have h1 := pow_le_pow_left₀ (abs_nonneg v) hv_ub 2
        have hΔ2 : Δ ^ (2 : ℕ) ≤ Δ ^ (3 : ℕ) := by
          have h1 : (1 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80)]
          have := mul_le_mul_of_nonneg_left h1 (sq_nonneg Δ); linarith [show Δ ^ (2 : ℕ) * Δ = Δ ^ (3 : ℕ) by ring]
        rw [div_pow, mul_pow] at h1
        have h2 : Δ ^ (2 : ℕ) * (U ^ (5 : ℕ)) ^ (2 : ℕ) / (Ω ^ (3 : ℕ)) ^ (2 : ℕ) ≤
            U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ) := by
          have hstep := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΔ2 (by positivity : 0 ≤ U ^ (10 : ℕ)))
            (pow_pos hΩ_pos 6).le
          rw [show (U ^ (5 : ℕ)) ^ (2 : ℕ) = U ^ (10 : ℕ) by ring,
            show (Ω ^ (3 : ℕ)) ^ (2 : ℕ) = Ω ^ (6 : ℕ) by ring]
          linarith [show Δ ^ (2 : ℕ) * U ^ (10 : ℕ) / Ω ^ (6 : ℕ) = U ^ (10 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (6 : ℕ) by ring,
            show Δ ^ (3 : ℕ) * U ^ (10 : ℕ) / Ω ^ (6 : ℕ) = U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ) by ring]
        exact h1.trans h2
      calc
        |(a : ℝ) * v + 2 * (l2 : ℝ) * b0 * v + v ^ (2 : ℕ)|
            ≤ |(a : ℝ) * v + 2 * (l2 : ℝ) * b0 * v| + |v ^ (2 : ℕ)| := abs_add_le _ _
        _ ≤ |(a : ℝ) * v| + |2 * (l2 : ℝ) * b0 * v| + |v ^ (2 : ℕ)| := by linarith [abs_add_le ((a : ℝ) * v) (2 * (l2 : ℝ) * b0 * v)]
        _ ≤ 312 * U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ) := by
              linarith [show 310 * U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ) = 310 * (U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ)) by ring,
                show 312 * U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ) = 312 * (U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ)) by ring]
    have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
    have hd05 : (D : ℝ) ^ (5 : ℕ) ≤ (d0 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 5
    have h1 : 12 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * |(a : ℝ) * v + 2 * (l2 : ℝ) * b0 * v + v ^ (2 : ℕ)| / (d0 : ℝ) ^ (5 : ℕ) ≤
        12 * (5 * U ^ (5 : ℕ)) * (m : ℝ) * (a : ℝ) * (312 * U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ)) / (D : ℝ) ^ (5 : ℕ) := by
      have hnum1 : 12 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) ≤ 12 * (5 * U ^ (5 : ℕ)) * (m : ℝ) * (a : ℝ) := by
        have := mul_le_mul_of_nonneg_right hl1_le (by positivity : 0 ≤ (m : ℝ) * (a : ℝ)); linarith
      have hnum := mul_le_mul hnum1 hsum_le (abs_nonneg _) (by positivity)
      exact (div_le_div_of_nonneg_right hnum (pow_pos hd0_pos 5).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 5) hd05)
    have hrew : 12 * (5 * U ^ (5 : ℕ)) * (m : ℝ) * (a : ℝ) * (312 * U ^ (10 : ℕ) * Δ ^ (3 : ℕ) / Ω ^ (6 : ℕ)) / (D : ℝ) ^ (5 : ℕ) =
        (12 * 5 * 312) * ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) * (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ)) := by
      have hD5 : (D : ℝ) ^ (5 : ℕ) = (D : ℝ) ^ (4 : ℕ) * (H * Δ) := by
        rw [show (D : ℝ) ^ (5 : ℕ) = (D : ℝ) ^ (4 : ℕ) * (D : ℝ) by ring, hD_eq]
      rw [hD5]; field_simp [hD_rpos.ne', hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew] at h1
    have hconst : (12 * 5 * 312 : ℝ) ≤ 10 ^ (12 : ℕ) := by norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity))
  have hsplit : Qoppa - Qmain =
      ((l1 : ℝ) * (((fval (d0 : ℝ) - fval ((d0 : ℝ) + (a : ℝ))) -
          (fval ((d0 : ℝ) + b2) - fval ((d0 : ℝ) + (a : ℝ) + b2))) -
        (6 * (m : ℝ) * (a : ℝ) * b2 / (d0 : ℝ) ^ 4 -
          12 * (m : ℝ) * (a : ℝ) * b2 * ((a : ℝ) + b2) / (d0 : ℝ) ^ 5)) -
      (l2 : ℝ) * (((fval (d0 : ℝ) - fval ((d0 : ℝ) + (a : ℝ))) -
          (fval ((d0 : ℝ) + b1) - fval ((d0 : ℝ) + (a : ℝ) + b1))) -
        (6 * (m : ℝ) * (a : ℝ) * b1 / (d0 : ℝ) ^ 4 -
          12 * (m : ℝ) * (a : ℝ) * b1 * ((a : ℝ) + b1) / (d0 : ℝ) ^ 5))) +
      (-12 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * ((a : ℝ) * v + 2 * (l2 : ℝ) * b0 * v + v ^ (2 : ℕ)) / (d0 : ℝ) ^ (5 : ℕ)) := by
    rw [hQoppa_def]; linarith [hQ_alg]
  rw [hsplit]
  set E2 := (l1 : ℝ) * (((fval (d0 : ℝ) - fval ((d0 : ℝ) + (a : ℝ))) -
      (fval ((d0 : ℝ) + b2) - fval ((d0 : ℝ) + (a : ℝ) + b2))) -
    (6 * (m : ℝ) * (a : ℝ) * b2 / (d0 : ℝ) ^ 4 -
      12 * (m : ℝ) * (a : ℝ) * b2 * ((a : ℝ) + b2) / (d0 : ℝ) ^ 5))
  set E1 := (l2 : ℝ) * (((fval (d0 : ℝ) - fval ((d0 : ℝ) + (a : ℝ))) -
      (fval ((d0 : ℝ) + b1) - fval ((d0 : ℝ) + (a : ℝ) + b1))) -
    (6 * (m : ℝ) * (a : ℝ) * b1 / (d0 : ℝ) ^ 4 -
      12 * (m : ℝ) * (a : ℝ) * b1 * ((a : ℝ) + b1) / (d0 : ℝ) ^ 5))
  set Em := -12 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * ((a : ℝ) * v + 2 * (l2 : ℝ) * b0 * v + v ^ (2 : ℕ)) / (d0 : ℝ) ^ (5 : ℕ)
  have ha1 := abs_add_le (E2 - E1) Em
  have ha2 := abs_sub E2 E1
  have hnn : 0 ≤ ((m : ℝ) * (a : ℝ) / (D : ℝ) ^ (4 : ℕ)) * (Δ ^ (2 : ℕ) / H * U ^ (15 : ℕ) / Ω ^ (6 : ℕ)) := by positivity
  linarith

/-- Setup bounds on `Vcut, b1, b2` for `qoppa_reduction_pointwise` (explicit parameters). -/
private lemma qoppa_vcut_b12_setup {D l1 l2 d0 d1 d2 : ℕ}
    {H U Δ Ω b0 v Vcut b1 b2 : ℝ}
    (hD_rpos : (0 : ℝ) < (D : ℝ)) (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hd0_gt : D < d0) (hH_pos : 0 < H) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hΩ_hi : Ω ≤ U) (hΩ_inv : 1 / Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ)
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ 1)
    (hsqrtΔ_big : 10 ^ (9 : ℕ) * U ^ (40 : ℕ) ≤ Real.sqrt Δ)
    (hΔ_big : 10 ^ (18 : ℕ) * U ^ (80 : ℕ) ≤ Δ)
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ H)
    (hb0_def : b0 = ((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ))
    (hv_def : v = (d2 : ℝ) - ((d0 : ℝ) + (l2 : ℝ) * (((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ))))
    (hVcut_def : Vcut = Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ))
    (hb1_def : b1 = (d1 : ℝ) - (d0 : ℝ))
    (hb2_def : b2 = (d2 : ℝ) - (d0 : ℝ))
    (hb0_abs : |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hv_le : |v| ≤ Vcut) :
    Vcut ≤ Δ * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) ∧
    b1 = (l1 : ℝ) * b0 ∧ b2 = (l2 : ℝ) * b0 + v ∧
    |b1| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ∧
    |b2| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ∧
    160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ≤ (d0 : ℝ) / 4 := by
  have hU_pos : 0 < U := by linarith
  have hd0_ge : (D : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0_gt.le
  -- Show Vcut <= Δ * U^5 / Ω^3
  have hVcut_le : Vcut ≤ Δ * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) := by
    rw [hVcut_def]
    have hΩ3_le : Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 3
    have ht1 : Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) ≤ Δ * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) / 2 := by
      have hrew : Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) = (Δ ^ (2 : ℕ) / H * U ^ (26 : ℕ)) * (Δ * U ^ (2 : ℕ)) := by ring
      have h1 : Δ ^ (2 : ℕ) / H * U ^ (26 : ℕ) ≤ (1 : ℝ) / 2 := by
        have hU26 : U ^ (26 : ℕ) ≤ U ^ (50 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        have hmul := mul_le_mul_of_nonneg_left hU26 (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)
        linarith [hΔ2H_U]
      have h2 : Δ * U ^ (2 : ℕ) ≤ Δ * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) := by
        rw [le_div_iff₀ (pow_pos hΩ_pos 3)]
        have := mul_le_mul_of_nonneg_left hΩ3_le (by positivity : 0 ≤ Δ * U ^ (2 : ℕ))
        linarith [show Δ * U ^ (2 : ℕ) * U ^ (3 : ℕ) = Δ * U ^ (5 : ℕ) by ring]
      rw [hrew]
      have := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have ht2 : Real.sqrt Δ * U ^ (12 : ℕ) ≤ Δ * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (pow_pos hΩ_pos 3)]
      have hsq : Δ = Real.sqrt Δ * Real.sqrt Δ := (Real.mul_self_sqrt hΔ_pos.le).symm
      have h1 : 2 * U ^ (12 : ℕ) * Ω ^ (3 : ℕ) ≤ Real.sqrt Δ * U ^ (5 : ℕ) := by
        have hU15 : 2 * U ^ (12 : ℕ) * Ω ^ (3 : ℕ) ≤ 2 * U ^ (15 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hΩ3_le (by positivity : 0 ≤ 2 * U ^ (12 : ℕ))
          linarith [show 2 * U ^ (12 : ℕ) * U ^ (3 : ℕ) = 2 * U ^ (15 : ℕ) by ring]
        have hU40 : 2 * U ^ (15 : ℕ) ≤ 10 ^ (9 : ℕ) * U ^ (40 : ℕ) * U ^ (5 : ℕ) := by
          have : U ^ (15 : ℕ) ≤ U ^ (45 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
          linarith [show U ^ (40 : ℕ) * U ^ (5 : ℕ) = U ^ (45 : ℕ) by ring, pow_pos hU_pos 15]
        have hmul := mul_le_mul_of_nonneg_right hsqrtΔ_big (pow_pos hU_pos 5).le
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg Δ)
      linarith [show Real.sqrt Δ * (2 * U ^ (12 : ℕ) * Ω ^ (3 : ℕ)) = Real.sqrt Δ * U ^ (12 : ℕ) * 2 * Ω ^ (3 : ℕ) by ring,
        show Real.sqrt Δ * (Real.sqrt Δ * U ^ (5 : ℕ)) = (Real.sqrt Δ * Real.sqrt Δ) * U ^ (5 : ℕ) by ring,
        show (Real.sqrt Δ * Real.sqrt Δ) * U ^ (5 : ℕ) = Δ * U ^ (5 : ℕ) by rw [← hsq]]
    linarith
  -- Now apply Fab_remainder_bound to b1 := d1 - d0 = l1 * b0 and b2 := d2 - d0 = l2 * b0 + v
  have hb1_eq : b1 = (l1 : ℝ) * b0 := by rw [hb1_def, hb0_def]; field_simp [hl1_rpos.ne']
  have hb2_eq : b2 = (l2 : ℝ) * b0 + v := by rw [hb2_def, hv_def, hb0_def]; try ring
  have hb1_abs : |b1| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    rw [hb1_eq, abs_mul, abs_of_pos hl1_rpos]
    have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
    have := mul_le_mul hl1_le hb0_abs (abs_nonneg b0) (by positivity)
    have h155 : 5 * U ^ (5 : ℕ) * (31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) =
        155 * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) := by ring
    have h160 : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) =
        160 * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) := by ring
    linarith [show (0 : ℝ) ≤ U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) by positivity]
  have hb2_abs : |b2| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    rw [hb2_eq]
    have h1 : |(l2 : ℝ) * b0| ≤ 155 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
      rw [abs_mul, abs_of_pos hl2_rpos]
      have := mul_le_mul hl2_hi hb0_abs (abs_nonneg b0) (by positivity)
      linarith [show 5 * U ^ (5 : ℕ) * (31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) =
        155 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) by ring]
    have h2 : |v| ≤ U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
      have hΔ1 : Δ ≤ Δ ^ (2 : ℕ) := by
        have h1 : (1 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80)]
        have := mul_le_mul_of_nonneg_left h1 hΔ_pos.le; linarith [sq Δ]
      have hstep : Δ * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) ≤ U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
        refine div_le_div_of_nonneg_right ?_ (pow_pos hΩ_pos 3).le
        have := mul_le_mul_of_nonneg_right hΔ1 (pow_pos hU_pos 5).le; linarith
      exact (hv_le.trans hVcut_le).trans hstep
    exact (abs_add_le _ _).trans (by
      have h155 : 155 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 155 * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) := by ring
      have h160 : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 160 * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) := by ring
      linarith [show (0 : ℝ) ≤ U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) by positivity])
  have hb_small_d0 : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ≤ (d0 : ℝ) / 4 := by
    have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
    have h1 : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ≤ 160 * U ^ (8 : ℕ) * Δ ^ (2 : ℕ) := by
      rw [div_eq_mul_inv, ← one_div]
      have := mul_le_mul_of_nonneg_left hΩinv3 (by positivity : 0 ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ))
      linarith [show 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) * U ^ (3 : ℕ) = 160 * U ^ (8 : ℕ) * Δ ^ (2 : ℕ) by ring]
    have h2 : 160 * U ^ (8 : ℕ) * Δ ^ (2 : ℕ) ≤ (D : ℝ) / 4 := by
      rw [hD_eq]
      have hU8 : U ^ (8 : ℕ) ≤ U ^ (50 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hΔ2 : Δ ≤ Δ ^ (2 : ℕ) := by
        have h1 : (1 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80)]
        have := mul_le_mul_of_nonneg_left h1 hΔ_pos.le; linarith [sq Δ]
      have hstep : 640 * U ^ (8 : ℕ) * Δ ≤ H := by
        have hmul := mul_le_mul hU8 hΔ2 hΔ_pos.le (by positivity)
        linarith [hH_ge_Δ2]
      have := mul_le_mul_of_nonneg_right hstep hΔ_pos.le
      linarith
    linarith
  exact ⟨hVcut_le, hb1_eq, hb2_eq, hb1_abs, hb2_abs, hb_small_d0⟩

/-- Setup bounds on `u0, b0, b0_mod, Vcut, b1, b2` for `qoppa_reduction_pointwise` (explicit parameters). -/
private lemma qoppa_u0_b0_setup {m D a l1 l2 r d0 d1 d2 : ℕ}
    {H U Δ Ω R0 Cma u0 b0 b0_mod v Vcut b1 b2 : ℝ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hD_rpos : (0 : ℝ) < (D : ℝ)) (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hl1 : 1 ≤ l1) (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hd0_gt : D < d0) (hH_pos : 0 < H) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hR0_pos : 0 < R0) (hCma_pos : 0 < Cma) (hu0_pos : 0 < u0) (hr_pos : (0 : ℝ) < (r : ℝ))
    (hΩ_hi : Ω ≤ U) (hΩ_inv : 1 / Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (hR0_def : R0 = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ))
    (hR0_eq : R0 = H * Ω ^ (3 : ℕ) / Δ)
    (hCma_def : Cma = ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4))
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ 1)
    (hsqrtΔ_big : 10 ^ (9 : ℕ) * U ^ (40 : ℕ) ≤ Real.sqrt Δ)
    (hΔ_big : 10 ^ (18 : ℕ) * U ^ (80 : ℕ) ≤ Δ)
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ H)
    (hr_lo : R0 / 40 ≤ (r : ℝ)) (hr_hi : (r : ℝ) ≤ 2 * R0)
    (hu0_def : u0 = ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4))
    (hb0_def : b0 = ((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ))
    (hb0_mod_def : b0_mod = -(1 : ℝ) / 4 * u0 / (r : ℝ))
    (hv_def : v = (d2 : ℝ) - ((d0 : ℝ) + (l2 : ℝ) * (((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ))))
    (hVcut_def : Vcut = Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ))
    (hb1_def : b1 = (d1 : ℝ) - (d0 : ℝ))
    (hb2_def : b2 = (d2 : ℝ) - (d0 : ℝ))
    (hv_le : |v| ≤ Vcut)
    (hd0_ap : |(d0 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ))
    (hd1_ap : |(d1 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r + l1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ)) :
    u0 ^ (4 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ) ∧
    (D : ℝ) / 2 ≤ u0 ∧ u0 ≤ 3 * (D : ℝ) ∧
    |b0 - b0_mod| ≤ 61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) ∧
    |b0_mod| ≤ 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ∧
    |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ∧
    Vcut ≤ Δ * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) ∧
    b1 = (l1 : ℝ) * b0 ∧ b2 = (l2 : ℝ) * b0 + v ∧
    |b1| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ∧
    |b2| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ∧
    160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ≤ (d0 : ℝ) / 4 := by
  have hU_pos : 0 < U := by linarith
  have hd0_ge : (D : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0_gt.le
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by linarith
  let ufun : ℝ → ℝ := fun t => ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / t) ^ ((1 : ℝ) / 4)
  have hufun_eq : ∀ t : ℝ, 0 < t → ufun t = Cma * t ^ (-(1 : ℝ) / 4) := by
    intro t ht
    dsimp only [ufun]; rw [hCma_def]
    rw [Real.div_rpow (by positivity) ht.le, show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by norm_num,
      Real.rpow_neg ht.le, div_eq_mul_inv]
  -- Bounds on u0 := ufun r: D/2 <= u0 <= 3*D
  have hu0_pow4 : u0 ^ (4 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ) := by
    rw [hu0_def]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hu0_lo : (D : ℝ) / 2 ≤ u0 := by
    have h4 : ((D : ℝ) / 2) ^ (4 : ℕ) ≤ u0 ^ (4 : ℕ) := by
      rw [hu0_pow4, le_div_iff₀ hr_pos]
      have hma3 : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) = R0 * (D : ℝ) ^ (4 : ℕ) := by
        rw [hR0_def]; field_simp [hD_rpos.ne']
      rw [hma3]
      have h1 := mul_le_mul_of_nonneg_left hr_hi (by positivity : 0 ≤ ((D : ℝ) / 2) ^ (4 : ℕ))
      linarith [show ((D : ℝ) / 2) ^ (4 : ℕ) * (2 * R0) = R0 * (D : ℝ) ^ (4 : ℕ) / 8 by ring,
        show (0 : ℝ) ≤ R0 * (D : ℝ) ^ (4 : ℕ) by positivity]
    by_contra hlt
    have hlt' : u0 < (D : ℝ) / 2 := not_le.mp hlt
    have := pow_lt_pow_left₀ hlt' hu0_pos.le (by norm_num : 4 ≠ 0)
    linarith
  have hu0_hi : u0 ≤ 3 * (D : ℝ) := by
    have h4 : u0 ^ (4 : ℕ) ≤ (3 * (D : ℝ)) ^ (4 : ℕ) := by
      rw [hu0_pow4, div_le_iff₀ hr_pos]
      have hma3 : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) = R0 * (D : ℝ) ^ (4 : ℕ) := by
        rw [hR0_def]; field_simp [hD_rpos.ne']
      rw [hma3]
      have h1 := mul_le_mul_of_nonneg_left hr_lo (by positivity : 0 ≤ (3 * (D : ℝ)) ^ (4 : ℕ))
      linarith [show (3 * (D : ℝ)) ^ (4 : ℕ) * (R0 / 40) = 81 / 40 * (R0 * (D : ℝ) ^ (4 : ℕ)) by ring,
        show (0 : ℝ) ≤ R0 * (D : ℝ) ^ (4 : ℕ) by positivity]
    by_contra hlt
    have hlt' : 3 * (D : ℝ) < u0 := not_le.mp hlt
    have := pow_lt_pow_left₀ hlt' (by positivity) (by norm_num : 4 ≠ 0)
    linarith
  -- Approximate b0 := (d1 - d0) / l1 by b0_mod := -u0 / (4 * r)
  have hb0_mod_eq : b0_mod = -(1 : ℝ) / 4 * Cma * (r : ℝ) ^ (-(5 : ℝ) / 4) := by
    rw [hb0_mod_def, hu0_def]
    rw [show ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) = Cma * (r : ℝ) ^ (-(1 : ℝ) / 4) from hufun_eq (r : ℝ) hr_pos]
    have hpow : (r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ) = (r : ℝ) ^ (-(5 : ℝ) / 4) := by
      have h1 : (r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ) = (r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_sub hr_pos]; norm_num
    rw [mul_div_assoc, mul_div_assoc, hpow]; ring
  have hb0_err : |b0 - b0_mod| ≤ 61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) := by
    have hsec := u_secant_approx hCma_pos hr_pos hl1_rpos
    have huf1 : ufun ((r + l1 : ℕ) : ℝ) = Cma * ((r : ℝ) + (l1 : ℝ)) ^ (-(1 : ℝ) / 4) := by
      rw [Nat.cast_add]; exact hufun_eq _ (by linarith)
    have huf0 : ufun (r : ℝ) = Cma * (r : ℝ) ^ (-(1 : ℝ) / 4) := hufun_eq _ hr_pos
    rw [← huf1, ← huf0, ← hb0_mod_eq] at hsec
    have hsec_le : (5 : ℝ) / 16 * (l1 : ℝ) * Cma * (r : ℝ) ^ (-(9 : ℝ) / 4) ≤
        1000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) := by
      have hrew : Cma * (r : ℝ) ^ (-(9 : ℝ) / 4) = u0 / (r : ℝ) ^ (2 : ℕ) := by
        rw [hu0_def, show ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) = Cma * (r : ℝ) ^ (-(1 : ℝ) / 4) from hufun_eq (r : ℝ) hr_pos, mul_div_assoc]
        congr 1
        rw [← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_sub hr_pos]; norm_num
      have h1 : (5 : ℝ) / 16 * (l1 : ℝ) * (Cma * (r : ℝ) ^ (-(9 : ℝ) / 4)) ≤
          1500 * (l1 : ℝ) * (D : ℝ) / R0 ^ (2 : ℕ) := by
        rw [hrew]
        have hr2 : (R0 / 40) ^ (2 : ℕ) ≤ (r : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hr_lo 2
        have hdiv : u0 / (r : ℝ) ^ (2 : ℕ) ≤ 3 * (D : ℝ) / (R0 / 40) ^ (2 : ℕ) :=
          (div_le_div_of_nonneg_right hu0_hi (pow_pos hr_pos 2).le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hr2)
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (5 : ℝ) / 16 * (l1 : ℝ))
        have hrhs : (5 : ℝ) / 16 * (l1 : ℝ) * (3 * (D : ℝ) / (R0 / 40) ^ (2 : ℕ)) =
            1500 * (l1 : ℝ) * (D : ℝ) / R0 ^ (2 : ℕ) := by field_simp [hR0_pos.ne']; try ring
        linarith
      have h2 : 1500 * (l1 : ℝ) * (D : ℝ) / R0 ^ (2 : ℕ) ≤ 1000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) := by
        rw [hD_eq, hR0_eq]
        have hrew2 : 1500 * (l1 : ℝ) * (H * Δ) / (H * Ω ^ (3 : ℕ) / Δ) ^ (2 : ℕ) =
            (1500 * (l1 : ℝ) ^ (2 : ℕ) * (Δ ^ (2 : ℕ) / H) / Ω ^ (3 : ℕ)) * (Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ))) := by
          field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hl1_rpos.ne']; try ring
        rw [hrew2]
        have hfac : 1500 * (l1 : ℝ) ^ (2 : ℕ) * (Δ ^ (2 : ℕ) / H) / Ω ^ (3 : ℕ) ≤ 1000 := by
          have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
          have hl12_le : (l1 : ℝ) ^ (2 : ℕ) ≤ 25 * U ^ (10 : ℕ) := by
            have := pow_le_pow_left₀ hl1_rpos.le hl1_le 2
            linarith [show (5 * U ^ (5 : ℕ)) ^ (2 : ℕ) = 25 * U ^ (10 : ℕ) by ring]
          have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
            have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
          have hU13 : U ^ (13 : ℕ) ≤ U ^ (50 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
          have hprod : 1500 * (l1 : ℝ) ^ (2 : ℕ) / Ω ^ (3 : ℕ) ≤ 37500 * U ^ (50 : ℕ) := by
            rw [div_eq_mul_inv, ← one_div]
            have h1 := mul_le_mul hl12_le hΩinv3 (by positivity) (by positivity)
            have hrew3 : 25 * U ^ (10 : ℕ) * U ^ (3 : ℕ) = 25 * U ^ (13 : ℕ) := by ring
            have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1500)
            linarith
          have hmul := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)
          have hrew4 : 1500 * (l1 : ℝ) ^ (2 : ℕ) * (Δ ^ (2 : ℕ) / H) / Ω ^ (3 : ℕ) =
              1500 * (l1 : ℝ) ^ (2 : ℕ) / Ω ^ (3 : ℕ) * (Δ ^ (2 : ℕ) / H) := by ring
          rw [hrew4]; linarith [hΔ2H_U]
        have hmul := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)))
        linarith [show 1000 * (Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ))) = 1000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) by ring]
      linarith [show (5 : ℝ) / 16 * (l1 : ℝ) * Cma * (r : ℝ) ^ (-(9 : ℝ) / 4) =
        (5 : ℝ) / 16 * (l1 : ℝ) * (Cma * (r : ℝ) ^ (-(9 : ℝ) / 4)) by ring]
    have hdiff1 : |b0 - (ufun ((r + l1 : ℕ) : ℝ) - ufun (r : ℝ)) / (l1 : ℝ)| ≤
        60000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) := by
      have hrew : b0 - (ufun ((r + l1 : ℕ) : ℝ) - ufun (r : ℝ)) / (l1 : ℝ) =
          (((d1 : ℝ) + (a : ℝ) / 2 - ufun ((r + l1 : ℕ) : ℝ)) -
           ((d0 : ℝ) + (a : ℝ) / 2 - ufun (r : ℝ))) / (l1 : ℝ) := by
        rw [hb0_def]; try ring
      rw [hrew, abs_div, abs_of_pos hl1_rpos]
      have hnum := (abs_sub _ _).trans (add_le_add hd1_ap hd0_ap)
      have hdiv := div_le_div_of_nonneg_right hnum hl1_rpos.le
      have hrhs : (30000 * Δ / Ω ^ (3 : ℕ) + 30000 * Δ / Ω ^ (3 : ℕ)) / (l1 : ℝ) =
          60000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) := by field_simp [hl1_rpos.ne', hΩ_pos.ne']; try ring
      linarith
    have htri : |b0 - b0_mod| ≤ |b0 - (ufun ((r + l1 : ℕ) : ℝ) - ufun (r : ℝ)) / (l1 : ℝ)| +
        |(ufun ((r + l1 : ℕ) : ℝ) - ufun (r : ℝ)) / (l1 : ℝ) - b0_mod| := by
      have := abs_add_le (b0 - (ufun ((r + l1 : ℕ) : ℝ) - ufun (r : ℝ)) / (l1 : ℝ))
        ((ufun ((r + l1 : ℕ) : ℝ) - ufun (r : ℝ)) / (l1 : ℝ) - b0_mod)
      rw [show (b0 - (ufun ((r + l1 : ℕ) : ℝ) - ufun (r : ℝ)) / (l1 : ℝ)) +
        ((ufun ((r + l1 : ℕ) : ℝ) - ufun (r : ℝ)) / (l1 : ℝ) - b0_mod) = b0 - b0_mod by ring] at this
      exact this
    have hadd61 : 60000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) + 1000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) =
        61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) := by ring
    linarith
  have hb0_mod_abs : |b0_mod| ≤ 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    rw [hb0_mod_def]
    rw [abs_div, abs_mul, abs_of_neg (by norm_num : -(1 : ℝ) / 4 < 0), abs_of_pos hu0_pos,
      abs_of_pos hr_pos]
    have h1 : (1 : ℝ) / 4 * u0 / (r : ℝ) ≤ (1 : ℝ) / 4 * (3 * (D : ℝ)) / (R0 / 40) :=
      (div_le_div_of_nonneg_right (by linarith) hr_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hr_lo)
    have hrhs : (1 : ℝ) / 4 * (3 * (D : ℝ)) / (R0 / 40) = 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
      rw [hD_eq, hR0_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    linarith
  have hb0_abs : |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    have h1 : 61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) ≤ Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
      have hl1_ge : (1 : ℝ) ≤ (l1 : ℝ) := by exact_mod_cast hl1
      have hΔ61 : 61000 ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80)]
      rw [div_le_div_iff₀ (by positivity) (pow_pos hΩ_pos 3)]
      have hmul : 61000 * Δ ≤ Δ ^ (2 : ℕ) * (l1 : ℝ) := by
        have hstep : 61000 * Δ ≤ Δ * Δ := mul_le_mul_of_nonneg_right hΔ61 hΔ_pos.le
        have hstep2 : Δ ^ (2 : ℕ) ≤ Δ ^ (2 : ℕ) * (l1 : ℝ) := le_mul_of_one_le_right (sq_nonneg Δ) hl1_ge
        linarith [sq Δ]
      have := mul_le_mul_of_nonneg_right hmul (pow_pos hΩ_pos 3).le
      linarith
    have htri := abs_add_le (b0 - b0_mod) b0_mod
    rw [sub_add_cancel] at htri
    have hadd31 : 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) + Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by ring
    linarith
  obtain ⟨hVcut_le, hb1_eq, hb2_eq, hb1_abs, hb2_abs, hb_small_d0⟩ :=
    qoppa_vcut_b12_setup (H := H) (U := U) (Δ := Δ) (Ω := Ω) (b0 := b0) (v := v) (Vcut := Vcut) (b1 := b1) (b2 := b2)
      hD_rpos hl1_rpos hl2_rpos hl12 hd0_gt hH_pos hU_ge1 hΔ_pos hΩ_pos hΩ_hi hΩ_inv hl2_hi hD_eq
      hΔ2H_U hsqrtΔ_big hΔ_big hH_ge_Δ2 hb0_def hv_def hVcut_def hb1_def hb2_def hb0_abs hv_le
  exact ⟨hu0_pow4, hu0_lo, hu0_hi, hb0_err, hb0_mod_abs, hb0_abs, hVcut_le, hb1_eq, hb2_eq, hb1_abs, hb2_abs, hb_small_d0⟩

/-- Range and `u_approx_d` setup for `qoppa_reduction_pointwise` (explicit parameters). -/
private lemma qoppa_r_ap_setup {m D a l1 l2 r d0 d1 : ℕ}
    {H U Δ Ω R0 : ℝ}
    (hm : 100 ≤ m) (hD_pos : 1 ≤ D) (ha_pos : 1 ≤ a) (hl12 : l1 < l2)
    (hd0_gt : D < d0) (hd0_le : d0 ≤ 2 * D) (hd1_gt : D < d1) (hd1_le : d1 ≤ 2 * D)
    (hH_pos : 0 < H) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω) (hR0_pos : 0 < R0)
    (hH_def : H = (m : ℝ) ^ ((1 : ℝ) / 5))
    (hΔ_def : Δ = (D : ℝ) / H)
    (hR0_def : R0 = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ))
    (hΩ_hi : Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (ha_eq : (a : ℝ) = Δ * Ω) (hR0_eq : R0 = H * Ω ^ (3 : ℕ) / Δ)
    (hΔ_big : 10 ^ (18 : ℕ) * U ^ (80 : ℕ) ≤ Δ)
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ H)
    (hR0_big : 10 ^ (10 : ℕ) * U ^ (40 : ℕ) ≤ R0)
    (ha_le_D4 : 4 * (a : ℝ) ≤ (D : ℝ))
    (hΔ_small : 10 / Δ ≤ R0 / 100)
    (hc0 : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)| ≤ 10 / Δ)
    (hc1 : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l1 : ℕ) : ℝ)| ≤ 10 / Δ) :
    R0 / 40 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R0 ∧
    |(d0 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ) ∧
    |(d1 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r + l1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hRa_range : ∀ d : ℕ, D < d → d ≤ 2 * D →
      R0 / 25 ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) ∧
      (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) ≤ R0 := by
    intro d hdg hdl
    have hd_ge : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdg.le
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd_le : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hdl
    rw [hR0_def]
    constructor
    · have hden : (d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ) ≤ 25 * (D : ℝ) ^ (4 : ℕ) := by
        have h1 : (d : ℝ) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) hd_le 2; linarith
        have h2 : ((d : ℝ) + (a : ℝ)) ^ 2 ≤ (5 * (D : ℝ) / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
      rw [div_div, mul_comm ((D : ℝ) ^ 4) 25]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    · have hden : (D : ℝ) ^ (4 : ℕ) ≤ (d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ) := by
        have h1 : (D : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ hD_rpos.le hd_ge 2
        have h2 : (D : ℝ) ^ 2 ≤ ((d : ℝ) + (a : ℝ)) ^ 2 := pow_le_pow_left₀ hD_rpos.le (by linarith) 2
        have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hr_lo : R0 / 40 ≤ (r : ℝ) := by linarith [(hRa_range d0 hd0_gt hd0_le).1, (abs_le.mp hc0).2]
  have hr_hi : (r : ℝ) ≤ 2 * R0 := by linarith [(hRa_range d0 hd0_gt hd0_le).2, (abs_le.mp hc0).1]
  have hrl1_lo : R0 / 40 ≤ ((r + l1 : ℕ) : ℝ) := by push_cast; linarith
  have hrl1_hi : ((r + l1 : ℕ) : ℝ) ≤ 4 * R0 := by
    push_cast
    have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
    have hU5 : U ^ (5 : ℕ) ≤ U ^ (40 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    linarith [hR0_big]
  have hu_err_bound : 28000 * (D : ℝ) / (R0 * Δ) + (a : ℝ) ^ (2 : ℕ) / (4 * (D : ℝ)) ≤
      30000 * Δ / Ω ^ (3 : ℕ) := by
    have ht1 : (D : ℝ) / (R0 * Δ) = Δ / Ω ^ (3 : ℕ) := by
      rw [hD_eq, hR0_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']
    have ht2 : (a : ℝ) ^ (2 : ℕ) / (4 * (D : ℝ)) ≤ Δ / Ω ^ (3 : ℕ) := by
      rw [ha_eq, hD_eq, mul_pow]
      have hrew : Δ ^ 2 * Ω ^ 2 / (4 * (H * Δ)) = Δ * Ω ^ 2 / (4 * H) := by
        field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
      rw [hrew, div_le_div_iff₀ (by positivity) (pow_pos hΩ_pos 3)]
      have hΩ5 : Ω ^ (5 : ℕ) ≤ U ^ (50 : ℕ) :=
        (pow_le_pow_left₀ hΩ_pos.le hΩ_hi 5).trans (pow_le_pow_right₀ hU_ge1 (by omega))
      have hΔ1 : (1 : ℝ) ≤ Δ ^ (2 : ℕ) := one_le_pow₀ (by linarith [one_le_pow₀ hU_ge1 (n := 80)])
      have hH_ge : Ω ^ (5 : ℕ) ≤ 4 * H := by
        have := mul_le_mul hΔ1 hΩ5 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 10 ^ (10 : ℕ))
        linarith [hH_ge_Δ2, pow_pos hΩ_pos 5]
      have hmul := mul_le_mul_of_nonneg_left hH_ge hΔ_pos.le
      linarith [show Δ * Ω ^ 2 * Ω ^ 3 = Δ * Ω ^ 5 by ring]
    have hpos : 0 < Δ / Ω ^ (3 : ℕ) := by positivity
    linarith [show 28000 * (D : ℝ) / (R0 * Δ) = 28000 * ((D : ℝ) / (R0 * Δ)) by ring,
      show 30000 * Δ / Ω ^ (3 : ℕ) = 30000 * (Δ / Ω ^ (3 : ℕ)) by ring]
  have hΔ_eq_raw : Δ = (D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5) := by rw [hΔ_def, hH_def]
  have hd0_ap : |(d0 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ) := by
    have h1 := u_approx_d (ρ := (r : ℝ)) hm1 hD_pos ha_pos hd0_gt hd0_le ha_le_D4
      (by rwa [← hR0_def]) (by rw [← hR0_def]; linarith) (by rwa [← hΔ_eq_raw, ← hR0_def]) (by rwa [← hΔ_eq_raw])
    rw [← hR0_def, ← hΔ_eq_raw] at h1
    exact h1.trans hu_err_bound
  have hd1_ap : |(d1 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r + l1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ) := by
    have h1 := u_approx_d (ρ := ((r + l1 : ℕ) : ℝ)) hm1 hD_pos ha_pos hd1_gt hd1_le ha_le_D4
      (by rwa [← hR0_def]) (by rwa [← hR0_def]) (by rwa [← hΔ_eq_raw, ← hR0_def]) (by rwa [← hΔ_eq_raw])
    rw [← hR0_def, ← hΔ_eq_raw] at h1
    exact h1.trans hu_err_bound
  exact ⟨hr_lo, hr_hi, hd0_ap, hd1_ap⟩

/-- Integer approximation `|Qoppa - fz| <= 4 * l2 * H / D^2` helper for `qoppa_reduction_pointwise`. -/
private lemma qoppa_close_f_bound {m D a l1 l2 d0 d1 d2 : ℕ}
    {H b1 b2 Qoppa : ℝ}
    (hD_pos : 1 ≤ D) (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hd0_gt : D < d0) (hd1_gt : D < d1) (hd2_gt : D < d2)
    (hH_def : H = (m : ℝ) ^ ((1 : ℝ) / 5))
    (hb1_def : b1 = (d1 : ℝ) - (d0 : ℝ)) (hb2_def : b2 = (d2 : ℝ) - (d0 : ℝ))
    (hQoppa_def : Qoppa = (l1 : ℝ) * (((m : ℝ) / (d0 : ℝ) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
        ((m : ℝ) / ((d0 : ℝ) + b2) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ) + b2) ^ (2 : ℕ))) -
      (l2 : ℝ) * (((m : ℝ) / (d0 : ℝ) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
        ((m : ℝ) / ((d0 : ℝ) + b1) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ) + b1) ^ (2 : ℕ))))
    (hhits : ∀ d ∈ ({d0, d0 + a, d1, d1 + a, d2, d2 + a} : Finset ℕ),
      ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊) :
    ∃ fz : ℤ, |Qoppa - (fz : ℝ)| ≤ 4 * (l2 : ℝ) * H / (D : ℝ) ^ (2 : ℕ) := by
  have hmem6 : ∀ x ∈ ({d0, d0 + a, d1, d1 + a, d2, d2 + a} : Finset ℕ),
      ∃ q : ℕ, 0 ≤ (q : ℝ) - (m : ℝ) / (x : ℝ) ^ (2 : ℕ) ∧
        (q : ℝ) - (m : ℝ) / (x : ℝ) ^ (2 : ℕ) ≤ H / (D : ℝ) ^ (2 : ℕ) := by
    intro x hx
    have hhit := hhits x hx
    have hx_gt : D < x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [hH_def]
    exact hit_approx_H1 hD_pos hx_gt hhit
  rcases hmem6 d0 (by simp) with ⟨q0, hq0_lo, hq0_hi⟩
  rcases hmem6 (d0 + a) (by simp) with ⟨q0a, hq0a_lo, hq0a_hi⟩
  rcases hmem6 d1 (by simp) with ⟨q1, hq1_lo, hq1_hi⟩
  rcases hmem6 (d1 + a) (by simp) with ⟨q1a, hq1a_lo, hq1a_hi⟩
  rcases hmem6 d2 (by simp) with ⟨q2, hq2_lo, hq2_hi⟩
  rcases hmem6 (d2 + a) (by simp) with ⟨q2a, hq2a_lo, hq2a_hi⟩
  refine ⟨(l1 : ℤ) * (((q0 : ℤ) - (q0a : ℤ)) - ((q2 : ℤ) - (q2a : ℤ))) -
    (l2 : ℤ) * (((q0 : ℤ) - (q0a : ℤ)) - ((q1 : ℤ) - (q1a : ℤ))), ?_⟩
  have hd0b1 : (d0 : ℝ) + b1 = (d1 : ℝ) := by rw [hb1_def]; ring
  have hd0b2 : (d0 : ℝ) + b2 = (d2 : ℝ) := by rw [hb2_def]; ring
  have hd0ab1 : (d0 : ℝ) + (a : ℝ) + b1 = ((d1 + a : ℕ) : ℝ) := by rw [hb1_def]; push_cast; ring
  have hd0ab2 : (d0 : ℝ) + (a : ℝ) + b2 = ((d2 + a : ℕ) : ℝ) := by rw [hb2_def]; push_cast; ring
  have hd0a : (d0 : ℝ) + (a : ℝ) = ((d0 + a : ℕ) : ℝ) := by push_cast; rfl
  set e0 := (q0 : ℝ) - (m : ℝ) / (d0 : ℝ) ^ 2
  set e0a := (q0a : ℝ) - (m : ℝ) / ((d0 + a : ℕ) : ℝ) ^ 2
  set e1 := (q1 : ℝ) - (m : ℝ) / (d1 : ℝ) ^ 2
  set e1a := (q1a : ℝ) - (m : ℝ) / ((d1 + a : ℕ) : ℝ) ^ 2
  set e2 := (q2 : ℝ) - (m : ℝ) / (d2 : ℝ) ^ 2
  set e2a := (q2a : ℝ) - (m : ℝ) / ((d2 + a : ℕ) : ℝ) ^ 2
  have hrew : Qoppa - (((l1 : ℤ) * (((q0 : ℤ) - (q0a : ℤ)) - ((q2 : ℤ) - (q2a : ℤ))) -
        (l2 : ℤ) * (((q0 : ℤ) - (q0a : ℤ)) - ((q1 : ℤ) - (q1a : ℤ))) : ℤ) : ℝ) =
      -((l1 : ℝ) * ((e0 - e0a) - (e2 - e2a)) - (l2 : ℝ) * ((e0 - e0a) - (e1 - e1a))) := by
    rw [hQoppa_def, hd0b1, hd0b2, hd0ab1, hd0ab2, hd0a]
    dsimp only [e0, e0a, e1, e1a, e2, e2a]
    push_cast; ring
  rw [hrew, abs_neg]
  set Mε := H / (D : ℝ) ^ (2 : ℕ)
  have h1 : |(e0 - e0a) - (e2 - e2a)| ≤ 2 * Mε := by rw [abs_le]; constructor <;> linarith
  have h2 : |(e0 - e0a) - (e1 - e1a)| ≤ 2 * Mε := by rw [abs_le]; constructor <;> linarith
  have hl1_le_l2 : (l1 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl12.le
  calc
    |(l1 : ℝ) * ((e0 - e0a) - (e2 - e2a)) - (l2 : ℝ) * ((e0 - e0a) - (e1 - e1a))|
        ≤ |(l1 : ℝ) * ((e0 - e0a) - (e2 - e2a))| + |(l2 : ℝ) * ((e0 - e0a) - (e1 - e1a))| := abs_sub _ _
    _ = (l1 : ℝ) * |(e0 - e0a) - (e2 - e2a)| + (l2 : ℝ) * |(e0 - e0a) - (e1 - e1a)| := by
          rw [abs_mul, abs_mul, abs_of_pos hl1_rpos, abs_of_pos hl2_rpos]
    _ ≤ (l2 : ℝ) * (2 * Mε) + (l2 : ℝ) * (2 * Mε) := by
          have ha1 := mul_le_mul hl1_le_l2 h1 (abs_nonneg _) hl2_rpos.le
          have ha2 := mul_le_mul_of_nonneg_left h2 hl2_rpos.le
          linarith
    _ = 4 * (l2 : ℝ) * H / (D : ℝ) ^ (2 : ℕ) := by dsimp only [Mε]; ring

/-- Core approximation for `R1.H1`: every `r` in the small/medium defect set produces an integer `f`
    with `‖c1(f)/r + c2/r^(9/4)‖ <= δ`, plus explicit bounds on `|f|` in both subranges. -/
private lemma qoppa_reduction_pointwise {m D a l1 l2 r d0 d1 d2 : ℕ}
    (hm : 100 ≤ m) (hD_pos : 1 ≤ D) (ha_pos : 1 ≤ a) (hl1 : 1 ≤ l1) (hl12 : l1 < l2)
    (hH_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 5))
    (hU_ge1000 : 1000 ≤ (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hΔ_lo : (m : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hΔ_hi : (D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ))
    (ha_lo : ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) / ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ ((3 : ℝ) / 4) ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) * (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hl2_hi : (l2 : ℝ) ≤ 5 * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (5 : ℕ))
    (hsmall1 : 10 ^ (10 : ℕ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (40 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / 200))
    (hsmall2 : 10 ^ (10 : ℕ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (50 : ℕ) ≤ (Real.log (m : ℝ)) ^ (260 : ℕ))
    (hd0_gt : D < d0) (hd0_le : d0 ≤ 2 * D)
    (hd1_gt : D < d1) (hd1_le : d1 ≤ 2 * D)
    (hd2_gt : D < d2) (hd2_le : d2 ≤ 2 * D)
    (hhits : ∀ d ∈ ({d0, d0 + a, d1, d1 + a, d2, d2 + a} : Finset ℕ),
      ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊)
    (hc0 : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)| ≤
      10 / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)))
    (hc1 : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l1 : ℕ) : ℝ)| ≤
      10 / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)))
    (hc2 : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l2 : ℕ) : ℝ)| ≤
      10 / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)))
    (hv_le : |(d2 : ℝ) - ((d0 : ℝ) + (l2 : ℝ) * (((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ)))| ≤
      ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) / (m : ℝ) ^ ((1 : ℝ) / 5) *
        ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (28 : ℕ) +
      Real.sqrt ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (12 : ℕ)) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)
    let Δ : ℝ := (D : ℝ) / H
    let Ω : ℝ := (a : ℝ) / Δ
    let R0 : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)
    let v : ℝ := (d2 : ℝ) - ((d0 : ℝ) + (l2 : ℝ) * (((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ)))
    let V0 : ℝ := Δ ^ (3 : ℕ) / H * U ^ (20 : ℕ)
    let Vcut : ℝ := Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ)
    let c2 : ℝ := (1 : ℝ) / 8 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
      ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
    let δ : ℝ := Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ)
    R0 / 40 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R0 ∧
    ∃ f : ℤ, ∃ k : ℤ,
      |((a : ℝ) ^ (2 : ℕ) * (f : ℝ) / 6) * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (k : ℝ)| ≤ δ ∧
      (|v| ≤ V0 → |(f : ℝ)| ≤ U ^ (28 : ℕ)) ∧
      (V0 < |v| →
        100 * (c2 * (R0 / 40) ^ (-(9 : ℝ) / 4)) * (R0 / 40) ≤ |(a : ℝ) ^ (2 : ℕ) * (f : ℝ) / 6| ∧
        |(f : ℝ)| ≤ 100 * (l1 : ℝ) * (H * Ω / Δ ^ (3 : ℕ)) * Vcut) := by
  intro H U Δ Ω R0 v V0 Vcut c2 δ
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hl1_rpos : (0 : ℝ) < (l1 : ℝ) := by exact_mod_cast hl1
  have hl2_rpos : (0 : ℝ) < (l2 : ℝ) := by exact_mod_cast (by omega : 0 < l2)
  have hU_pos : 0 < U := by linarith
  have hU_ge1 : 1 ≤ U := by linarith
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  have hΩ_pos : 0 < Ω := div_pos ha_rpos hΔ_pos
  have hR0_pos : 0 < R0 := by dsimp only [R0]; positivity
  obtain ⟨hΩ_lo, hΩ_hi, hΩ_inv, hD_eq, ha_eq, hm_eq, hR0_eq, hΔ2H_U,
    hsqrtΔ_big, hΔ_big, hH_ge_Δ2, hR0_big, ha_le_D4, hΔ_small⟩ :=
    h1_scale_bounds (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0) hm hD_pos ha_pos rfl rfl rfl rfl rfl hU_ge1000 hΔ_lo hΔ_hi ha_lo ha_hi hsmall1 hsmall2
  obtain ⟨hr_lo, hr_hi, hd0_ap, hd1_ap⟩ :=
    qoppa_r_ap_setup (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0)
      hm hD_pos ha_pos hl12 hd0_gt hd0_le hd1_gt hd1_le hH_pos hU_ge1 hΔ_pos hΩ_pos hR0_pos
      rfl rfl rfl hΩ_hi hl2_hi hD_eq ha_eq hR0_eq hΔ_big hH_ge_Δ2 hR0_big ha_le_D4 hΔ_small hc0 hc1
  refine ⟨hr_lo, hr_hi, ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  set Cma : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
  have hCma_pos : 0 < Cma := Real.rpow_pos_of_pos (by positivity) _
  let ufun : ℝ → ℝ := fun t => ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / t) ^ ((1 : ℝ) / 4)
  have hufun_eq : ∀ t : ℝ, 0 < t → ufun t = Cma * t ^ (-(1 : ℝ) / 4) := by
    intro t ht
    dsimp only [ufun, Cma]
    rw [Real.div_rpow (by positivity) ht.le, show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by norm_num,
      Real.rpow_neg ht.le, div_eq_mul_inv]
  set u0 : ℝ := ufun (r : ℝ)
  have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos (by positivity) _
  set b0 : ℝ := ((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ)
  set b0_mod : ℝ := -(1 : ℝ) / 4 * u0 / (r : ℝ)
  set b1 : ℝ := (d1 : ℝ) - (d0 : ℝ)
  set b2 : ℝ := (d2 : ℝ) - (d0 : ℝ)
  have hd0_ge : (D : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0_gt.le
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by linarith
  obtain ⟨hu0_pow4, hu0_lo, hu0_hi, hb0_err, hb0_mod_abs, hb0_abs, hVcut_le, hb1_eq, hb2_eq, hb1_abs, hb2_abs, hb_small_d0⟩ :=
    qoppa_u0_b0_setup (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0) (Cma := Cma) (u0 := u0) (b0 := b0) (b0_mod := b0_mod) (v := v) (Vcut := Vcut) (b1 := b1) (b2 := b2)
      hm_pos hD_rpos ha_rpos hl1 hl1_rpos hl2_rpos hl12 hd0_gt hH_pos hU_ge1 hΔ_pos hΩ_pos
      hR0_pos hCma_pos hu0_pos hr_pos hΩ_hi hΩ_inv hl2_hi hD_eq rfl hR0_eq rfl
      hΔ2H_U hsqrtΔ_big hΔ_big hH_ge_Δ2 hr_lo hr_hi rfl rfl rfl rfl rfl rfl rfl hv_le hd0_ap hd1_ap
  have ha_abs_d0 : |(a : ℝ)| ≤ (d0 : ℝ) / 4 := by rw [abs_of_pos ha_rpos]; linarith
  have hrem1 := Fab_remainder_bound hm_pos hd0_pos ha_abs_d0 (hb1_abs.trans hb_small_d0)
  have hrem2 := Fab_remainder_bound hm_pos hd0_pos ha_abs_d0 (hb2_abs.trans hb_small_d0)
  -- Define Qoppa and extract nearest integer f
  let fval : ℝ → ℝ := fun x => (m : ℝ) / x ^ (2 : ℕ)
  set Qoppa : ℝ := (l1 : ℝ) * ((fval (d0 : ℝ) - fval ((d0 : ℝ) + (a : ℝ))) -
      (fval ((d0 : ℝ) + b2) - fval ((d0 : ℝ) + (a : ℝ) + b2))) -
    (l2 : ℝ) * ((fval (d0 : ℝ) - fval ((d0 : ℝ) + (a : ℝ))) -
      (fval ((d0 : ℝ) + b1) - fval ((d0 : ℝ) + (a : ℝ) + b1)))
  obtain ⟨fz, hQ_close_f⟩ := qoppa_close_f_bound (H := H) (b1 := b1) (b2 := b2) (Qoppa := Qoppa)
    hD_pos hl1_rpos hl2_rpos hl12 hd0_gt hd1_gt hd2_gt rfl rfl rfl rfl hhits
  set kz : ℤ := (l1 : ℤ) * ((d2 : ℤ) - (d0 : ℤ)) - (l2 : ℤ) * ((d1 : ℤ) - (d0 : ℤ))
  have hkz_eq : (kz : ℝ) = (l1 : ℝ) * v := by
    dsimp only [kz, v]; push_cast; field_simp [hl1_rpos.ne']; try ring
  -- Combine Fab_remainder_bound for Qoppa:
  -- Qoppa_main := 6 * l1 * m * a * v / d0^4 - 12 * l1 * l2 * (l2 - l1) * m * a * b0^2 / d0^5
  set Qmain : ℝ := 6 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * v / (d0 : ℝ) ^ (4 : ℕ) -
    12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ)
  have hQ_alg : (l1 : ℝ) * (6 * (m : ℝ) * (a : ℝ) * b2 / (d0 : ℝ) ^ 4 -
        12 * (m : ℝ) * (a : ℝ) * b2 * ((a : ℝ) + b2) / (d0 : ℝ) ^ 5) -
      (l2 : ℝ) * (6 * (m : ℝ) * (a : ℝ) * b1 / (d0 : ℝ) ^ 4 -
        12 * (m : ℝ) * (a : ℝ) * b1 * ((a : ℝ) + b1) / (d0 : ℝ) ^ 5) - Qmain =
      -12 * (l1 : ℝ) * (m : ℝ) * (a : ℝ) * ((a : ℝ) * v + 2 * (l2 : ℝ) * b0 * v + v ^ (2 : ℕ)) / (d0 : ℝ) ^ (5 : ℕ) := by
    dsimp only [Qmain]
    rw [hb1_eq, hb2_eq]
    field_simp [hd0_pos.ne']
    ring
  have hQ_err := qoppa_err_bound (H := H) (U := U) (Δ := Δ) (Ω := Ω) (b0 := b0) (b1 := b1) (b2 := b2) (v := v) (Vcut := Vcut) (Qoppa := Qoppa) (Qmain := Qmain) hm_pos hD_rpos ha_rpos hl1_rpos hl2_rpos hl12 hd0_ge hH_pos hU_ge1 hΔ_pos hΩ_pos hΩ_hi hΩ_inv hl2_hi hD_eq ha_eq hΔ2H_U hΔ_big hb0_abs hb1_abs hb2_abs hv_le hVcut_le rfl hrem1 hrem2 hQ_alg
  -- Delegate the 3 conclusions to modular helpers
  refine ⟨fz, kz, ?_, ?_, ?_⟩
  · exact qoppa_concl1 (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0) (Cma := Cma) (u0 := u0) (b0 := b0) (b0_mod := b0_mod) (v := v) (Vcut := Vcut) (Qoppa := Qoppa) (Qmain := Qmain) (c2 := c2) (δ := δ) hm_pos hD_rpos ha_rpos hl1_rpos hl2_rpos hl12 hr_pos hd0_ge hd0_le
      hH_pos hU_ge1000 hΔ_pos hΩ_pos hCma_pos hu0_pos hΩ_hi hΩ_inv hl2_hi
      hD_eq ha_eq hm_eq hΔ2H_U hsqrtΔ_big hΔ_big hH_ge_Δ2 rfl rfl rfl rfl
      (hufun_eq (r : ℝ) hr_pos) hu0_pow4 hu0_lo hu0_hi rfl hd0_ap hb0_err hb0_mod_abs hb0_abs
      hv_le hkz_eq hQ_close_f hQ_err
  · exact qoppa_concl2 (H := H) (U := U) (Δ := Δ) (Ω := Ω) (b0 := b0) (v := v) (V0 := V0) (Qoppa := Qoppa) (Qmain := Qmain) hm_pos hD_rpos ha_rpos hl1_rpos hl2_rpos hl12 hd0_ge
      hH_pos hU_ge1000 hΔ_pos hΩ_pos hΩ_hi hΩ_inv hl2_hi hD_eq ha_eq hm_eq
      hΔ_big hH_ge_Δ2 rfl rfl hb0_abs hQ_close_f hQ_err
  · exact qoppa_concl3 (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0) (Cma := Cma) (b0 := b0) (v := v) (V0 := V0) (Vcut := Vcut) (Qoppa := Qoppa) (Qmain := Qmain) (c2 := c2) hm_pos hD_rpos ha_rpos hl1 hl1_rpos hl2_rpos hl12 hd0_ge hd0_le
      hH_pos hU_ge1000 hΔ_pos hΩ_pos hR0_pos hΩ_inv hl2_hi hD_eq ha_eq hm_eq
      rfl hR0_eq rfl hΔ_big hH_ge_Δ2 rfl rfl rfl hb0_abs hv_le hQ_close_f hQ_err

/-- Elementary harmonic sum bound `∑_{k=1}^N 1/k <= 1 + log N`. -/
private lemma harmonic_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hstep := ih hn1
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
      rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h1
      have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hn1_pos.ne']; try ring
      rw [hsub] at h1
      linarith [show -(1 : ℝ) / ((n + 1 : ℕ) : ℝ) = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) by ring]
    linarith

/-- Non-stationary fractional-part bound for `c1 * r⁻¹ + c2 * r^(-9/4)` when `100 * T2 * R1 <= |c1|`. -/
private lemma subrange2_single_f_bound {R1 R2 c1 c2 δ : ℝ} {S : Finset ℕ}
    (hR1 : 1 ≤ R1) (hR12 : R1 ≤ R2)
    (hc2 : 0 < c2) (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 2)
    (hdom : 100 * (c2 * R1 ^ (-(9 : ℝ) / 4)) * R1 ≤ |c1|)
    (hS : ∀ r ∈ S, R1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ R2 ∧
      ∃ k : ℤ, |c1 * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (k : ℝ)| ≤ δ) :
    (S.card : ℝ) ≤ 4 * |c1| / R1 + 16 * (R2 ^ (2 : ℕ) / R1) * δ + 3 + 12 * δ * R2 ^ (2 : ℕ) / |c1| := by
  have hR1_pos : 0 < R1 := by linarith
  have hR2_pos : 0 < R2 := by linarith
  set T2 : ℝ := c2 * R1 ^ (-(9 : ℝ) / 4)
  have hT2_pos : 0 < T2 := by dsimp only [T2]; positivity
  have hc1_pos : 0 < |c1| := lt_of_lt_of_le (by positivity) hdom
  let φ : ℝ → ℝ := fun t => c1 * t⁻¹ + c2 * t ^ (-(9 : ℝ) / 4)
  let φ' : ℝ → ℝ := fun t => -c1 * t ^ (-(2 : ℝ)) - (9 : ℝ) / 4 * c2 * t ^ (-(13 : ℝ) / 4)
  have hφ_deriv : ∀ t ∈ Set.Icc R1 R2, HasDerivAt φ (φ' t) t :=
    fun t ht => hasDerivAt_two_monomial c1 c2 t (by linarith [ht.1])
  have hterm2_le : ∀ t ∈ Set.Icc R1 R2, (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4) ≤ |c1| / 2 := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht54 : t ^ (-(5 : ℝ) / 4) ≤ R1 ^ (-(5 : ℝ) / 4) := by
      rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_neg hR1_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hR1_pos _) (Real.rpow_le_rpow hR1_pos.le ht.1 (by norm_num))
    have hR1_54 : R1 ^ (-(5 : ℝ) / 4) = R1 ^ (-(9 : ℝ) / 4) * R1 := by
      rw [← Real.rpow_add_one hR1_pos.ne']; norm_num
    have h1 := mul_le_mul_of_nonneg_left ht54 (by positivity : 0 ≤ (9 : ℝ) / 4 * c2)
    rw [hR1_54] at h1
    have hrew : (9 : ℝ) / 4 * c2 * (R1 ^ (-(9 : ℝ) / 4) * R1) = (9 : ℝ) / 4 * (T2 * R1) := by
      dsimp only [T2]; try ring
    linarith
  set F : ℝ := |c1| / (2 * R2 ^ (2 : ℕ))
  have hF_pos : 0 < F := by dsimp only [F]; positivity
  have hmono : (∀ t ∈ Set.Icc R1 R2, F ≤ φ' t) ∨ (∀ t ∈ Set.Icc R1 R2, φ' t ≤ -F) := by
    rcases le_or_gt 0 c1 with hc1_nn | hc1_neg
    · right
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [show φ' t = (-c1 - (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4)) / t ^ (2 : ℕ) from deriv_eq_g_div_sq c1 c2 t ht_pos]
      have hnum : c1 / 2 ≤ c1 + (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4) := by
        have : 0 ≤ (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4) := by positivity
        linarith
      have hc1_eq : |c1| = c1 := abs_of_nonneg hc1_nn
      have ht2 : t ^ (2 : ℕ) ≤ R2 ^ (2 : ℕ) := pow_le_pow_left₀ ht_pos.le ht.2 2
      have hdiv : |c1| / (2 * R2 ^ (2 : ℕ)) ≤ (c1 + (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4)) / t ^ (2 : ℕ) := by
        rw [hc1_eq]
        have h1 : c1 / (2 * R2 ^ (2 : ℕ)) ≤ c1 / (2 * t ^ (2 : ℕ)) :=
          div_le_div_of_nonneg_left hc1_nn (by positivity) (by linarith)
        have h2 : c1 / (2 * t ^ (2 : ℕ)) = (c1 / 2) / t ^ (2 : ℕ) := by ring
        exact h1.trans (h2 ▸ div_le_div_of_nonneg_right hnum (pow_pos ht_pos 2).le)
      have hneg : (-c1 - (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4)) / t ^ (2 : ℕ) =
          -((c1 + (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4)) / t ^ (2 : ℕ)) := by ring
      dsimp only [F]; linarith
    · left
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [show φ' t = (-c1 - (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4)) / t ^ (2 : ℕ) from deriv_eq_g_div_sq c1 c2 t ht_pos]
      have hc1_eq : |c1| = -c1 := abs_of_neg hc1_neg
      have hnum : |c1| / 2 ≤ -c1 - (9 : ℝ) / 4 * c2 * t ^ (-(5 : ℝ) / 4) := by
        have := hterm2_le t ht; linarith
      have ht2 : t ^ (2 : ℕ) ≤ R2 ^ (2 : ℕ) := pow_le_pow_left₀ ht_pos.le ht.2 2
      dsimp only [F]
      have h1 : |c1| / (2 * R2 ^ (2 : ℕ)) ≤ |c1| / (2 * t ^ (2 : ℕ)) :=
        div_le_div_of_nonneg_left hc1_pos.le (by positivity) (by linarith)
      have h2 : |c1| / (2 * t ^ (2 : ℕ)) = (|c1| / 2) / t ^ (2 : ℕ) := by ring
      exact h1.trans (h2 ▸ div_le_div_of_nonneg_right hnum (pow_pos ht_pos 2).le)
  have hvar : |φ R2 - φ R1| ≤ 4 * |c1| / R1 := by
    have hT2_le : T2 ≤ |c1| / R1 := by
      rw [le_div_iff₀ hR1_pos]; linarith [show 0 < T2 * R1 by positivity]
    have h1 : |c1 * R2⁻¹| ≤ |c1| / R1 := by
      rw [abs_mul, abs_inv, abs_of_pos hR2_pos, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hc1_pos.le hR1_pos hR12
    have h2 : |c1 * R1⁻¹| = |c1| / R1 := by rw [abs_mul, abs_inv, abs_of_pos hR1_pos, div_eq_mul_inv]
    have h3 : c2 * R2 ^ (-(9 : ℝ) / 4) ≤ T2 := by
      dsimp only [T2]
      refine mul_le_mul_of_nonneg_left ?_ hc2.le
      rw [show -(9 : ℝ) / 4 = -((9 : ℝ) / 4) by norm_num, Real.rpow_neg hR2_pos.le, Real.rpow_neg hR1_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hR1_pos _) (Real.rpow_le_rpow hR1_pos.le hR12 (by norm_num))
    have hφ2 : |φ R2| ≤ 2 * (|c1| / R1) := by
      dsimp only [φ]
      exact (abs_add_le _ _).trans (by rw [abs_of_pos (show 0 < c2 * R2 ^ (-(9 : ℝ) / 4) by positivity)]; linarith)
    have hφ1 : |φ R1| ≤ 2 * (|c1| / R1) := by
      dsimp only [φ]
      exact (abs_add_le _ _).trans (by rw [h2, abs_of_pos (show 0 < c2 * R1 ^ (-(9 : ℝ) / 4) by positivity)]; dsimp only [T2] at hT2_le; linarith)
    exact (abs_sub _ _).trans (by linarith [show 4 * |c1| / R1 = 4 * (|c1| / R1) by ring])
  have hcrude := crude_frac_bound hF_pos (by positivity) hδ0 hδ1 hφ_deriv hmono hvar hS
  have hexp : (4 * |c1| / R1 + 3) * (1 + 2 * δ / F) =
      4 * |c1| / R1 + 16 * (R2 ^ (2 : ℕ) / R1) * δ + 3 + 12 * δ * R2 ^ (2 : ℕ) / |c1| := by
    dsimp only [F]; field_simp [hR1_pos.ne', hR2_pos.ne', hc1_pos.ne']; try ring
  linarith

/-- Uniform fiber bound for Subrange 1 (modular helper). -/
private lemma h1_subrange1_fiber_bound {m a : ℕ} {H U Δ Ω R0 R1 R2 c2 δ T2 : ℝ}
    {Sf : Finset ℕ} {f : ℤ}
    (hm : 100 ≤ m) (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hH_pos : 0 < H) (hU_pos : 0 < U) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΔ_ge1 : (1 : ℝ) ≤ Δ)
    (hΩ_pos : 0 < Ω) (hR0_pos : 0 < R0) (hc2_pos : 0 < c2) (hδ_pos : 0 < δ)
    (hU_def : U = (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hR1_def : R1 = R0 / 40) (hR2_def : R2 = 2 * R0)
    (hδ_def : δ = Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ))
    (hT2_def : T2 = c2 * R1 ^ (-(9 : ℝ) / 4))
    (hΩ_hi : Ω ≤ U) (hΩ_inv : 1 / Ω ≤ U)
    (ha_eq : (a : ℝ) = Δ * Ω) (hm_eq : (m : ℝ) = H ^ (5 : ℕ)) (hR0_eq : R0 = H * Ω ^ (3 : ℕ) / Δ)
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ 1)
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ H)
    (hR1_ge1 : 1 ≤ R1) (hδ1 : δ < (1 : ℝ) / 2)
    (hT2_hi : T2 ≤ 10 ^ (6 : ℕ) * U ^ (15 : ℕ) * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ))))
    (hδ_div_T2 : δ / T2 ≤ 8 * U ^ (25 : ℕ) / Δ)
    (hδT2 : δ ≤ c2 * R1 ^ (-(9 : ℝ) / 4))
    (hf_abs : |(f : ℝ)| ≤ U ^ (28 : ℕ))
    (hSf : ∀ r ∈ Sf, R1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ R2 ∧
      ∃ k : ℤ, |((a : ℝ) ^ (2 : ℕ) * (f : ℝ) / 6) * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (k : ℝ)| ≤ δ) :
    (Sf.card : ℝ) ≤ 10 ^ (19 : ℕ) * (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  set c1 : ℝ := (a : ℝ) ^ (2 : ℕ) * (f : ℝ) / 6
  have h2m := two_monomial_frac_bound hR1_ge1 (by rw [hR1_def, hR2_def]; linarith)
    (by rw [hR1_def, hR2_def]; linarith) hc2_pos hδ_pos hδ1 hδT2
    (S := Sf) (c1 := c1) hSf
  -- Bound each of the 5 terms inside two_monomial_frac_bound
  have ht_c1 : |c1| / R1 ≤ (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) := by
    have hc1_le : |c1| / R1 ≤ 10 * Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) / Ω := by
      dsimp only [c1]; rw [hR1_def]
      rw [abs_div, abs_mul, abs_of_pos (pow_pos ha_rpos 2), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h1 : (a : ℝ) ^ (2 : ℕ) * |(f : ℝ)| / 6 / (R0 / 40) ≤ (a : ℝ) ^ (2 : ℕ) * U ^ (28 : ℕ) / 6 / (R0 / 40) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf_abs (by positivity))
          (by norm_num)) (by positivity)
      have hrew : (a : ℝ) ^ (2 : ℕ) * U ^ (28 : ℕ) / 6 / (R0 / 40) = (20 / 3) * (Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) / Ω) := by
        rw [ha_eq, hR0_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
      rw [hrew] at h1
      have hnn : 0 ≤ Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) / Ω := by positivity
      have hrew2 : 10 * Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) / Ω = 10 * (Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) / Ω) := by ring
      linarith
    have hstep : 10 * Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) / Ω ≤ (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) := by
      have hrew : (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) = Δ * U ^ (40 : ℕ) := by
        field_simp [hH_pos.ne', hΔ_pos.ne']
      rw [hrew]
      have hrewL : 10 * Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) / Ω =
          (10 * (Δ ^ (2 : ℕ) / H) * (1 / Ω)) * (Δ * U ^ (28 : ℕ)) := by
        field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
      rw [hrewL]
      have hfac : 10 * (Δ ^ (2 : ℕ) / H) * (1 / Ω) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hΩ_inv (by positivity : 0 ≤ 10 * (Δ ^ (2 : ℕ) / H))
        have hU1 : U ≤ U ^ (50 : ℕ) := by
          have := pow_le_pow_right₀ hU_ge1 (show 1 ≤ 50 by omega); rwa [pow_one] at this
        have h2 := mul_le_mul_of_nonneg_left hU1 (by positivity : 0 ≤ 10 * (Δ ^ (2 : ℕ) / H))
        linarith [hΔ2H_U]
      have hU28 : U ^ (28 : ℕ) ≤ U ^ (40 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have := mul_le_mul hfac (mul_le_mul_of_nonneg_left hU28 hΔ_pos.le) (by positivity) (by norm_num)
      linarith
    exact hc1_le.trans hstep
  have ht_T2 : T2 ≤ (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) := by
    have hrew : (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) = Δ * U ^ (40 : ℕ) := by
      field_simp [hH_pos.ne', hΔ_pos.ne']
    rw [hrew]
    have hΩinv6 : 1 / Ω ^ (6 : ℕ) ≤ U ^ (6 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 6; rwa [div_pow, one_pow] at this
    have hrew2 : 10 ^ (6 : ℕ) * U ^ (15 : ℕ) * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ))) =
        (10 ^ (6 : ℕ) * (Δ ^ (2 : ℕ) / H) * (1 / Ω ^ (6 : ℕ))) * (Δ * U ^ (15 : ℕ)) := by
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew2] at hT2_hi
    have hfac : 10 ^ (6 : ℕ) * (Δ ^ (2 : ℕ) / H) * (1 / Ω ^ (6 : ℕ)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hΩinv6 (by positivity : 0 ≤ (10 ^ (6 : ℕ) : ℝ) * (Δ ^ (2 : ℕ) / H))
      have hU6 : U ^ (6 : ℕ) ≤ U ^ (50 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have h2 := mul_le_mul_of_nonneg_left hU6 (by positivity : 0 ≤ (10 ^ (6 : ℕ) : ℝ) * (Δ ^ (2 : ℕ) / H))
      linarith [hΔ2H_U]
    have hU15 : U ^ (15 : ℕ) ≤ U ^ (40 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have := mul_le_mul hfac (mul_le_mul_of_nonneg_left hU15 hΔ_pos.le) (by positivity) (by norm_num)
    linarith
  have ht_R2δ : R2 * δ ≤ 2 * (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) := by
    have hrew : R2 * δ = 2 * Δ * U ^ (25 : ℕ) * (1 / Ω ^ (3 : ℕ)) := by
      rw [hR2_def, hδ_def]; rw [hR0_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    have hrewR : 2 * (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) = 2 * Δ * U ^ (40 : ℕ) := by
      field_simp [hH_pos.ne', hΔ_pos.ne']
    rw [hrew, hrewR]
    have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
    have h1 := mul_le_mul_of_nonneg_left hΩinv3 (by positivity : 0 ≤ 2 * Δ * U ^ (25 : ℕ))
    have hU28 : U ^ (28 : ℕ) ≤ U ^ (40 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have h2 := mul_le_mul_of_nonneg_left hU28 (by positivity : 0 ≤ 2 * Δ)
    linarith [show 2 * Δ * U ^ (25 : ℕ) * U ^ (3 : ℕ) = 2 * Δ * U ^ (28 : ℕ) by ring]
  have ht_sqrt : R1 * Real.sqrt (δ / T2) ≤ (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ) := by
    have hsq : Real.sqrt (δ / T2) ≤ 3 * U ^ (13 : ℕ) / Real.sqrt Δ := by
      have h1 : 8 * U ^ (25 : ℕ) / Δ ≤ (3 * U ^ (13 : ℕ)) ^ (2 : ℕ) / Δ := by
        refine div_le_div_of_nonneg_right ?_ hΔ_pos.le
        have hU25 : U ^ (25 : ℕ) ≤ U ^ (26 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        linarith [show (3 * U ^ (13 : ℕ)) ^ (2 : ℕ) = 9 * U ^ (26 : ℕ) by ring, pow_pos hU_pos 25]
      have h2 := Real.sqrt_le_sqrt (hδ_div_T2.trans h1)
      rw [Real.sqrt_div (by positivity : 0 ≤ (3 * U ^ (13 : ℕ)) ^ (2 : ℕ)), Real.sqrt_sq (by positivity)] at h2
      exact h2
    have hR1_le : R1 ≤ (H / Δ) * U ^ (3 : ℕ) / 40 := by
      rw [hR1_def]; rw [hR0_eq]
      have hΩ3 : Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 3
      have h1 := mul_le_mul_of_nonneg_left hΩ3 hH_pos.le
      have h2 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 hΔ_pos.le) (by norm_num : (0 : ℝ) ≤ 40)
      linarith [show H * U ^ (3 : ℕ) / Δ / 40 = (H / Δ) * U ^ (3 : ℕ) / 40 by ring]
    have hprod := mul_le_mul hR1_le hsq (Real.sqrt_nonneg _) (by positivity)
    have hrew : (H / Δ) * U ^ (3 : ℕ) / 40 * (3 * U ^ (13 : ℕ) / Real.sqrt Δ) =
        (3 / 40) * ((H / Δ) * (U ^ (16 : ℕ) / Real.sqrt Δ)) := by ring
    have hU16 : U ^ (16 : ℕ) ≤ U ^ (20 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have hle : (H / Δ) * (U ^ (16 : ℕ) / Real.sqrt Δ) ≤ (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hU16 (Real.sqrt_nonneg Δ)) (by positivity)
    rw [hrew] at hprod; linarith [show (0 : ℝ) ≤ (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ) by positivity]
  have ht_log : Real.log (R2 + 2) + 1 ≤ (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ) := by
    have hR2_le_m : R2 + 2 ≤ (m : ℝ) ^ (2 : ℕ) := by
      rw [hR2_def]; rw [hR0_eq]
      have h1 : 2 * (H * Ω ^ (3 : ℕ) / Δ) ≤ 2 * H * U ^ (3 : ℕ) := by
        have hΩ3 : Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 3
        have hdiv : H * Ω ^ (3 : ℕ) / Δ ≤ H * Ω ^ (3 : ℕ) := div_le_self (by positivity) hΔ_ge1
        have := mul_le_mul_of_nonneg_left hΩ3 hH_pos.le
        linarith
      have hU3 : 2 * U ^ (3 : ℕ) ≤ H := by
        have hU3_50 : U ^ (3 : ℕ) ≤ U ^ (50 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        have hΔ1 : (1 : ℝ) ≤ Δ ^ (2 : ℕ) := one_le_pow₀ hΔ_ge1
        have := mul_le_mul hΔ1 hU3_50 (by positivity) (by positivity)
        linarith [hH_ge_Δ2]
      have hU3_ge1 : (1 : ℝ) ≤ U ^ (3 : ℕ) := one_le_pow₀ hU_ge1
      have hH2 : (2 : ℝ) ≤ H := by linarith
      have hH1 : (1 : ℝ) ≤ H := by linarith
      have hH_le_m : H ≤ (m : ℝ) := by
        have h4 : (1 : ℝ) ≤ H ^ (4 : ℕ) := one_le_pow₀ hH1
        have := mul_le_mul_of_nonneg_left h4 hH_pos.le
        linarith [show H * H ^ (4 : ℕ) = H ^ (5 : ℕ) by ring, hm_eq]
      have h2 : 2 * H * U ^ (3 : ℕ) ≤ H ^ (2 : ℕ) := by
        have := mul_le_mul_of_nonneg_left hU3 hH_pos.le; linarith [sq H]
      have h3 : H ^ (2 : ℕ) ≤ (m : ℝ) ^ (2 : ℕ) / 2 := by
        have hH3 : (2 : ℝ) ≤ H ^ (3 : ℕ) := by
          have : (2 : ℝ) ≤ H := hH2
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 3
          norm_num at this; linarith
        have h5 : H ^ (2 : ℕ) * 2 ≤ H ^ (5 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hH3 (sq_nonneg H)
          linarith [show H ^ (2 : ℕ) * H ^ (3 : ℕ) = H ^ (5 : ℕ) by ring]
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hm1_r hm_pos.le; linarith [sq (m : ℝ)]
        linarith [hm_eq]
      have hm2_ge4 : (4 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 2; norm_num at this; exact this
      linarith
    have hlog_le : Real.log (R2 + 2) ≤ 2 * U := by
      have hR2_pos : 0 < R2 := by rw [hR2_def]; positivity
      have h1 : Real.log (R2 + 2) ≤ Real.log ((m : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by linarith) hR2_le_m
      rw [Real.log_pow] at h1
      have hL_le_U : Real.log (m : ℝ) ≤ U := by
        rw [hU_def]
        have hL_ge1 : 1 ≤ Real.log (m : ℝ) := by
          by_contra hlt; have hlt' : Real.log (m : ℝ) < 1 := not_le.mp hlt
          have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
          have : (1 : ℝ) < Real.log (m : ℝ) := by
            rw [lt_log_iff_exp_lt hm_pos]; linarith [Real.exp_one_lt_d9]
          linarith
        have := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num : (1 : ℝ) ≤ 5 / 4)
        rwa [Real.rpow_one] at this
      push_cast at h1; linarith
    have hH_ge_Δ32 : 3 * U ≤ (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ) := by
      have hrt_le : Real.sqrt Δ ≤ Δ := by
        have h1 := Real.sqrt_le_sqrt hΔ_ge1; rw [Real.sqrt_one] at h1
        have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg Δ)
        linarith [Real.mul_self_sqrt hΔ_pos.le]
      have hstep : H / Δ ^ (2 : ℕ) ≤ H / (Δ * Real.sqrt Δ) :=
        div_le_div_of_nonneg_left hH_pos.le (by positivity)
          (by have := mul_le_mul_of_nonneg_left hrt_le hΔ_pos.le; linarith [sq Δ])
      have hH_D2 : (3 : ℝ) ≤ H / Δ ^ (2 : ℕ) := by
        rw [le_div_iff₀ (pow_pos hΔ_pos 2)]
        have : (1 : ℝ) ≤ U ^ (50 : ℕ) := one_le_pow₀ hU_ge1
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ Δ ^ (2 : ℕ) * 10 ^ (10 : ℕ))
        linarith [hH_ge_Δ2]
      have hrew : (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ) = (H / (Δ * Real.sqrt Δ)) * U ^ (20 : ℕ) := by ring
      rw [hrew]
      have hU1_20 : U ≤ U ^ (20 : ℕ) := by
        have := pow_le_pow_right₀ hU_ge1 (show 1 ≤ 20 by omega); rwa [pow_one] at this
      have := mul_le_mul (hH_D2.trans hstep) hU1_20 hU_pos.le (by positivity)
      linarith
    linarith
  have hmax_le : max (|c1| / R1) T2 ≤ (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) := max_le ht_c1 ht_T2
  have hsum5 : max (|c1| / R1) T2 + R2 * δ + R1 * Real.sqrt (δ / T2) + Real.log (R2 + 2) + 1 ≤
      10 * (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) := by
    have h1_le : (1 : ℝ) ≤ (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ) := by
      have : (0 : ℝ) ≤ Real.log (R2 + 2) := Real.log_nonneg (by rw [hR2_def]; linarith)
      linarith
    linarith [show (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) =
      (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ) + (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) by ring]
  rw [← hT2_def] at h2m
  have h1 := h2m.trans (mul_le_mul_of_nonneg_left hsum5 (by positivity))
  have hconst : (10 ^ (13 : ℕ) * 10 : ℝ) ≤ 10 ^ (19 : ℕ) := by norm_num
  have h2 := mul_le_mul_of_nonneg_right hconst
    (by positivity : 0 ≤ (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)))
  linarith [show (10 ^ (13 : ℕ) : ℝ) * (10 * (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ))) =
    (10 ^ (13 : ℕ) * 10) * ((H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ))) by ring]

/-- Subrange 1 (`|v| <= V0`) cardinality bound. -/
private lemma h1_subrange1_bound {m D a l1 l2 : ℕ} {S1 : Finset ℕ} {fval : ℕ → ℤ}
    (hm : 100 ≤ m) (hD_pos : 1 ≤ D) (ha_pos : 1 ≤ a) (hl1 : 1 ≤ l1) (hl12 : l1 < l2)
    (hU_ge1000 : 1000 ≤ (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hΔ_lo : (m : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hΔ_hi : (D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ))
    (ha_lo : ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) / ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ ((3 : ℝ) / 4) ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) * (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hl2_hi : (l2 : ℝ) ≤ 5 * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (5 : ℕ))
    (hsmall1 : 10 ^ (10 : ℕ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (40 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / 200))
    (hsmall2 : 10 ^ (10 : ℕ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (50 : ℕ) ≤ (Real.log (m : ℝ)) ^ (260 : ℕ))
    (hS1 : ∀ r ∈ S1,
      let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
      let U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)
      let Δ : ℝ := (D : ℝ) / H
      let Ω : ℝ := (a : ℝ) / Δ
      let R0 : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)
      let c2 : ℝ := (1 : ℝ) / 8 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
        ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
      let δ : ℝ := Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ)
      R0 / 40 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R0 ∧
      |(fval r : ℝ)| ≤ U ^ (28 : ℕ) ∧
      ∃ k : ℤ, |((a : ℝ) ^ (2 : ℕ) * (fval r : ℝ) / 6) * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (k : ℝ)| ≤ δ) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)
    let Δ : ℝ := (D : ℝ) / H
    (S1.card : ℝ) ≤ 10 ^ (20 : ℕ) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by
  classical
  intro H U Δ
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hl1_rpos : (0 : ℝ) < (l1 : ℝ) := by exact_mod_cast hl1
  have hl2_rpos : (0 : ℝ) < (l2 : ℝ) := by exact_mod_cast (by omega : 0 < l2)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := by linarith
  have hU_ge1 : 1 ≤ U := by linarith
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  set Ω : ℝ := (a : ℝ) / Δ
  have hΩ_pos : 0 < Ω := div_pos ha_rpos hΔ_pos
  set R0 : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)
  have hR0_pos : 0 < R0 := by dsimp only [R0]; positivity
  obtain ⟨hΩ_lo, hΩ_hi, hΩ_inv, hD_eq, ha_eq, hm_eq, hR0_eq, hΔ2H_U,
    hsqrtΔ_big, hΔ_big, hH_ge_Δ2, hR0_big, _, _⟩ :=
    h1_scale_bounds (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0) hm hD_pos ha_pos rfl rfl rfl rfl rfl hU_ge1000 hΔ_lo hΔ_hi ha_lo ha_hi hsmall1 hsmall2
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80), hΔ_big]
  set R1 : ℝ := R0 / 40
  set R2 : ℝ := 2 * R0
  set c2 : ℝ := (1 : ℝ) / 8 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
    ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
  set δ : ℝ := Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ)
  set T2 : ℝ := c2 * R1 ^ (-(9 : ℝ) / 4)
  have hl2_sub_ge1 : (1 : ℝ) ≤ (l2 : ℝ) - (l1 : ℝ) := by
    have : ((l1 + 1 : ℕ) : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl12
    push_cast at this; linarith
  have hc2_pos : 0 < c2 := by dsimp only [c2]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hR1_ge1 : 1 ≤ R1 := by dsimp only [R1]; linarith [one_le_pow₀ hU_ge1 (n := 40)]
  have hδ1 : δ < (1 : ℝ) / 2 := by
    dsimp only [δ]
    have hΩinv6 : 1 / Ω ^ (6 : ℕ) ≤ U ^ (6 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 6; rwa [div_pow, one_pow] at this
    have h1 : Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ) ≤ Δ ^ (2 : ℕ) / H * U ^ (31 : ℕ) := by
      rw [div_eq_mul_inv (Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ)), ← one_div]
      have := mul_le_mul_of_nonneg_left hΩinv6 (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ))
      linarith [show Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) * U ^ (6 : ℕ) = Δ ^ (2 : ℕ) / H * U ^ (31 : ℕ) by ring]
    have hU31 : U ^ (31 : ℕ) ≤ U ^ (50 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have h2 := mul_le_mul_of_nonneg_left hU31 (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)
    have hrew : Δ ^ (2 : ℕ) / H * U ^ (50 : ℕ) = (1 / 10 ^ (10 : ℕ)) * (Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ))) := by ring
    linarith [hΔ2H_U]
  -- Exact relation for Cma * R1^(-9/4) = 40^(9/4) * Δ^3 / (H * Ω^6)
  have hCma_R1 : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) * R1 ^ (-(9 : ℝ) / 4) =
      (40 : ℝ) ^ ((9 : ℝ) / 4) * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ))) := by
    have hma3 : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) = R0 * (D : ℝ) ^ (4 : ℕ) := by
      dsimp only [R0]; field_simp [hD_rpos.ne']
    have hCma : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) = R0 ^ ((1 : ℝ) / 4) * (D : ℝ) := by
      rw [hma3, Real.mul_rpow hR0_pos.le (by positivity), ← Real.rpow_natCast (D : ℝ) 4,
        ← Real.rpow_mul hD_rpos.le]; norm_num
    have hR1_pow : R1 ^ (-(9 : ℝ) / 4) = (40 : ℝ) ^ ((9 : ℝ) / 4) * R0 ^ (-(9 : ℝ) / 4) := by
      dsimp only [R1]
      rw [Real.div_rpow hR0_pos.le (by norm_num), show -(9 : ℝ) / 4 = -((9 : ℝ) / 4) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 40), div_inv_eq_mul, mul_comm]
    rw [hCma, hR1_pow]
    have hR0_comb : R0 ^ ((1 : ℝ) / 4) * R0 ^ (-(9 : ℝ) / 4) = (R0 ^ (2 : ℕ))⁻¹ := by
      rw [← Real.rpow_add hR0_pos, show (1 : ℝ) / 4 + -(9 : ℝ) / 4 = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hR0_pos.le, Real.rpow_natCast]
    have hD_R02 : (D : ℝ) * (R0 ^ (2 : ℕ))⁻¹ = Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ)) := by
      rw [hD_eq, hR0_eq, div_pow, mul_pow]
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    calc
      R0 ^ ((1 : ℝ) / 4) * (D : ℝ) * ((40 : ℝ) ^ ((9 : ℝ) / 4) * R0 ^ (-(9 : ℝ) / 4))
          = (40 : ℝ) ^ ((9 : ℝ) / 4) * ((D : ℝ) * (R0 ^ ((1 : ℝ) / 4) * R0 ^ (-(9 : ℝ) / 4))) := by ring
      _ = (40 : ℝ) ^ ((9 : ℝ) / 4) * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ))) := by rw [hR0_comb, hD_R02]
  have h40_ge1 : (1 : ℝ) ≤ (40 : ℝ) ^ ((9 : ℝ) / 4) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h40_le : (40 : ℝ) ^ ((9 : ℝ) / 4) ≤ 5000 := by
    by_contra hlt
    have hlt' : (5000 : ℝ) < (40 : ℝ) ^ ((9 : ℝ) / 4) := not_le.mp hlt
    have h4 := pow_lt_pow_left₀ hlt' (by norm_num) (by norm_num : 4 ≠ 0)
    have hrhs : ((40 : ℝ) ^ ((9 : ℝ) / 4)) ^ (4 : ℕ) = (40 : ℝ) ^ (9 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hrhs] at h4; norm_num at h4
  have hT2_lo : (1 : ℝ) / 8 * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ))) ≤ T2 := by
    have hrew : T2 = (1 : ℝ) / 8 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
        ((40 : ℝ) ^ ((9 : ℝ) / 4) * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ)))) := by
      dsimp only [T2, c2]; rw [mul_assoc, hCma_R1]; try ring
    rw [hrew]
    have hl1_ge1 : (1 : ℝ) ≤ (l1 : ℝ) := by exact_mod_cast hl1
    have hl2_ge1 : (1 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ l2)
    have hprod1 : (1 : ℝ) ≤ (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (40 : ℝ) ^ ((9 : ℝ) / 4) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hl1_ge1 hl2_ge1) hl2_sub_ge1) h40_ge1
    have h1 := mul_le_mul_of_nonneg_left hprod1 (by positivity : 0 ≤ (1 : ℝ) / 8 * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ))))
    linarith
  have hT2_hi : T2 ≤ 10 ^ (6 : ℕ) * U ^ (15 : ℕ) * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ))) := by
    have hrew : T2 = (1 : ℝ) / 8 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
        ((40 : ℝ) ^ ((9 : ℝ) / 4) * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ)))) := by
      dsimp only [T2, c2]; rw [mul_assoc, hCma_R1]; try ring
    rw [hrew]
    have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
    have hsub : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := by linarith
    have hl_prod : (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 125 * U ^ (15 : ℕ) := by
      have h1 := mul_le_mul hl1_le hl2_hi hl2_rpos.le (by positivity)
      have h2 := mul_le_mul h1 hsub (by linarith) (by positivity)
      linarith [show 5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ)) * (5 * U ^ (5 : ℕ)) = 125 * U ^ (15 : ℕ) by ring]
    have h1 := mul_le_mul hl_prod h40_le (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 8))
      (by positivity : 0 ≤ Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ)))
    have hrhs : (1 : ℝ) / 8 * (125 * U ^ (15 : ℕ) * 5000) * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ))) ≤
        10 ^ (6 : ℕ) * U ^ (15 : ℕ) * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ))) := by
      have : (1 : ℝ) / 8 * (125 * 5000) ≤ 10 ^ (6 : ℕ) := by norm_num
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ U ^ (15 : ℕ) * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ))))
      linarith
    linarith
  have hδ_div_T2 : δ / T2 ≤ 8 * U ^ (25 : ℕ) / Δ := by
    have h1 := div_le_div_of_nonneg_left hδ_pos.le (by positivity : 0 < (1 : ℝ) / 8 * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ)))) hT2_lo
    have hrew : δ / ((1 : ℝ) / 8 * (Δ ^ (3 : ℕ) / (H * Ω ^ (6 : ℕ)))) = 8 * U ^ (25 : ℕ) / Δ := by
      dsimp only [δ]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rwa [hrew] at h1
  have hδT2 : δ ≤ T2 := by
    have hle1 : δ / T2 ≤ 1 := hδ_div_T2.trans ((div_le_one hΔ_pos).mpr (by
      have hU25 : U ^ (25 : ℕ) ≤ U ^ (80 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      linarith [hΔ_big]))
    exact (div_le_one (by dsimp only [T2]; positivity)).mp hle1
  -- Decompose S1 by f ∈ Icc (-F1) F1 where F1 := ⌊U^28⌋
  set F1 : ℤ := ⌊U ^ (28 : ℕ)⌋
  have hF1_nn : 0 ≤ F1 := Int.floor_nonneg.mpr (by positivity)
  have hS1_decomp : S1.card = ∑ f ∈ Finset.Icc (-F1) F1, (S1.filter (fun r => fval r = f)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hr
        have hf := (hS1 r hr).2.2.1
        refine ⟨fval r, ⟨?_, ?_⟩, hr, rfl⟩
        · have hle : -U ^ (28 : ℕ) ≤ (fval r : ℝ) := (abs_le.mp hf).1
          have hlt : -(F1 : ℝ) - 1 < (fval r : ℝ) := by
            have := Int.lt_floor_add_one (U ^ (28 : ℕ))
            linarith
          have : -F1 - 1 < fval r := by exact_mod_cast hlt
          omega
        · exact Int.le_floor.mpr (abs_le.mp hf).2
      · rintro ⟨_, _, hr, _⟩; exact hr
    · intro f1 _ f2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro r hr1 hr2
      exact hne ((Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2)
  have hS1_eq_r : (S1.card : ℝ) = ∑ f ∈ Finset.Icc (-F1) F1, ((S1.filter (fun r => fval r = f)).card : ℝ) := by
    exact_mod_cast hS1_decomp
  -- Uniform bound on each fiber via h1_subrange1_fiber_bound
  have hfib_unif : ∀ f ∈ Finset.Icc (-F1) F1,
      ((S1.filter (fun r => fval r = f)).card : ℝ) ≤
        10 ^ (19 : ℕ) * (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ)) := by
    intro f hf
    have hf_abs : |(f : ℝ)| ≤ U ^ (28 : ℕ) := by
      rw [Finset.mem_Icc] at hf
      have hfl : (F1 : ℝ) ≤ U ^ (28 : ℕ) := Int.floor_le _
      have hf1 : -(F1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf.1
      have hf2 : (f : ℝ) ≤ (F1 : ℝ) := by exact_mod_cast hf.2
      rw [abs_le]; constructor <;> linarith
    exact h1_subrange1_fiber_bound hm ha_rpos hH_pos hU_pos hU_ge1 hΔ_pos hΔ_ge1
      hΩ_pos hR0_pos hc2_pos hδ_pos rfl rfl rfl rfl rfl hΩ_hi hΩ_inv ha_eq hm_eq hR0_eq
      hΔ2H_U hH_ge_Δ2 hR1_ge1 hδ1 hT2_hi hδ_div_T2 hδT2 hf_abs (by
        intro r hr
        have hrf := Finset.mem_filter.mp hr
        have hspec := hS1 r hrf.1
        refine ⟨hspec.1, hspec.2.1, ?_⟩
        rw [hrf.2] at hspec
        exact hspec.2.2.2)
  have hIcc_card : ((Finset.Icc (-F1) F1).card : ℝ) ≤ 3 * U ^ (28 : ℕ) := by
    rw [Int.card_Icc]
    have hnn : 0 ≤ F1 + 1 - -F1 := by omega
    have hcast : ((F1 + 1 - -F1).toNat : ℝ) = ((F1 + 1 - -F1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]; push_cast
    have hF1_le : (F1 : ℝ) ≤ U ^ (28 : ℕ) := Int.floor_le _
    have hU28_ge1 : (1 : ℝ) ≤ U ^ (28 : ℕ) := one_le_pow₀ hU_ge1
    linarith
  rw [hS1_eq_r]
  calc
    ∑ f ∈ Finset.Icc (-F1) F1, ((S1.filter (fun r => fval r = f)).card : ℝ)
        ≤ ∑ _f ∈ Finset.Icc (-F1) F1,
            (10 ^ (19 : ℕ) * (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ))) :=
          Finset.sum_le_sum hfib_unif
    _ = ((Finset.Icc (-F1) F1).card : ℝ) *
          (10 ^ (19 : ℕ) * (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * U ^ (28 : ℕ)) *
          (10 ^ (19 : ℕ) * (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ))) :=
          mul_le_mul_of_nonneg_right hIcc_card (by positivity)
    _ ≤ 10 ^ (20 : ℕ) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by
          have hrew : (3 * U ^ (28 : ℕ)) *
              (10 ^ (19 : ℕ) * (H / Δ) * (U ^ (20 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (40 : ℕ))) =
              (3 * 10 ^ (19 : ℕ)) * (H / Δ) * (U ^ (48 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (68 : ℕ)) := by ring
          rw [hrew]
          have hU48 : U ^ (48 : ℕ) ≤ U ^ (80 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
          have hU68 : U ^ (68 : ℕ) ≤ U ^ (120 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
          have hbr : U ^ (48 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (68 : ℕ) ≤
              U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ) :=
            add_le_add (div_le_div_of_nonneg_right hU48 (Real.sqrt_nonneg Δ))
              (mul_le_mul_of_nonneg_left hU68 (by positivity))
          have h1 := mul_le_mul_of_nonneg_left hbr (by positivity : 0 ≤ (3 * 10 ^ (19 : ℕ) : ℝ) * (H / Δ))
          have h2 := mul_le_mul_of_nonneg_right (show (3 * 10 ^ (19 : ℕ) : ℝ) ≤ 10 ^ (20 : ℕ) by norm_num)
            (by positivity : 0 ≤ (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)))
          linarith

/-- Summed term bounds for Subrange 2 (modular helper). -/
private lemma h1_subrange2_sum_bounds {a F2 : ℕ} {H U Δ Ω R0 R1 R2 δ Fmax : ℝ}
    (_ha_rpos : (0 : ℝ) < (a : ℝ)) (hF2_ge1 : 1 ≤ F2)
    (hH_pos : 0 < H) (hU_pos : 0 < U) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΔ_ge1 : (1 : ℝ) ≤ Δ)
    (hΩ_pos : 0 < Ω) (_hR0_pos : 0 < R0) (hFmax_nn : 0 ≤ Fmax)
    (hR1_def : R1 = R0 / 40) (hR2_def : R2 = 2 * R0)
    (hδ_def : δ = Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ))
    (hΩ_inv : 1 / Ω ≤ U) (ha_eq : (a : ℝ) = Δ * Ω) (hR0_eq : R0 = H * Ω ^ (3 : ℕ) / Δ)
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ 1)
    (hFmax_ub : Fmax ≤ 500 * U ^ (34 : ℕ) + 500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ)))
    (hlogF2 : 1 + Real.log (F2 : ℝ) ≤ 3 * U) :
    let B : ℝ := (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ))
    8 * ((a : ℝ) ^ (2 : ℕ) / (6 * R1)) * Fmax ^ (2 : ℕ) ≤ 10 ^ (10 : ℕ) * B ∧
    32 * (R2 ^ (2 : ℕ) / R1) * δ * Fmax ≤ 10 ^ (10 : ℕ) * B ∧
    6 * Fmax ≤ 10 ^ (10 : ℕ) * B ∧
    (24 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) / 6)) * (1 + Real.log (F2 : ℝ)) ≤ 10 ^ (10 : ℕ) * B := by
  intro B
  -- Bound the 4 summed terms!
  have hB1_le : (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ) ≤ B := by
    dsimp only [B]
    have : 0 ≤ (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by positivity
    linarith [show (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) =
      (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ) + (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) by ring]
  have hB2_le : (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) ≤ B := by
    dsimp only [B]
    have : 0 ≤ (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ) := by positivity
    linarith [show (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) =
      (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ) + (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) by ring]
  -- Term A: 8 * (a^2 / (6*R1)) * Fmax^2
  have hSumA : 8 * ((a : ℝ) ^ (2 : ℕ) / (6 * R1)) * Fmax ^ (2 : ℕ) ≤ 10 ^ (10 : ℕ) * B := by
    have hcoeff : 8 * ((a : ℝ) ^ (2 : ℕ) / (6 * R1)) = (160 / 3) * (Δ ^ (3 : ℕ) / (H * Ω)) := by
      rw [hR1_def]; rw [ha_eq, hR0_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hcoeff]
    have hFmax2 : Fmax ^ (2 : ℕ) ≤ 2 * (500 * U ^ (34 : ℕ)) ^ (2 : ℕ) +
        2 * (500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ))) ^ (2 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hFmax_ub 2
      have h2 : ∀ x y : ℝ, (x + y) ^ (2 : ℕ) ≤ 2 * x ^ (2 : ℕ) + 2 * y ^ (2 : ℕ) := fun x y => by
        linarith [sq_nonneg (x - y)]
      exact h1.trans (h2 _ _)
    have hA1 : (160 / 3) * (Δ ^ (3 : ℕ) / (H * Ω)) * (2 * (500 * U ^ (34 : ℕ)) ^ (2 : ℕ)) ≤ 10 ^ (9 : ℕ) * B := by
      have hrew : (160 / 3) * (Δ ^ (3 : ℕ) / (H * Ω)) * (2 * (500 * U ^ (34 : ℕ)) ^ (2 : ℕ)) =
          (160 / 3 * 500000) * (Δ ^ (2 : ℕ) / H * (1 / Ω)) * ((H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (68 : ℕ))) := by
        field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
      rw [hrew]
      have hfac : Δ ^ (2 : ℕ) / H * (1 / Ω) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hΩ_inv (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)
        have hU1 : U ≤ U ^ (50 : ℕ) := by have := pow_le_pow_right₀ hU_ge1 (show 1 ≤ 50 by omega); rwa [pow_one] at this
        have h2 := mul_le_mul_of_nonneg_left hU1 (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)
        linarith [hΔ2H_U]
      have hU68 : U ^ (68 : ℕ) ≤ U ^ (120 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have h2 := mul_le_mul hfac (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU68 (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)) (by positivity : 0 ≤ H / Δ)) (by positivity) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 160 / 3 * 500000)
      have hconst : (160 / 3 * 500000 : ℝ) ≤ 10 ^ (9 : ℕ) := by norm_num
      have h4 := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)))
      linarith [hB2_le]
    have hA2 : (160 / 3) * (Δ ^ (3 : ℕ) / (H * Ω)) * (2 * (500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ))) ^ (2 : ℕ)) ≤ 10 ^ (9 : ℕ) * B := by
      have hrew : (160 / 3) * (Δ ^ (3 : ℕ) / (H * Ω)) * (2 * (500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ))) ^ (2 : ℕ)) =
          (160 / 3 * 500000) * (1 / Ω) * (1 / Real.sqrt Δ) * ((H / Δ) * (U ^ (36 : ℕ) / Real.sqrt Δ)) := by
        have hsq : Real.sqrt Δ ^ (2 : ℕ) = Δ := Real.sq_sqrt hΔ_pos.le
        have hrt : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
        rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, hsq]
        field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hrt.ne']
        rw [hsq]; ring
      rw [hrew]
      have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt Δ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hΔ_ge1
      have h1rt : 1 / Real.sqrt Δ ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hΔ_pos)).mpr hrt_ge1
      have h1 := mul_le_mul hΩ_inv h1rt (by positivity) (by positivity)
      have hU37 : U * ((H / Δ) * (U ^ (36 : ℕ) / Real.sqrt Δ)) ≤ (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ) := by
        have hrew2 : U * ((H / Δ) * (U ^ (36 : ℕ) / Real.sqrt Δ)) = (H / Δ) * (U ^ (37 : ℕ) / Real.sqrt Δ) := by ring
        rw [hrew2]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_right₀ hU_ge1 (by omega)) (Real.sqrt_nonneg Δ)) (by positivity)
      have h2 : (1 / Ω * (1 / Real.sqrt Δ)) * ((H / Δ) * (U ^ (36 : ℕ) / Real.sqrt Δ)) ≤
          (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ) :=
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by rw [mul_one]; exact hU37)
      have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 160 / 3 * 500000)
      have hconst : (160 / 3 * 500000 : ℝ) ≤ 10 ^ (9 : ℕ) := by norm_num
      have h4 := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ))
      have hrewL : (160 / 3 * 500000) * (1 / Ω) * (1 / Real.sqrt Δ) * ((H / Δ) * (U ^ (36 : ℕ) / Real.sqrt Δ)) =
          (160 / 3 * 500000) * ((1 / Ω * (1 / Real.sqrt Δ)) * ((H / Δ) * (U ^ (36 : ℕ) / Real.sqrt Δ))) := by ring
      linarith [hB1_le]
    have hmul := mul_le_mul_of_nonneg_left hFmax2 (by positivity : 0 ≤ (160 / 3 : ℝ) * (Δ ^ (3 : ℕ) / (H * Ω)))
    linarith
  -- Term B: 32 * (R2^2 / R1) * δ * Fmax
  have hSumB : 32 * (R2 ^ (2 : ℕ) / R1) * δ * Fmax ≤ 10 ^ (10 : ℕ) * B := by
    have hcoeff : 32 * (R2 ^ (2 : ℕ) / R1) * δ = 5120 * Δ * U ^ (25 : ℕ) * (1 / Ω ^ (3 : ℕ)) := by
      rw [hR1_def, hR2_def, hδ_def]; rw [hR0_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hcoeff]
    have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
    have hc_le : 5120 * Δ * U ^ (25 : ℕ) * (1 / Ω ^ (3 : ℕ)) ≤ 5120 * Δ * U ^ (28 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hΩinv3 (by positivity : 0 ≤ 5120 * Δ * U ^ (25 : ℕ))
      linarith [show 5120 * Δ * U ^ (25 : ℕ) * U ^ (3 : ℕ) = 5120 * Δ * U ^ (28 : ℕ) by ring]
    have hprod := mul_le_mul hc_le hFmax_ub (by positivity) (by positivity)
    have hB1' : 5120 * Δ * U ^ (28 : ℕ) * (500 * U ^ (34 : ℕ)) ≤ 10 ^ (9 : ℕ) * B := by
      have hrew : 5120 * Δ * U ^ (28 : ℕ) * (500 * U ^ (34 : ℕ)) =
          (5120 * 500) * ((H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (62 : ℕ))) := by
        field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
      rw [hrew]
      have hU62 : U ^ (62 : ℕ) ≤ U ^ (120 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU62 (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)) (by positivity : 0 ≤ H / Δ)) (by norm_num : (0 : ℝ) ≤ 5120 * 500)
      have h2 := mul_le_mul_of_nonneg_right (show (5120 * 500 : ℝ) ≤ 10 ^ (9 : ℕ) by norm_num)
        (by positivity : 0 ≤ (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)))
      linarith [hB2_le]
    have hB2' : 5120 * Δ * U ^ (28 : ℕ) * (500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ))) ≤ 10 ^ (9 : ℕ) * B := by
      have hrew : 5120 * Δ * U ^ (28 : ℕ) * (500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ))) =
          (5120 * 500) * ((H / Δ) * (U ^ (46 : ℕ) / Real.sqrt Δ)) := by
        field_simp [hΔ_pos.ne', (Real.sqrt_pos.mpr hΔ_pos).ne']; try ring
      rw [hrew]
      have hU46 : U ^ (46 : ℕ) ≤ U ^ (80 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hU46 (Real.sqrt_nonneg Δ)) (by positivity : 0 ≤ H / Δ)) (by norm_num : (0 : ℝ) ≤ 5120 * 500)
      have h2 := mul_le_mul_of_nonneg_right (show (5120 * 500 : ℝ) ≤ 10 ^ (9 : ℕ) by norm_num)
        (by positivity : 0 ≤ (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ))
      linarith [hB1_le]
    linarith
  -- Term C: 6 * Fmax
  have hSumC : 6 * Fmax ≤ 10 ^ (10 : ℕ) * B := by
    have hC1 : 6 * (500 * U ^ (34 : ℕ)) ≤ 10 ^ (9 : ℕ) * B := by
      have hΔ1 : (1 : ℝ) ≤ Δ := hΔ_ge1
      have hU34 : U ^ (34 : ℕ) ≤ U ^ (120 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have h1 : U ^ (34 : ℕ) ≤ (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by
        have hrew : (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) = Δ * U ^ (120 : ℕ) := by
          field_simp [hH_pos.ne', hΔ_pos.ne']
        rw [hrew]
        have := mul_le_mul hΔ1 hU34 (by positivity) (by positivity); linarith
      linarith [hB2_le, show (0 : ℝ) ≤ B by dsimp only [B]; positivity]
    have hC2 : 6 * (500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ))) ≤ 10 ^ (9 : ℕ) * B := by
      have hU18 : U ^ (18 : ℕ) ≤ U ^ (80 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have h1 : U ^ (18 : ℕ) / (Δ * Real.sqrt Δ) ≤ U ^ (80 : ℕ) / Real.sqrt Δ := by
        have hden : Real.sqrt Δ ≤ Δ * Real.sqrt Δ := le_mul_of_one_le_left (Real.sqrt_nonneg Δ) hΔ_ge1
        exact (div_le_div_of_nonneg_right hU18 (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hΔ_pos) hden)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3000 * (H / Δ))
      have hrew : 6 * (500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ))) =
          3000 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ)) := by ring
      linarith [hB1_le, show (0 : ℝ) ≤ (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ) by positivity]
    linarith
  -- Term D: 24 * δ * R2^2 / (a^2 / 6) * (1 + log F2)
  have hSumD : (24 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) / 6)) * (1 + Real.log (F2 : ℝ)) ≤ 10 ^ (10 : ℕ) * B := by
    have hcoeff : 24 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) / 6) =
        576 * (H / Δ) * (U ^ (25 : ℕ) / (Δ * Ω ^ (2 : ℕ))) := by
      rw [hδ_def, hR2_def]; rw [hR0_eq, ha_eq, mul_pow]
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hcoeff]
    have hΩinv2 : 1 / Ω ^ (2 : ℕ) ≤ U ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 2; rwa [div_pow, one_pow] at this
    have hrt_le : Real.sqrt Δ ≤ Δ := by
      have h1 : (1 : ℝ) ≤ Real.sqrt Δ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hΔ_ge1
      have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg Δ)
      linarith [Real.mul_self_sqrt hΔ_pos.le]
    have hstep : 576 * (H / Δ) * (U ^ (25 : ℕ) / (Δ * Ω ^ (2 : ℕ))) ≤ 576 * (H / Δ) * (U ^ (27 : ℕ) / Real.sqrt Δ) := by
      have h1 : U ^ (25 : ℕ) / (Δ * Ω ^ (2 : ℕ)) ≤ U ^ (27 : ℕ) / Real.sqrt Δ := by
        have hrew : U ^ (25 : ℕ) / (Δ * Ω ^ (2 : ℕ)) = (U ^ (25 : ℕ) * (1 / Ω ^ (2 : ℕ))) / Δ := by ring
        rw [hrew]
        have hn := mul_le_mul_of_nonneg_left hΩinv2 (pow_pos hU_pos 25).le
        have h2 : U ^ (25 : ℕ) * U ^ (2 : ℕ) = U ^ (27 : ℕ) := by ring
        exact (div_le_div_of_nonneg_right (h2 ▸ hn) hΔ_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hΔ_pos) hrt_le)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hprod := mul_le_mul hstep hlogF2 (by linarith [Real.log_nonneg (by exact_mod_cast hF2_ge1 : (1 : ℝ) ≤ (F2 : ℝ))]) (by positivity)
    have hrew : 576 * (H / Δ) * (U ^ (27 : ℕ) / Real.sqrt Δ) * (3 * U) =
        1728 * ((H / Δ) * (U ^ (28 : ℕ) / Real.sqrt Δ)) := by ring
    rw [hrew] at hprod
    have hU28 : U ^ (28 : ℕ) ≤ U ^ (80 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hU28 (Real.sqrt_nonneg Δ)) (by positivity : 0 ≤ H / Δ)) (by norm_num : (0 : ℝ) ≤ 1728)
    linarith [hB1_le, show (0 : ℝ) ≤ (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ) by positivity]
  exact ⟨hSumA, hSumB, hSumC, hSumD⟩

/-- Log bound `1 + log F2 <= 3 * U` for Subrange 2 (modular helper). -/
private lemma h1_subrange2_log_bound {m F2 : ℕ} {H U Δ Fmax : ℝ}
    (hm : 100 ≤ m) (hF2_ge1 : 1 ≤ F2)
    (hH_pos : 0 < H) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΔ_ge1 : (1 : ℝ) ≤ Δ)
    (hU_def : U = (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hm_eq : (m : ℝ) = H ^ (5 : ℕ))
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * (10 ^ (10 : ℕ) * U ^ (50 : ℕ)) ≤ H)
    (hF2_le : (F2 : ℝ) ≤ Fmax)
    (hFmax_ub : Fmax ≤ 500 * U ^ (34 : ℕ) + 500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ))) :
    1 + Real.log (F2 : ℝ) ≤ 3 * U := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hF2_le_m2 : (F2 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
    have hU34_ge1 : (1 : ℝ) ≤ U ^ (34 : ℕ) := one_le_pow₀ hU_ge1
    have hU34_le_H : 500 * U ^ (34 : ℕ) ≤ H := by
      have hU34 : U ^ (34 : ℕ) ≤ U ^ (50 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hΔ1 : (1 : ℝ) ≤ Δ ^ (2 : ℕ) := one_le_pow₀ hΔ_ge1
      have := mul_le_mul hΔ1 hU34 (by positivity) (by positivity)
      linarith [hH_ge_Δ2]
    have hH2 : (2 : ℝ) ≤ H := by linarith
    have hH1 : (1 : ℝ) ≤ H := by linarith
    have hH_le_m : H ≤ (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ hH1 (n := 4)) hH_pos.le
      linarith [show H * H ^ (4 : ℕ) = H ^ (5 : ℕ) by ring, hm_eq]
    have h2 : 500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ)) ≤ H * H := by
      have hU18 : 500 * U ^ (18 : ℕ) ≤ H := by
        have : U ^ (18 : ℕ) ≤ U ^ (34 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega); linarith
      have hden : (1 : ℝ) ≤ Δ ^ (2 : ℕ) * Real.sqrt Δ := by
        have hrt1 : (1 : ℝ) ≤ Real.sqrt Δ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hΔ_ge1
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΔ_ge1) hrt1
      have hstep : 500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ)) =
          (500 * U ^ (18 : ℕ)) * H / (Δ ^ (2 : ℕ) * Real.sqrt Δ) := by ring
      rw [hstep]
      exact (div_le_self (by positivity) hden).trans (mul_le_mul_of_nonneg_right hU18 hH_pos.le)
    have hHm : H + H * H ≤ (m : ℝ) ^ (2 : ℕ) := by
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hHH : H * H ≤ (m : ℝ) ^ (2 : ℕ) / 2 := by
        have hH_sq : H * H = H ^ (2 : ℕ) := by ring
        have hH3 : (2 : ℝ) ≤ H ^ (3 : ℕ) := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hH2 3; norm_num at this; linarith
        have h5 : H ^ (2 : ℕ) * 2 ≤ H ^ (5 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hH3 (sq_nonneg H)
          linarith [show H ^ (2 : ℕ) * H ^ (3 : ℕ) = H ^ (5 : ℕ) by ring]
        have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hm1_r hm_pos.le; linarith [sq (m : ℝ)]
        linarith [hm_eq]
      have hH_half : H ≤ (m : ℝ) ^ (2 : ℕ) / 2 := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
        have := mul_le_mul_of_nonneg_right hm2 hm_pos.le
        linarith [sq (m : ℝ)]
      linarith
    linarith
  have hlog1 : Real.log (F2 : ℝ) ≤ Real.log ((m : ℝ) ^ (2 : ℕ)) :=
    Real.log_le_log (by exact_mod_cast hF2_ge1) hF2_le_m2
  rw [Real.log_pow] at hlog1
  have hL_le_U : Real.log (m : ℝ) ≤ U := by
    rw [hU_def]
    have hL_ge1 : 1 ≤ Real.log (m : ℝ) := by
      have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
      have : (1 : ℝ) < Real.log (m : ℝ) := by
        rw [lt_log_iff_exp_lt hm_pos]; linarith [Real.exp_one_lt_d9]
      linarith
    have := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num : (1 : ℝ) ≤ 5 / 4)
    rwa [Real.rpow_one] at this
  push_cast at hlog1; linarith

/-- Subrange 2 (`V0 < |v| <= Vcut`) cardinality bound via non-stationary `crude_frac_bound` + harmonic sum. -/
private lemma h1_subrange2_bound {m D a l1 l2 : ℕ} {S2 : Finset ℕ} {fval : ℕ → ℤ}
    (hm : 100 ≤ m) (hD_pos : 1 ≤ D) (ha_pos : 1 ≤ a) (hl1 : 1 ≤ l1) (hl12 : l1 < l2)
    (hU_ge1000 : 1000 ≤ (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hΔ_lo : (m : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hΔ_hi : (D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ))
    (ha_lo : ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) / ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ ((3 : ℝ) / 4) ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) * (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hl2_hi : (l2 : ℝ) ≤ 5 * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (5 : ℕ))
    (hsmall1 : 10 ^ (10 : ℕ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (40 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / 200))
    (hsmall2 : 10 ^ (10 : ℕ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (50 : ℕ) ≤ (Real.log (m : ℝ)) ^ (260 : ℕ))
    (hS2 : ∀ r ∈ S2,
      let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
      let U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)
      let Δ : ℝ := (D : ℝ) / H
      let Ω : ℝ := (a : ℝ) / Δ
      let R0 : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)
      let Vcut : ℝ := Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ)
      let c2 : ℝ := (1 : ℝ) / 8 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
        ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
      let δ : ℝ := Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ)
      R0 / 40 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R0 ∧
      100 * (c2 * (R0 / 40) ^ (-(9 : ℝ) / 4)) * (R0 / 40) ≤ |(a : ℝ) ^ (2 : ℕ) * (fval r : ℝ) / 6| ∧
      |(fval r : ℝ)| ≤ 100 * (l1 : ℝ) * (H * Ω / Δ ^ (3 : ℕ)) * Vcut ∧
      ∃ k : ℤ, |((a : ℝ) ^ (2 : ℕ) * (fval r : ℝ) / 6) * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (k : ℝ)| ≤ δ) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)
    let Δ : ℝ := (D : ℝ) / H
    (S2.card : ℝ) ≤ 10 ^ (20 : ℕ) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by
  classical
  intro H U Δ
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hl1_rpos : (0 : ℝ) < (l1 : ℝ) := by exact_mod_cast hl1
  have hl2_rpos : (0 : ℝ) < (l2 : ℝ) := by exact_mod_cast (by omega : 0 < l2)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := by linarith
  have hU_ge1 : 1 ≤ U := by linarith
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  set Ω : ℝ := (a : ℝ) / Δ
  have hΩ_pos : 0 < Ω := div_pos ha_rpos hΔ_pos
  set R0 : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)
  have hR0_pos : 0 < R0 := by dsimp only [R0]; positivity
  obtain ⟨hΩ_lo, hΩ_hi, hΩ_inv, hD_eq, ha_eq, hm_eq, hR0_eq, hΔ2H_U,
    hsqrtΔ_big, hΔ_big, hH_ge_Δ2, hR0_big, _, _⟩ :=
    h1_scale_bounds (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0) hm hD_pos ha_pos rfl rfl rfl rfl rfl hU_ge1000 hΔ_lo hΔ_hi ha_lo ha_hi hsmall1 hsmall2
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 80), hΔ_big]
  set R1 : ℝ := R0 / 40
  set R2 : ℝ := 2 * R0
  set Vcut : ℝ := Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ)
  set c2 : ℝ := (1 : ℝ) / 8 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
    ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
  set δ : ℝ := Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ)
  have hl2_sub_ge1 : (1 : ℝ) ≤ (l2 : ℝ) - (l1 : ℝ) := by
    have : ((l1 + 1 : ℕ) : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl12
    push_cast at this; linarith
  have hc2_pos : 0 < c2 := by dsimp only [c2]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hR1_ge1 : 1 ≤ R1 := by dsimp only [R1]; linarith [one_le_pow₀ hU_ge1 (n := 40)]
  have hδ1 : δ < (1 : ℝ) / 2 := by
    dsimp only [δ]
    have hΩinv6 : 1 / Ω ^ (6 : ℕ) ≤ U ^ (6 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 6; rwa [div_pow, one_pow] at this
    have h1 : Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ) ≤ Δ ^ (2 : ℕ) / H * U ^ (31 : ℕ) := by
      rw [div_eq_mul_inv (Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ)), ← one_div]
      have := mul_le_mul_of_nonneg_left hΩinv6 (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ))
      linarith [show Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) * U ^ (6 : ℕ) = Δ ^ (2 : ℕ) / H * U ^ (31 : ℕ) by ring]
    have hU31 : U ^ (31 : ℕ) ≤ U ^ (50 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have h2 := mul_le_mul_of_nonneg_left hU31 (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)
    have hrew : Δ ^ (2 : ℕ) / H * U ^ (50 : ℕ) = (1 / 10 ^ (10 : ℕ)) * (Δ ^ (2 : ℕ) / H * (10 ^ (10 : ℕ) * U ^ (50 : ℕ))) := by ring
    linarith [hΔ2H_U]
  set Fmax : ℝ := 100 * (l1 : ℝ) * (H * Ω / Δ ^ (3 : ℕ)) * Vcut
  set F2 : ℕ := ⌊Fmax⌋₊
  by_cases hF2_zero : F2 = 0
  · have hempty : S2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      have hspec := hS2 r hr
      have hf_ne0 : fval r ≠ 0 := by
        intro h0
        have := hspec.2.2.1
        rw [h0, Int.cast_zero, mul_zero, zero_div, abs_zero] at this
        have hpos : 0 < 100 * (c2 * (R0 / 40) ^ (-(9 : ℝ) / 4)) * (R0 / 40) := by positivity
        linarith
      have h1 : (1 : ℝ) ≤ |(fval r : ℝ)| := by
        have : (1 : ℤ) ≤ |fval r| := Int.one_le_abs hf_ne0
        exact_mod_cast this
      have hlt : Fmax < 1 := by
        have hfl := Nat.lt_floor_add_one Fmax
        have hz : ⌊Fmax⌋₊ = 0 := hF2_zero
        rw [hz, Nat.cast_zero] at hfl; linarith
      have hle_Fmax : |(fval r : ℝ)| ≤ Fmax := hspec.2.2.2.1
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  have hF2_ge1 : 1 ≤ F2 := Nat.pos_of_ne_zero hF2_zero
  -- Decompose S2 by fn = (fval r).natAbs ∈ Icc 1 F2
  have hS2_decomp : S2.card = ∑ fn ∈ Finset.Icc 1 F2, (S2.filter (fun r => (fval r).natAbs = fn)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hr
        have hspec := hS2 r hr
        have hf_ne0 : fval r ≠ 0 := by
          intro h0; have := hspec.2.2.1
          rw [h0, Int.cast_zero, mul_zero, zero_div, abs_zero] at this
          have hpos : 0 < 100 * (c2 * (R0 / 40) ^ (-(9 : ℝ) / 4)) * (R0 / 40) := by positivity
          linarith
        have hnat_ge1 : 1 ≤ (fval r).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hf_ne0)
        have hnat_le : (fval r).natAbs ≤ F2 := by
          refine Nat.le_floor ?_
          have hcast : ((fval r).natAbs : ℝ) = |(fval r : ℝ)| := by
            rw [← Int.cast_abs, ← Int.cast_natCast (fval r).natAbs, Int.natCast_natAbs]
          rw [hcast]; exact hspec.2.2.2.1
        exact ⟨(fval r).natAbs, ⟨hnat_ge1, hnat_le⟩, hr, rfl⟩
      · rintro ⟨_, _, hr, _⟩; exact hr
    · intro a1 _ a2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro r hr1 hr2
      exact hne ((Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2)
  have hS2_eq_r : (S2.card : ℝ) = ∑ fn ∈ Finset.Icc 1 F2, ((S2.filter (fun r => (fval r).natAbs = fn)).card : ℝ) := by
    exact_mod_cast hS2_decomp
  -- Bound each fn-fiber (splitting into +fn and -fn) via subrange2_single_f_bound
  have hfn_bound : ∀ fn ∈ Finset.Icc 1 F2,
      ((S2.filter (fun r => (fval r).natAbs = fn)).card : ℝ) ≤
        2 * (4 * ((a : ℝ) ^ (2 : ℕ) * (fn : ℝ) / 6) / R1 +
          16 * (R2 ^ (2 : ℕ) / R1) * δ + 3 +
          12 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) * (fn : ℝ) / 6)) := by
    intro fn hfn
    have hfn_pos : (0 : ℝ) < (fn : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hfn).1
    set Sp := S2.filter (fun r => fval r = (fn : ℤ))
    set Sm := S2.filter (fun r => fval r = -(fn : ℤ))
    have hsub_pm : S2.filter (fun r => (fval r).natAbs = fn) ⊆ Sp ∪ Sm := by
      intro r hr
      have hrf := Finset.mem_filter.mp hr
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases Int.natAbs_eq (fval r) with hpos | hneg
      · left; exact ⟨hrf.1, by omega⟩
      · right; exact ⟨hrf.1, by omega⟩
    have hcard_pm : ((S2.filter (fun r => (fval r).natAbs = fn)).card : ℝ) ≤ (Sp.card : ℝ) + (Sm.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_pm).trans (Finset.card_union_le Sp Sm)
    have hbound_sign : ∀ (s : ℤ), |((s : ℝ))| = (fn : ℝ) →
        ((S2.filter (fun r => fval r = s)).card : ℝ) ≤
          4 * ((a : ℝ) ^ (2 : ℕ) * (fn : ℝ) / 6) / R1 +
          16 * (R2 ^ (2 : ℕ) / R1) * δ + 3 +
          12 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) * (fn : ℝ) / 6) := by
      intro s hs_abs
      set Sf := S2.filter (fun r => fval r = s)
      by_cases hSfe : Sf = ∅
      · rw [hSfe, Finset.card_empty, Nat.cast_zero]; positivity
      obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.mpr hSfe
      have hr0_f := Finset.mem_filter.mp hr0
      have hdom0 := (hS2 r0 hr0_f.1).2.2.1
      rw [hr0_f.2] at hdom0
      have hc1_abs : |(a : ℝ) ^ (2 : ℕ) * (s : ℝ) / 6| = (a : ℝ) ^ (2 : ℕ) * (fn : ℝ) / 6 := by
        rw [abs_div, abs_mul, abs_of_pos (pow_pos ha_rpos 2), hs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hres := subrange2_single_f_bound (R2 := R2) hR1_ge1 (by dsimp only [R1, R2]; linarith)
        hc2_pos hδ_pos hδ1 hdom0 (S := Sf) (by
          intro r hr
          have hrf := Finset.mem_filter.mp hr
          have hsp := hS2 r hrf.1
          rw [hrf.2] at hsp
          exact ⟨hsp.1, hsp.2.1, hsp.2.2.2.2⟩)
      rwa [hc1_abs] at hres
    have hp := hbound_sign (fn : ℤ) (by push_cast; exact abs_of_pos hfn_pos)
    have hm' := hbound_sign (-(fn : ℤ)) (by push_cast; rw [abs_neg]; exact abs_of_pos hfn_pos)
    linarith
  -- Sum the 4 terms over fn ∈ Icc 1 F2!
  have hF2_le : (F2 : ℝ) ≤ Fmax := Nat.floor_le (by positivity)
  have hIcc_card : ((Finset.Icc 1 F2).card : ℝ) = (F2 : ℝ) := by
    have : (Finset.Icc 1 F2).card = F2 := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hsum_fn : ∑ fn ∈ Finset.Icc 1 F2, (fn : ℝ) ≤ Fmax ^ (2 : ℕ) := by
    have h1 : ∑ fn ∈ Finset.Icc 1 F2, (fn : ℝ) ≤ ∑ _fn ∈ Finset.Icc 1 F2, (F2 : ℝ) :=
      Finset.sum_le_sum fun fn hfn => by exact_mod_cast (Finset.mem_Icc.mp hfn).2
    rw [Finset.sum_const, nsmul_eq_mul, hIcc_card] at h1
    have h2 := mul_le_mul hF2_le hF2_le (Nat.cast_nonneg _) (by positivity)
    linarith [sq Fmax]
  have hsum_inv : ∑ fn ∈ Finset.Icc 1 F2, (1 : ℝ) / (fn : ℝ) ≤ 1 + Real.log (F2 : ℝ) :=
    harmonic_sum_le F2 hF2_ge1
  -- Split Fmax <= Fmax1 + Fmax2 where Fmax1 = 500 * U^34, Fmax2 = 500 * (H / Δ) * U^18 / Δ^(3/2)
  have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
  have hFmax_split : Fmax = 100 * (l1 : ℝ) * Ω * U ^ (28 : ℕ) +
      100 * (l1 : ℝ) * Ω * H * U ^ (12 : ℕ) / (Δ ^ (2 : ℕ) * Real.sqrt Δ) := by
    dsimp only [Fmax, Vcut]
    have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ_pos.le
    have hrt : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
    field_simp [hH_pos.ne', hΔ_pos.ne', hrt.ne']
    rw [show Real.sqrt Δ * (Δ ^ (3 : ℕ) * U ^ (16 : ℕ) + H * Real.sqrt Δ) =
        Δ ^ (3 : ℕ) * U ^ (16 : ℕ) * Real.sqrt Δ + H * (Real.sqrt Δ * Real.sqrt Δ) by ring, hsq]; ring
  have hFmax_ub : Fmax ≤ 500 * U ^ (34 : ℕ) + 500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ)) := by
    rw [hFmax_split]
    have hl1Ω : (l1 : ℝ) * Ω ≤ 5 * U ^ (6 : ℕ) := by
      have := mul_le_mul hl1_le hΩ_hi hΩ_pos.le (by positivity)
      linarith [show 5 * U ^ (5 : ℕ) * U = 5 * U ^ (6 : ℕ) by ring]
    have ht1 : 100 * (l1 : ℝ) * Ω * U ^ (28 : ℕ) ≤ 500 * U ^ (34 : ℕ) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1Ω (by norm_num : (0 : ℝ) ≤ 100)) (pow_pos hU_pos 28).le
      linarith [show 100 * (5 * U ^ (6 : ℕ)) * U ^ (28 : ℕ) = 500 * U ^ (34 : ℕ) by ring]
    have ht2 : 100 * (l1 : ℝ) * Ω * H * U ^ (12 : ℕ) / (Δ ^ (2 : ℕ) * Real.sqrt Δ) ≤
        500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ)) := by
      have h1 := mul_le_mul_of_nonneg_left hl1Ω (by norm_num : (0 : ℝ) ≤ 100)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ H * U ^ (12 : ℕ))
      have h3 := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ Δ ^ (2 : ℕ) * Real.sqrt Δ)
      have hrewL : 100 * ((l1 : ℝ) * Ω) * (H * U ^ (12 : ℕ)) / (Δ ^ (2 : ℕ) * Real.sqrt Δ) =
          100 * (l1 : ℝ) * Ω * H * U ^ (12 : ℕ) / (Δ ^ (2 : ℕ) * Real.sqrt Δ) := by ring
      have hrewR : 100 * (5 * U ^ (6 : ℕ)) * (H * U ^ (12 : ℕ)) / (Δ ^ (2 : ℕ) * Real.sqrt Δ) =
          500 * (H / Δ) * (U ^ (18 : ℕ) / (Δ * Real.sqrt Δ)) := by
        field_simp [hΔ_pos.ne', (Real.sqrt_pos.mpr hΔ_pos).ne']; try ring
      linarith
    linarith
  have hlogF2 := h1_subrange2_log_bound hm hF2_ge1 hH_pos hU_ge1 hΔ_pos hΔ_ge1 rfl hm_eq hH_ge_Δ2 hF2_le hFmax_ub
  set B : ℝ := (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ))
  obtain ⟨hSumA, hSumB, hSumC, hSumD⟩ := h1_subrange2_sum_bounds (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0) (R1 := R1) (R2 := R2) (δ := δ) (Fmax := Fmax)
    ha_rpos hF2_ge1 hH_pos hU_pos hU_ge1 hΔ_pos hΔ_ge1 hΩ_pos hR0_pos (by positivity)
    rfl rfl rfl hΩ_inv ha_eq hR0_eq hΔ2H_U hFmax_ub hlogF2
  -- Combine sums over fn ∈ Icc 1 F2
  rw [hS2_eq_r]
  have hsum_all : ∑ fn ∈ Finset.Icc 1 F2, ((S2.filter (fun r => (fval r).natAbs = fn)).card : ℝ) ≤
      8 * ((a : ℝ) ^ (2 : ℕ) / (6 * R1)) * (∑ fn ∈ Finset.Icc 1 F2, (fn : ℝ)) +
      32 * (R2 ^ (2 : ℕ) / R1) * δ * (F2 : ℝ) +
      6 * (F2 : ℝ) +
      (24 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) / 6)) * (∑ fn ∈ Finset.Icc 1 F2, (1 : ℝ) / (fn : ℝ)) := by
    have h1 := Finset.sum_le_sum hfn_bound
    have hsplit : ∑ fn ∈ Finset.Icc 1 F2,
        2 * (4 * ((a : ℝ) ^ (2 : ℕ) * (fn : ℝ) / 6) / R1 +
          16 * (R2 ^ (2 : ℕ) / R1) * δ + 3 +
          12 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) * (fn : ℝ) / 6)) =
        8 * ((a : ℝ) ^ (2 : ℕ) / (6 * R1)) * (∑ fn ∈ Finset.Icc 1 F2, (fn : ℝ)) +
        32 * (R2 ^ (2 : ℕ) / R1) * δ * (F2 : ℝ) +
        6 * (F2 : ℝ) +
        (24 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) / 6)) * (∑ fn ∈ Finset.Icc 1 F2, (1 : ℝ) / (fn : ℝ)) := by
      have hterm_rew : ∀ fn ∈ Finset.Icc 1 F2,
          2 * (4 * ((a : ℝ) ^ (2 : ℕ) * (fn : ℝ) / 6) / R1 +
            16 * (R2 ^ (2 : ℕ) / R1) * δ + 3 +
            12 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) * (fn : ℝ) / 6)) =
          (8 * ((a : ℝ) ^ (2 : ℕ) / (6 * R1)) * (fn : ℝ) +
            32 * (R2 ^ (2 : ℕ) / R1) * δ + 6) +
          (24 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) / 6)) * ((1 : ℝ) / (fn : ℝ)) := by
        intro fn hfn
        have hfn_pos : (0 : ℝ) < (fn : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hfn).1
        have hR1_pos : 0 < R1 := by linarith
        field_simp [hR1_pos.ne', ha_rpos.ne', hfn_pos.ne']; try ring
      rw [Finset.sum_congr rfl hterm_rew, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [← Finset.mul_sum (Finset.Icc 1 F2) (fun fn => (fn : ℝ)) (8 * ((a : ℝ) ^ (2 : ℕ) / (6 * R1)))]
      rw [← Finset.mul_sum (Finset.Icc 1 F2) (fun fn => (1 : ℝ) / (fn : ℝ)) (24 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) / 6))]
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hIcc_card]
      ring
    linarith
  have hStepA := mul_le_mul_of_nonneg_left hsum_fn (by positivity : 0 ≤ 8 * ((a : ℝ) ^ (2 : ℕ) / (6 * R1)))
  have hStepB := mul_le_mul_of_nonneg_left hF2_le (by positivity : 0 ≤ 32 * (R2 ^ (2 : ℕ) / R1) * δ)
  have hStepC := mul_le_mul_of_nonneg_left hF2_le (by norm_num : (0 : ℝ) ≤ 6)
  have hStepD := mul_le_mul_of_nonneg_left hsum_inv (by positivity : 0 ≤ 24 * δ * R2 ^ (2 : ℕ) / ((a : ℝ) ^ (2 : ℕ) / 6))
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hB_rew : 10 ^ (20 : ℕ) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) =
      10 ^ (20 : ℕ) * B := by dsimp only [B]; ring
  rw [hB_rew]
  linarith

private lemma tendsto_log_rpow_div_rpow_H1 (α β : ℝ) (hβ : 0 < β) :
    Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ α / (m : ℝ) ^ β) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ α / x ^ β) atTop (𝓝 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hbase : Tendsto (fun x : ℝ => Real.log x / x ^ (β / (max α 1))) atTop (𝓝 0) := by
      have hp : 0 < β / (max α 1) := div_pos hβ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      simpa using isLittleO_log_rpow_atTop hp |>.tendsto_div_nhds_zero
    have hpos_m : 0 < max α 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hpow : Tendsto (fun x : ℝ => (Real.log x / x ^ (β / (max α 1))) ^ (max α 1)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (max α 1) = 0 := Real.zero_rpow hpos_m.ne'
      rw [← h0]
      exact ((Real.continuousAt_rpow_const 0 (max α 1) (Or.inr hpos_m.le)).tendsto).comp hbase
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
    have hlog_ge1 : 1 ≤ Real.log x := by
      have := Real.log_lt_log (Real.exp_pos 1) hx; rw [Real.log_exp] at this; exact this.le
    rw [Real.norm_of_nonneg (by positivity)]
    rw [Real.div_rpow (by linarith) (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le,
      div_mul_cancel₀ β hpos_m.ne']
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (le_max_left _ _))
      (Real.rpow_nonneg hx_pos.le _)
  exact h1.comp tendsto_natCast_atTop_atTop

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open Filter Real Finset in
open scoped Topology in
theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  have ht_log : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_U : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp ht_log
  have ht_small1 : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ (50 : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 200)) atTop (𝓝 0) :=
    OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.tendsto_log_rpow_div_rpow_H1 50 ((1 : ℝ) / 200) (by norm_num)
  have ht_log_pow : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ ((395 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 395 / 2)).comp ht_log
  have hev : ∀ᶠ m : ℕ in atTop,
      100 ≤ m ∧
      1000 ≤ (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4) ∧
      10 ^ (10 : ℕ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (40 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / 200) ∧
      10 ^ (10 : ℕ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (50 : ℕ) ≤ (Real.log (m : ℝ)) ^ (260 : ℕ) := by
    filter_upwards
      [eventually_ge_atTop 100,
       ht_U.eventually_ge_atTop 1000,
       ht_small1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10 ^ (10 : ℕ))),
       ht_log_pow.eventually_ge_atTop (10 ^ (10 : ℕ)),
       ht_log.eventually_ge_atTop 2]
      with m hm100 hU1000 hs1 hs2 hlog2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
    refine ⟨hm100, hU1000, ?_, ?_⟩
    · have hU40 : ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (40 : ℕ) = (Real.log (m : ℝ)) ^ (50 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
      rw [hU40]
      have hdiv : (Real.log (m : ℝ)) ^ (50 : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 200) < 1 / 10 ^ (10 : ℕ) := hs1
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos _)] at hdiv
      have := mul_lt_mul_of_pos_left hdiv (by norm_num : (0 : ℝ) < 10 ^ (10 : ℕ))
      linarith [show (10 ^ (10 : ℕ) : ℝ) * (1 / 10 ^ (10 : ℕ) * (m : ℝ) ^ ((1 : ℝ) / 200)) = (m : ℝ) ^ ((1 : ℝ) / 200) by ring]
    · have hU50 : ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (50 : ℕ) = (Real.log (m : ℝ)) ^ ((125 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
      have h260 : (Real.log (m : ℝ)) ^ (260 : ℕ) = (Real.log (m : ℝ)) ^ ((125 : ℝ) / 2) * (Real.log (m : ℝ)) ^ ((395 : ℝ) / 2) := by
        rw [← Real.rpow_add hlog_pos, show (125 : ℝ) / 2 + 395 / 2 = ((260 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hU50, h260]
      have := mul_le_mul_of_nonneg_left hs2 (Real.rpow_nonneg hlog_pos.le ((125 : ℝ) / 2))
      linarith
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hev
  refine ⟨M0, 10 ^ (21 : ℕ), by positivity, ?_⟩
  intro m D a l1 l2 hm
  dsimp only
  intro hD_lo hD_hi ha_lo ha_hi hl1 hl12 hl2_hi S hS
  obtain ⟨hm100, hU1000, hsmall1, hsmall2⟩ := hM0 m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)
  set Δ : ℝ := (D : ℝ) / H
  set V0 : ℝ := Δ ^ (3 : ℕ) / H * U ^ (20 : ℕ)
  set Vcut : ℝ := Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := by linarith
  have hΔ_lo : (m : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ Δ := by
    dsimp only [Δ, H]; rw [le_div_iff₀ hH_pos]
    have : (m : ℝ) ^ ((1 : ℝ) / 100) * (m : ℝ) ^ ((1 : ℝ) / 5) = (m : ℝ) ^ ((21 : ℝ) / 100) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    linarith
  have hΔ_hi : Δ ≤ (m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) := by
    dsimp only [Δ, H]; rw [div_le_iff₀ hH_pos]
    have hmul : (m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) * (m : ℝ) ^ ((1 : ℝ) / 5) =
        (m : ℝ) ^ ((3 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) := by
      have : (m : ℝ) ^ ((1 : ℝ) / 10) * (m : ℝ) ^ ((1 : ℝ) / 5) = (m : ℝ) ^ ((3 : ℝ) / 10) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      rw [div_mul_eq_mul_div, this]
    linarith
  have hD_rpos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (by positivity) hD_lo
  have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at hD_rpos; exact lt_irrefl 0 hD_rpos
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_lo
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at ha_rpos; exact lt_irrefl 0 ha_rpos
  -- Extract canonical (d0, d1, d2) and (fval r, kval r) for each r ∈ S
  have hpoint : ∀ r ∈ S,
      ∃ (v : ℝ) (f : ℤ),
        let Ω : ℝ := (a : ℝ) / Δ
        let R0 : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)
        let c2 : ℝ := (1 : ℝ) / 8 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
          ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
        let δ : ℝ := Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ)
        R0 / 40 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R0 ∧
        (∃ k : ℤ, |((a : ℝ) ^ (2 : ℕ) * (f : ℝ) / 6) * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (k : ℝ)| ≤ δ) ∧
        (|v| ≤ V0 → |(f : ℝ)| ≤ U ^ (28 : ℕ)) ∧
        (V0 < |v| →
          100 * (c2 * (R0 / 40) ^ (-(9 : ℝ) / 4)) * (R0 / 40) ≤ |(a : ℝ) ^ (2 : ℕ) * (f : ℝ) / 6| ∧
          |(f : ℝ)| ≤ 100 * (l1 : ℝ) * (H * Ω / Δ ^ (3 : ℕ)) * Vcut) := by
    intro r hr
    rcases hS r hr with ⟨d0, d1, d2, hd0g, hd0l, hd1g, hd1l, hd2g, hd2l, hhits, hc0, hc1, hc2, hvle⟩
    have hq := OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.qoppa_reduction_pointwise
      hm100 hD_pos ha_pos hl1 hl12 hH_pos hU1000 hΔ_lo hΔ_hi ha_lo ha_hi hl2_hi hsmall1 hsmall2
      hd0g hd0l hd1g hd1l hd2g hd2l hhits hc0 hc1 hc2 hvle
    rcases hq with ⟨hr1, hr2, f, k, hclose, hsub1, hsub2⟩
    exact ⟨(d2 : ℝ) - ((d0 : ℝ) + (l2 : ℝ) * (((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ))), f,
      hr1, hr2, ⟨k, hclose⟩, hsub1, hsub2⟩
  let vfun : ℕ → ℝ := fun r => if h : r ∈ S then Classical.choose (hpoint r h) else 0
  let fval : ℕ → ℤ := fun r => if h : r ∈ S then Classical.choose (Classical.choose_spec (hpoint r h)) else 0
  have hv_spec : ∀ r ∈ S,
      let Ω : ℝ := (a : ℝ) / Δ
      let R0 : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)
      let c2 : ℝ := (1 : ℝ) / 8 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) *
        ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
      let δ : ℝ := Δ ^ (2 : ℕ) / H * U ^ (25 : ℕ) / Ω ^ (6 : ℕ)
      R0 / 40 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R0 ∧
      (∃ k : ℤ, |((a : ℝ) ^ (2 : ℕ) * (fval r : ℝ) / 6) * (r : ℝ)⁻¹ + c2 * (r : ℝ) ^ (-(9 : ℝ) / 4) - (k : ℝ)| ≤ δ) ∧
      (|vfun r| ≤ V0 → |(fval r : ℝ)| ≤ U ^ (28 : ℕ)) ∧
      (V0 < |vfun r| →
        100 * (c2 * (R0 / 40) ^ (-(9 : ℝ) / 4)) * (R0 / 40) ≤ |(a : ℝ) ^ (2 : ℕ) * (fval r : ℝ) / 6| ∧
        |(fval r : ℝ)| ≤ 100 * (l1 : ℝ) * (H * Ω / Δ ^ (3 : ℕ)) * Vcut) := by
    intro r hr
    have h1 : vfun r = Classical.choose (hpoint r hr) := dif_pos hr
    have h2 : fval r = Classical.choose (Classical.choose_spec (hpoint r hr)) := dif_pos hr
    rw [h1, h2]
    exact Classical.choose_spec (Classical.choose_spec (hpoint r hr))
  set S1 := S.filter (fun r => |vfun r| ≤ V0)
  set S2 := S.filter (fun r => ¬ (|vfun r| ≤ V0))
  have hpart : S1.card + S2.card = S.card := by
    have := Finset.sum_filter_add_sum_filter_not S (fun r => |vfun r| ≤ V0) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
    exact this
  have hS1_bd := OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.h1_subrange1_bound
    (S1 := S1) (fval := fval) hm100 hD_pos ha_pos hl1 hl12 hU1000 hΔ_lo hΔ_hi ha_lo ha_hi hl2_hi hsmall1 hsmall2
    (by
      intro r hr
      have hrf := Finset.mem_filter.mp hr
      have hsp := hv_spec r hrf.1
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.2.1 hrf.2, hsp.2.2.1⟩)
  have hS2_bd := OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.h1_subrange2_bound
    (S2 := S2) (fval := fval) hm100 hD_pos ha_pos hl1 hl12 hU1000 hΔ_lo hΔ_hi ha_lo ha_hi hl2_hi hsmall1 hsmall2
    (by
      intro r hr
      have hrf := Finset.mem_filter.mp hr
      have hsp := hv_spec r hrf.1
      have hgt : V0 < |vfun r| := lt_of_not_ge hrf.2
      have h3 := hsp.2.2.2.2 hgt
      exact ⟨hsp.1, hsp.2.1, h3.1, h3.2, hsp.2.2.1⟩)
  change (S1.card : ℝ) ≤ 10 ^ (20 : ℕ) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) at hS1_bd
  change (S2.card : ℝ) ≤ 10 ^ (20 : ℕ) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) at hS2_bd
  have hScard_r : (S.card : ℝ) = (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hpart.symm
  have hB_nn : 0 ≤ (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by positivity
  have hrew1 : (10 ^ (20 : ℕ) : ℝ) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) =
      10 ^ (20 : ℕ) * ((H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ))) := by ring
  have hrew2 : (10 ^ (21 : ℕ) : ℝ) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) =
      10 ^ (21 : ℕ) * ((H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ))) := by ring
  linarith
