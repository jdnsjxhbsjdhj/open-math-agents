import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
-- (large defects |v(r)| > Vcut, Pandey 2024 Section 4.3 / Proposition 4.3):
--   (1) Exact rational remainder bounds for Shat_{a,b}(d) and shift expansions;
--   (2) Upsilon differencing identity eliminating b0^3, b0^2*v, b0^4 terms and pinning
--       3 * l1^3 * l2 * (l2 - l1) * v^2 / a^2 near a positive integer s <= 10^15 * U^33;
--   (3) Square-difference bound N_s on integers k = l1 * v for each fixed s;
--   (4) Elementary C^1 fractional-part bound (crude_frac_bound) on Qoppa = phi_k(r) + O(delta)
--       for each fixed (s, k), combined via 3-factor fiber counting.

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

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

/-- Approximation of `(u(r + l) - u(r)) / l` by `u'(r) = -u(r) / (4*r)`. -/
private lemma u_secant_approx {C r l : ℝ} (hC : 0 < C) (hr : 0 < r) (hl : 0 < l) :
    |(C * (r + l) ^ (-(1 : ℝ) / 4) - C * r ^ (-(1 : ℝ) / 4)) / l -
      (-(1 : ℝ) / 4 * C * r ^ (-(5 : ℝ) / 4))| ≤
      (5 : ℝ) / 16 * l * C * r ^ (-(9 : ℝ) / 4) := by
  let u : ℝ → ℝ := fun t => C * t ^ (-(1 : ℝ) / 4)
  let u' : ℝ → ℝ := fun t => -(1 : ℝ) / 4 * C * t ^ (-(5 : ℝ) / 4)
  let u'' : ℝ → ℝ := fun t => (5 : ℝ) / 16 * C * t ^ (-(9 : ℝ) / 4)
  have hu1 : ∀ t ∈ Set.Icc r (r + l), HasDerivAt u (u' t) t := by
    intro t ht
    have h := (Real.hasDerivAt_rpow_const (x := t) (p := -(1 : ℝ) / 4) (Or.inl (by linarith [ht.1]))).const_mul C
    exact h.congr_deriv (by dsimp only [u']; rw [show -(1 : ℝ) / 4 - 1 = -(5 : ℝ) / 4 by norm_num]; ring)
  have hu2 : ∀ t ∈ Set.Icc r (r + l), HasDerivAt u' (u'' t) t := by
    intro t ht
    have h := (Real.hasDerivAt_rpow_const (x := t) (p := -(5 : ℝ) / 4) (Or.inl (by linarith [ht.1]))).const_mul (-(1 : ℝ) / 4 * C)
    exact h.congr_deriv (by dsimp only [u'']; rw [show -(5 : ℝ) / 4 - 1 = -(9 : ℝ) / 4 by norm_num]; ring)
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope u u' (by linarith : r < r + l)
    (fun t ht => (hu1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => hu1 t ⟨ht.1.le, ht.2.le⟩)
  rw [show r + l - r = l by ring] at hslope1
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
  have hmul := mul_le_mul hu2_le (by linarith [hξ.2] : ξ - r ≤ l) (by linarith [hξ.1]) (by positivity)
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
  linarith [show 14720 * m * |a| * |b| * s ^ 2 / d ^ 6 = 14720 * (m * |a| * |b| * s ^ 2 / d ^ 6) by ring,
    show 15000 * m * |a| * |b| * s ^ 2 / d ^ 6 = 15000 * (m * |a| * |b| * s ^ 2 / d ^ 6) by ring]

/-- Polynomial bound helper for `Shat_remainder_bound`. -/
private lemma Shat_poly_bound {d a b : ℝ} (hd : 0 < d) (ha : |a| ≤ d / 4) (hb : |b| ≤ d / 4) :
    |-2 * (10 * a ^ 2 + 15 * a * b + 9 * b ^ 2) * d ^ 5 -
      (a + b) * (45 * a ^ 2 + 85 * a * b + 44 * b ^ 2) * d ^ 4 -
      4 * (9 * a ^ 4 + 45 * a ^ 3 * b + 71 * a ^ 2 * b ^ 2 + 45 * a * b ^ 3 + 9 * b ^ 4) * d ^ 3 -
      2 * (a + b) * (5 * a ^ 4 + 46 * a ^ 3 * b + 83 * a ^ 2 * b ^ 2 + 46 * a * b ^ 3 + 5 * b ^ 4) * d ^ 2 -
      4 * a * b * (a + b) ^ 2 * (5 * a ^ 2 + 14 * a * b + 5 * b ^ 2) * d -
      10 * a ^ 2 * b ^ 2 * (a + b) ^ 3| ≤ 300 * (|a| + |b|) ^ (2 : ℕ) * d ^ (5 : ℕ) := by
  set s := |a| + |b|
  have hs_nn : 0 ≤ s := by positivity
  have hs_le : s ≤ d / 2 := by linarith
  have ha_le_s : |a| ≤ s := le_add_of_nonneg_right (abs_nonneg b)
  have hb_le_s : |b| ≤ s := le_add_of_nonneg_left (abs_nonneg a)
  have hab_le_s : |a + b| ≤ s := abs_add_le a b
  have hs_sq : s ^ 2 = |a| ^ 2 + 2 * |a| * |b| + |b| ^ 2 := by dsimp only [s]; ring
  have hs4_exp : s ^ 4 = |a| ^ 4 + 4 * |a| ^ 3 * |b| + 6 * |a| ^ 2 * |b| ^ 2 + 4 * |a| * |b| ^ 3 + |b| ^ 4 := by
    dsimp only [s]; ring
  have hab_nn : 0 ≤ |a| * |b| := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  have hq1 : |10 * a ^ 2 + 15 * a * b + 9 * b ^ 2| ≤ 10 * s ^ 2 := by
    have h1 : |10 * a ^ 2 + 15 * a * b + 9 * b ^ 2| ≤ 10 * |a| ^ 2 + 15 * |a| * |b| + 9 * |b| ^ 2 := by
      have ha1 := abs_add_le (10 * a ^ 2 + 15 * a * b) (9 * b ^ 2)
      have ha2 := abs_add_le (10 * a ^ 2) (15 * a * b)
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 10),
        abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_of_pos (by norm_num : (0 : ℝ) < 9)] at ha1 ha2
      linarith
    linarith [sq_nonneg |b|]
  have hq2 : |45 * a ^ 2 + 85 * a * b + 44 * b ^ 2| ≤ 45 * s ^ 2 := by
    have h1 : |45 * a ^ 2 + 85 * a * b + 44 * b ^ 2| ≤ 45 * |a| ^ 2 + 85 * |a| * |b| + 44 * |b| ^ 2 := by
      have ha1 := abs_add_le (45 * a ^ 2 + 85 * a * b) (44 * b ^ 2)
      have ha2 := abs_add_le (45 * a ^ 2) (85 * a * b)
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 45),
        abs_of_pos (by norm_num : (0 : ℝ) < 85), abs_of_pos (by norm_num : (0 : ℝ) < 44)] at ha1 ha2
      linarith
    linarith [sq_nonneg |b|]
  have hq3 : |9 * a ^ 4 + 45 * a ^ 3 * b + 71 * a ^ 2 * b ^ 2 + 45 * a * b ^ 3 + 9 * b ^ 4| ≤ 12 * s ^ 4 := by
    have h1 : |9 * a ^ 4 + 45 * a ^ 3 * b + 71 * a ^ 2 * b ^ 2 + 45 * a * b ^ 3 + 9 * b ^ 4| ≤
        9 * |a| ^ 4 + 45 * |a| ^ 3 * |b| + 71 * |a| ^ 2 * |b| ^ 2 + 45 * |a| * |b| ^ 3 + 9 * |b| ^ 4 := by
      have ha1 := abs_add_le (9 * a ^ 4 + 45 * a ^ 3 * b + 71 * a ^ 2 * b ^ 2 + 45 * a * b ^ 3) (9 * b ^ 4)
      have ha2 := abs_add_le (9 * a ^ 4 + 45 * a ^ 3 * b + 71 * a ^ 2 * b ^ 2) (45 * a * b ^ 3)
      have ha3 := abs_add_le (9 * a ^ 4 + 45 * a ^ 3 * b) (71 * a ^ 2 * b ^ 2)
      have ha4 := abs_add_le (9 * a ^ 4) (45 * a ^ 3 * b)
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 9),
        abs_of_pos (by norm_num : (0 : ℝ) < 45), abs_of_pos (by norm_num : (0 : ℝ) < 71)] at ha1 ha2 ha3 ha4
      linarith
    have hnn : 0 ≤ 3 * |a| ^ 4 + 3 * |a| ^ 3 * |b| + |a| ^ 2 * |b| ^ 2 + 3 * |a| * |b| ^ 3 + 3 * |b| ^ 4 := by positivity
    linarith
  have hq4 : |5 * a ^ 4 + 46 * a ^ 3 * b + 83 * a ^ 2 * b ^ 2 + 46 * a * b ^ 3 + 5 * b ^ 4| ≤ 15 * s ^ 4 := by
    have h1 : |5 * a ^ 4 + 46 * a ^ 3 * b + 83 * a ^ 2 * b ^ 2 + 46 * a * b ^ 3 + 5 * b ^ 4| ≤
        5 * |a| ^ 4 + 46 * |a| ^ 3 * |b| + 83 * |a| ^ 2 * |b| ^ 2 + 46 * |a| * |b| ^ 3 + 5 * |b| ^ 4 := by
      have ha1 := abs_add_le (5 * a ^ 4 + 46 * a ^ 3 * b + 83 * a ^ 2 * b ^ 2 + 46 * a * b ^ 3) (5 * b ^ 4)
      have ha2 := abs_add_le (5 * a ^ 4 + 46 * a ^ 3 * b + 83 * a ^ 2 * b ^ 2) (46 * a * b ^ 3)
      have ha3 := abs_add_le (5 * a ^ 4 + 46 * a ^ 3 * b) (83 * a ^ 2 * b ^ 2)
      have ha4 := abs_add_le (5 * a ^ 4) (46 * a ^ 3 * b)
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos (by norm_num : (0 : ℝ) < 46), abs_of_pos (by norm_num : (0 : ℝ) < 83)] at ha1 ha2 ha3 ha4
      linarith
    have hnn : 0 ≤ 10 * |a| ^ 4 + 14 * |a| ^ 3 * |b| + 7 * |a| ^ 2 * |b| ^ 2 + 14 * |a| * |b| ^ 3 + 10 * |b| ^ 4 := by positivity
    linarith
  have hq5 : |5 * a ^ 2 + 14 * a * b + 5 * b ^ 2| ≤ 7 * s ^ 2 := by
    have h1 : |5 * a ^ 2 + 14 * a * b + 5 * b ^ 2| ≤ 5 * |a| ^ 2 + 14 * |a| * |b| + 5 * |b| ^ 2 := by
      have ha1 := abs_add_le (5 * a ^ 2 + 14 * a * b) (5 * b ^ 2)
      have ha2 := abs_add_le (5 * a ^ 2) (14 * a * b)
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos (by norm_num : (0 : ℝ) < 14)] at ha1 ha2
      linarith
    linarith [sq_nonneg |a|, sq_nonneg |b|]
  have ht1 : |-2 * (10 * a ^ 2 + 15 * a * b + 9 * b ^ 2) * d ^ 5| ≤ 20 * s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos hd 5)]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 (by norm_num : (0 : ℝ) ≤ 2)) (pow_pos hd 5).le
    linarith
  have ht2 : |(a + b) * (45 * a ^ 2 + 85 * a * b + 44 * b ^ 2) * d ^ 4| ≤ 25 * s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hd 4)]
    have h1 := mul_le_mul hab_le_s hq2 (abs_nonneg _) hs_nn
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_le (by positivity : 0 ≤ 45 * s ^ 2)) (pow_pos hd 4).le
    have h3 := mul_le_mul_of_nonneg_right h1 (pow_pos hd 4).le
    have hnn : 0 ≤ s ^ 2 * d ^ 5 := by positivity
    linarith [show d / 2 * (45 * s ^ 2) * d ^ 4 = (45 / 2) * (s ^ 2 * d ^ 5) by ring]
  have ht3 : |4 * (9 * a ^ 4 + 45 * a ^ 3 * b + 71 * a ^ 2 * b ^ 2 + 45 * a * b ^ 3 + 9 * b ^ 4) * d ^ 3| ≤
      12 * s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (pow_pos hd 3)]
    have hs2 : s ^ 2 ≤ d ^ 2 / 4 := by
      have := pow_le_pow_left₀ hs_nn hs_le 2; linarith [show (d / 2) ^ 2 = d ^ 2 / 4 by ring]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq3 (by norm_num : (0 : ℝ) ≤ 4)) (pow_pos hd 3).le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 48 * s ^ 2)) (pow_pos hd 3).le
    linarith [show 4 * (12 * s ^ 4) * d ^ 3 = 48 * s ^ 2 * s ^ 2 * d ^ 3 by ring,
      show 48 * s ^ 2 * (d ^ 2 / 4) * d ^ 3 = 12 * s ^ 2 * d ^ 5 by ring]
  have ht4 : |2 * (a + b) * (5 * a ^ 4 + 46 * a ^ 3 * b + 83 * a ^ 2 * b ^ 2 + 46 * a * b ^ 3 + 5 * b ^ 4) * d ^ 2| ≤
      4 * s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos hd 2)]
    have h1 := mul_le_mul hab_le_s hq4 (abs_nonneg _) hs_nn
    have hs3 : s ^ 3 ≤ d ^ 3 / 8 := by
      have := pow_le_pow_left₀ hs_nn hs_le 3; linarith [show (d / 2) ^ 3 = d ^ 3 / 8 by ring]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) (pow_pos hd 2).le
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs3 (by positivity : 0 ≤ 30 * s ^ 2)) (pow_pos hd 2).le
    have hnn : 0 ≤ s ^ 2 * d ^ 5 := by positivity
    linarith [show 2 * (s * (15 * s ^ 4)) * d ^ 2 = s ^ 3 * (30 * s ^ 2) * d ^ 2 by ring,
      show d ^ 3 / 8 * (30 * s ^ 2) * d ^ 2 = (15 / 4) * (s ^ 2 * d ^ 5) by ring]
  have ht5 : |4 * a * b * (a + b) ^ 2 * (5 * a ^ 2 + 14 * a * b + 5 * b ^ 2) * d| ≤ 2 * s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hd]
    have h1 : |a| * |b| ≤ s ^ 2 := mul_le_mul ha_le_s hb_le_s (abs_nonneg b) hs_nn |> fun h => by linarith [sq s]
    have h2 : |a + b| ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab_le_s 2
    have h3 : |a| * |b| * |a + b| ^ 2 ≤ s ^ 4 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have h4 := mul_le_mul h3 hq5 (abs_nonneg _) (by positivity)
    have hs4 : s ^ 4 ≤ d ^ 4 / 16 := by
      have := pow_le_pow_left₀ hs_nn hs_le 4; linarith [show (d / 2) ^ 4 = d ^ 4 / 16 by ring]
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 4)) hd.le
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs4 (by positivity : 0 ≤ 28 * s ^ 2)) hd.le
    have hnn : 0 ≤ s ^ 2 * d ^ 5 := by positivity
    linarith [show 4 * (s ^ 4 * (7 * s ^ 2)) * d = s ^ 4 * (28 * s ^ 2) * d by ring,
      show d ^ 4 / 16 * (28 * s ^ 2) * d = (7 / 4) * (s ^ 2 * d ^ 5) by ring]
  have ht6 : |10 * a ^ 2 * b ^ 2 * (a + b) ^ 3| ≤ s ^ 2 * d ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have h1 : |a| ^ 2 * |b| ^ 2 ≤ s ^ 4 := by
      have ha2 : |a| ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha_le_s 2
      have hb2 : |b| ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb_le_s 2
      have := mul_le_mul ha2 hb2 (sq_nonneg _) (sq_nonneg _); linarith
    have h2 : |a + b| ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hab_le_s 3
    have h3 : |a| ^ 2 * |b| ^ 2 * |a + b| ^ 3 ≤ s ^ 7 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have hs5 : s ^ 5 ≤ d ^ 5 / 32 := by
      have := pow_le_pow_left₀ hs_nn hs_le 5; linarith [show (d / 2) ^ 5 = d ^ 5 / 32 by ring]
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 10)
    have h5 := mul_le_mul_of_nonneg_left hs5 (by positivity : 0 ≤ 10 * s ^ 2)
    have hnn : 0 ≤ s ^ 2 * d ^ 5 := by positivity
    linarith [show 10 * s ^ 7 = 10 * s ^ 2 * s ^ 5 by ring,
      show 10 * s ^ 2 * (d ^ 5 / 32) = (5 / 16) * (s ^ 2 * d ^ 5) by ring]
  set P1 := -2 * (10 * a ^ 2 + 15 * a * b + 9 * b ^ 2) * d ^ 5
  set P2 := (a + b) * (45 * a ^ 2 + 85 * a * b + 44 * b ^ 2) * d ^ 4
  set P3 := 4 * (9 * a ^ 4 + 45 * a ^ 3 * b + 71 * a ^ 2 * b ^ 2 + 45 * a * b ^ 3 + 9 * b ^ 4) * d ^ 3
  set P4 := 2 * (a + b) * (5 * a ^ 4 + 46 * a ^ 3 * b + 83 * a ^ 2 * b ^ 2 + 46 * a * b ^ 3 + 5 * b ^ 4) * d ^ 2
  set P5 := 4 * a * b * (a + b) ^ 2 * (5 * a ^ 2 + 14 * a * b + 5 * b ^ 2) * d
  set P6 := 10 * a ^ 2 * b ^ 2 * (a + b) ^ 3
  have ha1 := abs_sub (P1 - P2 - P3 - P4 - P5) P6
  have ha2 := abs_sub (P1 - P2 - P3 - P4) P5
  have ha3 := abs_sub (P1 - P2 - P3) P4
  have ha4 := abs_sub (P1 - P2) P3
  have ha5 := abs_sub P1 P2
  have hnn : 0 ≤ s ^ 2 * d ^ 5 := by positivity
  linarith

/-- Exact rational remainder bound for `Shat_{a, b}(d)`. -/
private lemma Shat_remainder_bound {m d a b : ℝ}
    (hm : 0 < m) (hd : 0 < d) (ha : |a| ≤ d / 4) (hb : |b| ≤ d / 4) :
    |((-(b - a) * (m / d ^ 2) + (b + a) * (m / (d + a) ^ 2) -
        (b + a) * (m / (d + b) ^ 2) + (b - a) * (m / (d + a + b) ^ 2)) -
      (m * a ^ 3 / (d ^ 2 * (d + a) ^ 2) - m * a ^ 3 / ((d + b) ^ 2 * (d + a + b) ^ 2))) -
      (m / d ^ 5) * (-4 * a * b ^ 3 + (10 * a * b ^ 4 + 10 * a ^ 2 * b ^ 3) / d)| ≤
      20000 * m * |a| * |b| ^ (3 : ℕ) * (|a| + |b|) ^ (2 : ℕ) / d ^ (7 : ℕ) := by
  have hda : d / 2 ≤ d + a := by linarith [(abs_le.mp ha).1]
  have hdb : d / 2 ≤ d + b := by linarith [(abs_le.mp hb).1]
  have hdab : d / 2 ≤ d + a + b := by linarith [(abs_le.mp ha).1, (abs_le.mp hb).1]
  have hda_pos : 0 < d + a := by linarith
  have hdb_pos : 0 < d + b := by linarith
  have hdab_pos : 0 < d + a + b := by linarith
  have hid :
      ((-(b - a) * (m / d ^ 2) + (b + a) * (m / (d + a) ^ 2) -
          (b + a) * (m / (d + b) ^ 2) + (b - a) * (m / (d + a + b) ^ 2)) -
        (m * a ^ 3 / (d ^ 2 * (d + a) ^ 2) - m * a ^ 3 / ((d + b) ^ 2 * (d + a + b) ^ 2))) -
        (m / d ^ 5) * (-4 * a * b ^ 3 + (10 * a * b ^ 4 + 10 * a ^ 2 * b ^ 3) / d) =
      m * a * b ^ 3 *
        (-2 * (10 * a ^ 2 + 15 * a * b + 9 * b ^ 2) * d ^ 5 -
          (a + b) * (45 * a ^ 2 + 85 * a * b + 44 * b ^ 2) * d ^ 4 -
          4 * (9 * a ^ 4 + 45 * a ^ 3 * b + 71 * a ^ 2 * b ^ 2 + 45 * a * b ^ 3 + 9 * b ^ 4) * d ^ 3 -
          2 * (a + b) * (5 * a ^ 4 + 46 * a ^ 3 * b + 83 * a ^ 2 * b ^ 2 + 46 * a * b ^ 3 + 5 * b ^ 4) * d ^ 2 -
          4 * a * b * (a + b) ^ 2 * (5 * a ^ 2 + 14 * a * b + 5 * b ^ 2) * d -
          10 * a ^ 2 * b ^ 2 * (a + b) ^ 3) /
        (d ^ 6 * (d + a) ^ 2 * (d + b) ^ 2 * (d + a + b) ^ 2) := by
    field_simp [hd.ne', hda_pos.ne', hdb_pos.ne', hdab_pos.ne']
    ring
  rw [hid, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hm,
    abs_of_pos (by positivity : 0 < d ^ 6 * (d + a) ^ 2 * (d + b) ^ 2 * (d + a + b) ^ 2)]
  set s := |a| + |b|
  have hpoly_le := Shat_poly_bound hd ha hb
  change _ ≤ 300 * s ^ (2 : ℕ) * d ^ (5 : ℕ) at hpoly_le
  have hden_ge : d ^ (12 : ℕ) / 64 ≤ d ^ 6 * (d + a) ^ 2 * (d + b) ^ 2 * (d + a + b) ^ 2 := by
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
    have := mul_le_mul_of_nonneg_left h123 (pow_pos hd 6).le
    linarith [show d ^ 6 * (d ^ 6 / 64) = d ^ 12 / 64 by ring]
  have hnum_le := mul_le_mul_of_nonneg_left hpoly_le (by positivity : 0 ≤ m * |a| * |b| ^ (3 : ℕ))
  have hdiv := (div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ d ^ 6 * (d + a) ^ 2 * (d + b) ^ 2 * (d + a + b) ^ 2)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
  have hrhs : m * |a| * |b| ^ (3 : ℕ) * (300 * s ^ 2 * d ^ 5) / (d ^ 12 / 64) =
      19200 * m * |a| * |b| ^ (3 : ℕ) * s ^ 2 / d ^ 7 := by
    field_simp [hd.ne']; try ring
  have hnn : 0 ≤ m * |a| * |b| ^ (3 : ℕ) * s ^ 2 / d ^ 7 := by positivity
  linarith [show 19200 * m * |a| * |b| ^ (3 : ℕ) * s ^ 2 / d ^ 7 =
      19200 * (m * |a| * |b| ^ (3 : ℕ) * s ^ 2 / d ^ 7) by ring,
    show 20000 * m * |a| * |b| ^ (3 : ℕ) * s ^ 2 / d ^ 7 =
      20000 * (m * |a| * |b| ^ (3 : ℕ) * s ^ 2 / d ^ 7) by ring]

/-- Shift bound `|1 / (d + b)^5 - (1 / d^5 - 5 * b / d^6)| <= 5000 * b^2 / d^7`. -/
private lemma inv_pow5_shift_bound {d b : ℝ} (hd : 0 < d) (hb : |b| ≤ d / 4) :
    |1 / (d + b) ^ (5 : ℕ) - (1 / d ^ (5 : ℕ) - 5 * b / d ^ (6 : ℕ))| ≤
      5000 * b ^ (2 : ℕ) / d ^ (7 : ℕ) := by
  have hdb : d / 2 ≤ d + b := by linarith [(abs_le.mp hb).1]
  have hdb_pos : 0 < d + b := by linarith
  have hid : 1 / (d + b) ^ (5 : ℕ) - (1 / d ^ (5 : ℕ) - 5 * b / d ^ (6 : ℕ)) =
      b ^ 2 * (5 * b ^ 4 + 24 * b ^ 3 * d + 45 * b ^ 2 * d ^ 2 + 40 * b * d ^ 3 + 15 * d ^ 4) /
        (d ^ 6 * (d + b) ^ 5) := by
    field_simp [hd.ne', hdb_pos.ne']; try ring
  rw [hid, abs_div, abs_mul, abs_of_nonneg (sq_nonneg b),
    abs_of_pos (by positivity : 0 < d ^ 6 * (d + b) ^ 5)]
  have hbd : |b| ≤ d := by linarith
  have hpoly : |5 * b ^ 4 + 24 * b ^ 3 * d + 45 * b ^ 2 * d ^ 2 + 40 * b * d ^ 3 + 15 * d ^ 4| ≤ 129 * d ^ 4 := by
    have h1 := abs_add_le (5 * b ^ 4 + 24 * b ^ 3 * d + 45 * b ^ 2 * d ^ 2 + 40 * b * d ^ 3) (15 * d ^ 4)
    have h2 := abs_add_le (5 * b ^ 4 + 24 * b ^ 3 * d + 45 * b ^ 2 * d ^ 2) (40 * b * d ^ 3)
    have h3 := abs_add_le (5 * b ^ 4 + 24 * b ^ 3 * d) (45 * b ^ 2 * d ^ 2)
    have h4 := abs_add_le (5 * b ^ 4) (24 * b ^ 3 * d)
    simp only [abs_mul, abs_pow, abs_of_pos hd, abs_of_pos (by norm_num : (0 : ℝ) < 5),
      abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_pos (by norm_num : (0 : ℝ) < 45),
      abs_of_pos (by norm_num : (0 : ℝ) < 40), abs_of_pos (by norm_num : (0 : ℝ) < 15)] at h1 h2 h3 h4
    have hb4 : |b| ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ (abs_nonneg b) hbd 4
    have hb3 : |b| ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ (abs_nonneg b) hbd 3
    have hb2 : |b| ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (abs_nonneg b) hbd 2
    have t3 : |b| ^ 3 * d ≤ d ^ 4 := by have := mul_le_mul_of_nonneg_right hb3 hd.le; linarith [show d ^ 3 * d = d ^ 4 by ring]
    have t2 : |b| ^ 2 * d ^ 2 ≤ d ^ 4 := by have := mul_le_mul_of_nonneg_right hb2 (sq_nonneg d); linarith [show d ^ 2 * d ^ 2 = d ^ 4 by ring]
    have t1 : |b| * d ^ 3 ≤ d ^ 4 := by have := mul_le_mul_of_nonneg_right hbd (pow_pos hd 3).le; linarith [show d * d ^ 3 = d ^ 4 by ring]
    linarith
  have hden : d ^ 11 / 32 ≤ d ^ 6 * (d + b) ^ 5 := by
    have h5 : d ^ 5 / 32 ≤ (d + b) ^ 5 := by
      have := pow_le_pow_left₀ (by positivity) hdb 5
      linarith [show (d / 2) ^ 5 = d ^ 5 / 32 by ring]
    have := mul_le_mul_of_nonneg_left h5 (pow_pos hd 6).le
    linarith [show d ^ 6 * (d ^ 5 / 32) = d ^ 11 / 32 by ring]
  have hdiv := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (sq_nonneg b))
    (by positivity : 0 ≤ d ^ 6 * (d + b) ^ 5)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hrhs : b ^ 2 * (129 * d ^ 4) / (d ^ 11 / 32) = 4128 * b ^ 2 / d ^ 7 := by
    field_simp [hd.ne']; try ring
  have hnn : 0 ≤ b ^ 2 / d ^ 7 := by positivity
  linarith [show 4128 * b ^ 2 / d ^ 7 = 4128 * (b ^ 2 / d ^ 7) by ring,
    show 5000 * b ^ 2 / d ^ 7 = 5000 * (b ^ 2 / d ^ 7) by ring]

/-- Shift bound `|1 / (d + b)^6 - 1 / d^6| <= 5000 * |b| / d^7`. -/
private lemma inv_pow6_shift_bound {d b : ℝ} (hd : 0 < d) (hb : |b| ≤ d / 4) :
    |1 / (d + b) ^ (6 : ℕ) - 1 / d ^ (6 : ℕ)| ≤ 5000 * |b| / d ^ (7 : ℕ) := by
  have hdb : d / 2 ≤ d + b := by linarith [(abs_le.mp hb).1]
  have hdb_pos : 0 < d + b := by linarith
  have hid : 1 / (d + b) ^ (6 : ℕ) - 1 / d ^ (6 : ℕ) =
      -b * (b ^ 5 + 6 * b ^ 4 * d + 15 * b ^ 3 * d ^ 2 + 20 * b ^ 2 * d ^ 3 + 15 * b * d ^ 4 + 6 * d ^ 5) /
        (d ^ 6 * (d + b) ^ 6) := by
    field_simp [hd.ne', hdb_pos.ne']; try ring
  rw [hid, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < d ^ 6 * (d + b) ^ 6)]
  have hbd : |b| ≤ d := by linarith
  have hpoly : |b ^ 5 + 6 * b ^ 4 * d + 15 * b ^ 3 * d ^ 2 + 20 * b ^ 2 * d ^ 3 + 15 * b * d ^ 4 + 6 * d ^ 5| ≤ 63 * d ^ 5 := by
    have h1 := abs_add_le (b ^ 5 + 6 * b ^ 4 * d + 15 * b ^ 3 * d ^ 2 + 20 * b ^ 2 * d ^ 3 + 15 * b * d ^ 4) (6 * d ^ 5)
    have h2 := abs_add_le (b ^ 5 + 6 * b ^ 4 * d + 15 * b ^ 3 * d ^ 2 + 20 * b ^ 2 * d ^ 3) (15 * b * d ^ 4)
    have h3 := abs_add_le (b ^ 5 + 6 * b ^ 4 * d + 15 * b ^ 3 * d ^ 2) (20 * b ^ 2 * d ^ 3)
    have h4 := abs_add_le (b ^ 5 + 6 * b ^ 4 * d) (15 * b ^ 3 * d ^ 2)
    have h5 := abs_add_le (b ^ 5) (6 * b ^ 4 * d)
    simp only [abs_mul, abs_pow, abs_of_pos hd, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h1 h2 h3 h4 h5
    have hb5 : |b| ^ 5 ≤ d ^ 5 := pow_le_pow_left₀ (abs_nonneg b) hbd 5
    have hb4 : |b| ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ (abs_nonneg b) hbd 4
    have hb3 : |b| ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ (abs_nonneg b) hbd 3
    have hb2 : |b| ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (abs_nonneg b) hbd 2
    have t4 : |b| ^ 4 * d ≤ d ^ 5 := by have := mul_le_mul_of_nonneg_right hb4 hd.le; linarith [show d ^ 4 * d = d ^ 5 by ring]
    have t3 : |b| ^ 3 * d ^ 2 ≤ d ^ 5 := by have := mul_le_mul_of_nonneg_right hb3 (sq_nonneg d); linarith [show d ^ 3 * d ^ 2 = d ^ 5 by ring]
    have t2 : |b| ^ 2 * d ^ 3 ≤ d ^ 5 := by have := mul_le_mul_of_nonneg_right hb2 (pow_pos hd 3).le; linarith [show d ^ 2 * d ^ 3 = d ^ 5 by ring]
    have t1 : |b| * d ^ 4 ≤ d ^ 5 := by have := mul_le_mul_of_nonneg_right hbd (pow_pos hd 4).le; linarith [show d * d ^ 4 = d ^ 5 by ring]
    linarith
  have hden : d ^ 12 / 64 ≤ d ^ 6 * (d + b) ^ 6 := by
    have h6 : d ^ 6 / 64 ≤ (d + b) ^ 6 := by
      have := pow_le_pow_left₀ (by positivity) hdb 6
      linarith [show (d / 2) ^ 6 = d ^ 6 / 64 by ring]
    have := mul_le_mul_of_nonneg_left h6 (pow_pos hd 6).le
    linarith [show d ^ 6 * (d ^ 6 / 64) = d ^ 12 / 64 by ring]
  have hdiv := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (abs_nonneg b))
    (by positivity : 0 ≤ d ^ 6 * (d + b) ^ 6)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hrhs : |b| * (63 * d ^ 5) / (d ^ 12 / 64) = 4032 * |b| / d ^ 7 := by
    field_simp [hd.ne']; try ring
  have hnn : 0 ≤ |b| / d ^ 7 := by positivity
  linarith [show 4032 * |b| / d ^ 7 = 4032 * (|b| / d ^ 7) by ring,
    show 5000 * |b| / d ^ 7 = 5000 * (|b| / d ^ 7) by ring]

/-- Half-a shift cancellation `|(-4*a/d^5 + 10*a^2/d^6) - (-4*a/(d + a/2)^5)| <= 50 * a^3 / d^7`. -/
private lemma shift_half_a_bound {d a : ℝ} (hd : 0 < d) (ha_pos : 0 < a) (ha_le : a ≤ d) :
    |(-4 * a / d ^ (5 : ℕ) + 10 * a ^ (2 : ℕ) / d ^ (6 : ℕ)) - (-4 * a / (d + a / 2) ^ (5 : ℕ))| ≤
      50 * a ^ (3 : ℕ) / d ^ (7 : ℕ) := by
  have hda_pos : 0 < d + a / 2 := by linarith
  have ha2d_pos : 0 < a + 2 * d := by linarith
  have hid : (-4 * a / d ^ (5 : ℕ) + 10 * a ^ (2 : ℕ) / d ^ (6 : ℕ)) - (-4 * a / (d + a / 2) ^ (5 : ℕ)) =
      2 * a ^ 3 * (5 * a ^ 4 + 48 * a ^ 3 * d + 180 * a ^ 2 * d ^ 2 + 320 * a * d ^ 3 + 240 * d ^ 4) /
        (d ^ 6 * (a + 2 * d) ^ 5) := by
    field_simp [hd.ne', hda_pos.ne', ha2d_pos.ne']; try ring
  rw [hid, abs_of_pos (by positivity)]
  have hpoly : 5 * a ^ 4 + 48 * a ^ 3 * d + 180 * a ^ 2 * d ^ 2 + 320 * a * d ^ 3 + 240 * d ^ 4 ≤ 793 * d ^ 4 := by
    have ha4 : a ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ ha_pos.le ha_le 4
    have ha3 : a ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ ha_pos.le ha_le 3
    have ha2 : a ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ ha_pos.le ha_le 2
    have t3 : a ^ 3 * d ≤ d ^ 4 := by have := mul_le_mul_of_nonneg_right ha3 hd.le; linarith [show d ^ 3 * d = d ^ 4 by ring]
    have t2 : a ^ 2 * d ^ 2 ≤ d ^ 4 := by have := mul_le_mul_of_nonneg_right ha2 (sq_nonneg d); linarith [show d ^ 2 * d ^ 2 = d ^ 4 by ring]
    have t1 : a * d ^ 3 ≤ d ^ 4 := by have := mul_le_mul_of_nonneg_right ha_le (pow_pos hd 3).le; linarith [show d * d ^ 3 = d ^ 4 by ring]
    linarith
  have hden : 32 * d ^ 11 ≤ d ^ 6 * (a + 2 * d) ^ 5 := by
    have h5 : 32 * d ^ 5 ≤ (a + 2 * d) ^ 5 := by
      have := pow_le_pow_left₀ (by positivity) (show 2 * d ≤ a + 2 * d by linarith) 5
      linarith [show (2 * d) ^ 5 = 32 * d ^ 5 by ring]
    have := mul_le_mul_of_nonneg_left h5 (pow_pos hd 6).le
    linarith [show d ^ 6 * (32 * d ^ 5) = 32 * d ^ 11 by ring]
  have hdiv := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 2 * a ^ 3))
    (by positivity : 0 ≤ d ^ 6 * (a + 2 * d) ^ 5)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hrhs : 2 * a ^ 3 * (793 * d ^ 4) / (32 * d ^ 11) = (1586 / 32) * a ^ 3 / d ^ 7 := by
    field_simp [hd.ne']; try ring
  have hnn : 0 ≤ a ^ 3 / d ^ 7 := by positivity
  linarith [show (1586 / 32 : ℝ) * a ^ 3 / d ^ 7 = (1586 / 32) * (a ^ 3 / d ^ 7) by ring,
    show (50 : ℝ) * a ^ 3 / d ^ 7 = 50 * (a ^ 3 / d ^ 7) by ring]

/-- Wrapper for ancestor `hit_approx`. -/
private lemma hit_approx_H2 {m D d : ℕ} (hD_pos : 1 ≤ D) (hd_gt : D < d)
    (hhit : ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊) :
    ∃ q : ℕ, 0 ≤ (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ∧
      (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) / (D : ℝ) ^ (2 : ℕ) :=
  OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1.hit_approx hD_pos hd_gt hhit

/-- Integer approximation `|Qoppa - fz| <= 4 * l2 * H / D^2`. -/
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
    exact hit_approx_H2 hD_pos hx_gt hhit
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

/-- Shared scale inequalities for H2 (with `H, U, Δ, Ω, R0` explicit). -/
private lemma h2_scale_bounds {m D a : ℕ} {H U Δ Ω R0 : ℝ}
    (hm : 100 ≤ m) (hD_pos : 1 ≤ D) (ha_pos : 1 ≤ a)
    (hH_def : H = (m : ℝ) ^ ((1 : ℝ) / 5))
    (_hU_def : U = (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hΔ_def : Δ = (D : ℝ) / H)
    (hΩ_def : Ω = (a : ℝ) / Δ)
    (hR0_def : R0 = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ))
    (hU_big : (10 : ℝ) ^ (15 : ℕ) ≤ U)
    (hΔ_lo : (m : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ Δ)
    (hΔ_hi : Δ ≤ (m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ))
    (ha_lo : Δ / U ^ ((3 : ℝ) / 4) ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ Δ * U)
    (hsmall1 : (10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / 200))
    (hsmall2 : (10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ) ≤ (Real.log (m : ℝ)) ^ (260 : ℕ)) :
    U ^ (-(3 : ℝ) / 4) ≤ Ω ∧
    Ω ≤ U ∧
    1 / Ω ≤ U ∧
    1 / Ω ^ (12 : ℕ) ≤ U ^ (9 : ℕ) ∧
    (D : ℝ) = H * Δ ∧
    (a : ℝ) = Δ * Ω ∧
    (m : ℝ) = H ^ (5 : ℕ) ∧
    R0 = H * Ω ^ (3 : ℕ) / Δ ∧
    Δ ^ (2 : ℕ) / H * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ 1 ∧
    (10 : ℝ) ^ (19 : ℕ) * U ^ (150 : ℕ) ≤ Real.sqrt Δ ∧
    (10 : ℝ) ^ (38 : ℕ) * U ^ (300 : ℕ) ≤ Δ ∧
    Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ H ∧
    (10 : ℝ) ^ (20 : ℕ) * U ^ (140 : ℕ) ≤ R0 ∧
    4 * (a : ℝ) ≤ (D : ℝ) ∧
    10 / Δ ≤ R0 / 100 := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hH_pos : 0 < H := by rw [hH_def]; exact Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := by positivity
  have hU_ge1 : 1 ≤ U := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) by norm_num]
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
  have hΩ_inv12 : 1 / Ω ^ (12 : ℕ) ≤ U ^ (9 : ℕ) := by
    rw [div_le_iff₀ (pow_pos hΩ_pos 12)]
    have hpow := pow_le_pow_left₀ (by positivity) hΩ_lo 12
    have hpow_eq : (U ^ (-(3 : ℝ) / 4)) ^ (12 : ℕ) = U ^ (-(9 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU_pos.le]; norm_num
    rw [hpow_eq] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (pow_pos hU_pos 9).le
    have h1 : U ^ (9 : ℕ) * U ^ (-(9 : ℝ)) = 1 := by
      rw [← Real.rpow_natCast U 9, ← Real.rpow_add hU_pos]; norm_num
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
  have hΔ2H_U : Δ ^ (2 : ℕ) / H * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hΔ2H (by positivity : 0 ≤ (10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ))
    have h2 : 1 / (Real.log (m : ℝ)) ^ (260 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (pow_pos hlog_pos 260)]
      exact hsmall2
    exact h1.trans h2
  have hsqrtΔ_big : (10 : ℝ) ^ (19 : ℕ) * U ^ (150 : ℕ) ≤ Real.sqrt Δ := by
    have hsq := Real.sqrt_le_sqrt hΔ_lo
    rw [Real.sqrt_div (by positivity), hm100_eq, Real.sqrt_sq hm200_pos.le] at hsq
    have hrt2 : Real.sqrt 2 ≤ 2 := by
      have : (Real.sqrt 2) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (2 : ℕ) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      have hnn := Real.sqrt_nonneg 2
      by_contra hlt; have hlt' := not_le.mp hlt
      have := pow_lt_pow_left₀ hlt' (by norm_num) (by norm_num : 2 ≠ 0); linarith
    have hdiv : (m : ℝ) ^ ((1 : ℝ) / 200) / 2 ≤ (m : ℝ) ^ ((1 : ℝ) / 200) / Real.sqrt 2 :=
      div_le_div_of_nonneg_left hm200_pos.le (Real.sqrt_pos.mpr (by norm_num)) hrt2
    have h19 : (10 : ℝ) ^ (19 : ℕ) * U ^ (150 : ℕ) ≤ (10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ) / 2 := by
      have : (0 : ℝ) ≤ U ^ (150 : ℕ) := by positivity
      norm_num; linarith
    linarith [hsmall1]
  have hΔ_big : (10 : ℝ) ^ (38 : ℕ) * U ^ (300 : ℕ) ≤ Δ := by
    have h1 := pow_le_pow_left₀ (by positivity) hsqrtΔ_big 2
    rw [Real.sq_sqrt hΔ_pos.le, mul_pow] at h1
    have h2 : (U ^ (150 : ℕ)) ^ (2 : ℕ) = U ^ (300 : ℕ) := by ring
    rw [h2] at h1; norm_num at h1 ⊢; exact h1
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by linarith [one_le_pow₀ hU_ge1 (n := 300), show (1 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num]
  have hH_ge_Δ2 : Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ H := by
    have h1 : Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) / H ≤ 1 := by
      linarith [show Δ ^ (2 : ℕ) / H * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) =
        Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) / H by ring]
    exact (div_le_iff₀ hH_pos).mp h1 |> fun h => by linarith
  have hR0_big : (10 : ℝ) ^ (20 : ℕ) * U ^ (140 : ℕ) ≤ R0 := by
    rw [hR0_eq, le_div_iff₀ hΔ_pos]
    have hΩ3 : 1 / U ^ (3 : ℕ) ≤ Ω ^ (3 : ℕ) := by
      have h1 : 1 / U ≤ Ω := by
        have := (div_le_iff₀ hΩ_pos).mp hΩ_inv; rw [div_le_iff₀ hU_pos]; linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 3; rwa [div_pow, one_pow] at h2
    have h1 := mul_le_mul hH_ge_Δ2 hΩ3 (by positivity) (by positivity)
    have hrew : Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) * (1 / U ^ (3 : ℕ)) =
        (10 : ℝ) ^ (20 : ℕ) * U ^ (147 : ℕ) * Δ ^ (2 : ℕ) := by field_simp [hU_pos.ne']; try ring
    have hU140 : U ^ (140 : ℕ) ≤ U ^ (147 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have hΔ2 : Δ ≤ Δ ^ (2 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hΔ_ge1 hΔ_pos.le; linarith [sq Δ]
    have hstep : (10 : ℝ) ^ (20 : ℕ) * U ^ (140 : ℕ) * Δ ≤ (10 : ℝ) ^ (20 : ℕ) * U ^ (147 : ℕ) * Δ ^ (2 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul hU140 hΔ2 hΔ_pos.le (by positivity)) (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ))
      have hl : (10 : ℝ) ^ (20 : ℕ) * (U ^ (140 : ℕ) * Δ) = (10 : ℝ) ^ (20 : ℕ) * U ^ (140 : ℕ) * Δ := by ring
      have hr : (10 : ℝ) ^ (20 : ℕ) * (U ^ (147 : ℕ) * Δ ^ (2 : ℕ)) = (10 : ℝ) ^ (20 : ℕ) * U ^ (147 : ℕ) * Δ ^ (2 : ℕ) := by ring
      rwa [hl, hr] at hmul
    rw [hrew] at h1
    exact hstep.trans h1
  have ha_le_D4 : 4 * (a : ℝ) ≤ (D : ℝ) := by
    rw [ha_eq, hD_eq]
    have hU_le_H : 4 * U ≤ H := by
      have hΔsq1 : (1 : ℝ) ≤ Δ ^ (2 : ℕ) := one_le_pow₀ hΔ_ge1
      have hU150 : U ≤ U ^ (150 : ℕ) := by
        have := pow_le_pow_right₀ hU_ge1 (show 1 ≤ 150 by omega); rwa [pow_one] at this
      have h1 := mul_le_mul hΔsq1 hU150 hU_pos.le (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ))
      have h4 : (4 : ℝ) * U ≤ (10 : ℝ) ^ (20 : ℕ) * U := mul_le_mul_of_nonneg_right (by norm_num) hU_pos.le
      have h3 : (10 : ℝ) ^ (20 : ℕ) * (1 * U) ≤ Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) := by
        linarith [show (10 : ℝ) ^ (20 : ℕ) * (Δ ^ (2 : ℕ) * U ^ (150 : ℕ)) = Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) by ring]
      linarith [hH_ge_Δ2]
    have h1 := mul_le_mul_of_nonneg_right hU_le_H hΔ_pos.le
    have h2 := mul_le_mul_of_nonneg_left hΩ_hi hΔ_pos.le
    linarith
  have hΔ_small : 10 / Δ ≤ R0 / 100 := by
    have h1 : 10 / Δ ≤ 10 := div_le_self (by norm_num) hΔ_ge1
    have h2 : 1000 ≤ R0 := by linarith [one_le_pow₀ hU_ge1 (n := 140), show (1000 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) by norm_num]
    linarith
  exact ⟨hΩ_lo, hΩ_hi, hΩ_inv, hΩ_inv12, hD_eq, ha_eq, hm_eq, hR0_eq, hΔ2H_U,
    hsqrtΔ_big, hΔ_big, hH_ge_Δ2, hR0_big, ha_le_D4, hΔ_small⟩

/-- Range and `u_approx_d` setup for all three `d0, d1, d2`. -/
private lemma h2_r_ap_setup {m D a l1 l2 r d0 d1 d2 : ℕ}
    {H U Δ Ω R0 : ℝ}
    (hm : 100 ≤ m) (hD_pos : 1 ≤ D) (ha_pos : 1 ≤ a) (hl12 : l1 < l2)
    (hd0_gt : D < d0) (hd0_le : d0 ≤ 2 * D)
    (hd1_gt : D < d1) (hd1_le : d1 ≤ 2 * D)
    (hd2_gt : D < d2) (hd2_le : d2 ≤ 2 * D)
    (hH_pos : 0 < H) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω) (hR0_pos : 0 < R0)
    (hH_def : H = (m : ℝ) ^ ((1 : ℝ) / 5))
    (hΔ_def : Δ = (D : ℝ) / H)
    (hR0_def : R0 = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ))
    (hΩ_hi : Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (ha_eq : (a : ℝ) = Δ * Ω) (hR0_eq : R0 = H * Ω ^ (3 : ℕ) / Δ)
    (hΔ_big : (10 : ℝ) ^ (38 : ℕ) * U ^ (300 : ℕ) ≤ Δ)
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ H)
    (hR0_big : (10 : ℝ) ^ (20 : ℕ) * U ^ (140 : ℕ) ≤ R0)
    (ha_le_D4 : 4 * (a : ℝ) ≤ (D : ℝ))
    (hΔ_small : 10 / Δ ≤ R0 / 100)
    (hc0 : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)| ≤ 10 / Δ)
    (hc1 : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l1 : ℕ) : ℝ)| ≤ 10 / Δ)
    (hc2 : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l2 : ℕ) : ℝ)| ≤ 10 / Δ) :
    R0 / 40 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R0 ∧
    |(d0 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ) ∧
    |(d1 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r + l1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ) ∧
    |(d2 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r + l2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ) := by
  have hm1 : 1 ≤ m := by omega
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
  have hU5 : U ^ (5 : ℕ) ≤ U ^ (140 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
  have hrl1_lo : R0 / 40 ≤ ((r + l1 : ℕ) : ℝ) := by push_cast; linarith
  have hrl1_hi : ((r + l1 : ℕ) : ℝ) ≤ 4 * R0 := by
    push_cast
    have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
    linarith [hR0_big]
  have hrl2_lo : R0 / 40 ≤ ((r + l2 : ℕ) : ℝ) := by push_cast; linarith
  have hrl2_hi : ((r + l2 : ℕ) : ℝ) ≤ 4 * R0 := by push_cast; linarith [hR0_big]
  have hu_err_bound : 28000 * (D : ℝ) / (R0 * Δ) + (a : ℝ) ^ (2 : ℕ) / (4 * (D : ℝ)) ≤
      30000 * Δ / Ω ^ (3 : ℕ) := by
    have ht1 : (D : ℝ) / (R0 * Δ) = Δ / Ω ^ (3 : ℕ) := by
      rw [hD_eq, hR0_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']
    have ht2 : (a : ℝ) ^ (2 : ℕ) / (4 * (D : ℝ)) ≤ Δ / Ω ^ (3 : ℕ) := by
      rw [ha_eq, hD_eq, mul_pow]
      have hrew : Δ ^ 2 * Ω ^ 2 / (4 * (H * Δ)) = Δ * Ω ^ 2 / (4 * H) := by
        field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
      rw [hrew, div_le_div_iff₀ (by positivity) (pow_pos hΩ_pos 3)]
      have hΩ5 : Ω ^ (5 : ℕ) ≤ U ^ (150 : ℕ) :=
        (pow_le_pow_left₀ hΩ_pos.le hΩ_hi 5).trans (pow_le_pow_right₀ hU_ge1 (by omega))
      have hΔ1 : (1 : ℝ) ≤ Δ ^ (2 : ℕ) := one_le_pow₀ (by linarith [one_le_pow₀ hU_ge1 (n := 300), show (1 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num])
      have hH_ge : Ω ^ (5 : ℕ) ≤ 4 * H := by
        have := mul_le_mul hΔ1 hΩ5 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ))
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
  have hd2_ap : |(d2 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r + l2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ) := by
    have h1 := u_approx_d (ρ := ((r + l2 : ℕ) : ℝ)) hm1 hD_pos ha_pos hd2_gt hd2_le ha_le_D4
      (by rwa [← hR0_def]) (by rwa [← hR0_def]) (by rwa [← hΔ_eq_raw, ← hR0_def]) (by rwa [← hΔ_eq_raw])
    rw [← hR0_def, ← hΔ_eq_raw] at h1
    exact h1.trans hu_err_bound
  exact ⟨hr_lo, hr_hi, hd0_ap, hd1_ap, hd2_ap⟩

-- Setup bounds on `u0, b0, b0_mod, v, b1, b2, b3` for large defects.
set_option maxHeartbeats 1200000 in
private lemma h2_u0_b0_v_setup {m D a l1 l2 r d0 d1 d2 : ℕ}
    {H U Δ Ω R0 Cma u0 b0 b0_mod v b1 b2 b3 : ℝ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hD_rpos : (0 : ℝ) < (D : ℝ)) (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hl1 : 1 ≤ l1) (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hH_pos : 0 < H) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hR0_pos : 0 < R0) (hCma_pos : 0 < Cma) (hu0_pos : 0 < u0) (hr_pos : (0 : ℝ) < (r : ℝ))
    (hΩ_inv : 1 / Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (hR0_def : R0 = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ))
    (hR0_eq : R0 = H * Ω ^ (3 : ℕ) / Δ)
    (hCma_def : Cma = ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4))
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ 1)
    (hΔ_big : (10 : ℝ) ^ (38 : ℕ) * U ^ (300 : ℕ) ≤ Δ)
    (hr_lo : R0 / 40 ≤ (r : ℝ)) (hr_hi : (r : ℝ) ≤ 2 * R0)
    (hu0_def : u0 = ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4))
    (hb0_def : b0 = ((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ))
    (hb0_mod_def : b0_mod = -(1 : ℝ) / 4 * u0 / (r : ℝ))
    (hv_def : v = (d2 : ℝ) - ((d0 : ℝ) + (l2 : ℝ) * (((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ))))
    (hb1_def : b1 = (d1 : ℝ) - (d0 : ℝ))
    (hb2_def : b2 = (d2 : ℝ) - (d0 : ℝ))
    (hb3_def : b3 = (d2 : ℝ) - (d1 : ℝ))
    (hd0_ap : |(d0 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ))
    (hd1_ap : |(d1 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r + l1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ))
    (hd2_ap : |(d2 : ℝ) + (a : ℝ) / 2 - ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((r + l2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)| ≤ 30000 * Δ / Ω ^ (3 : ℕ)) :
    u0 ^ (4 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ) ∧
    (D : ℝ) / 2 ≤ u0 ∧ u0 ≤ 3 * (D : ℝ) ∧
    |b0 - b0_mod| ≤ 61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) ∧
    Δ ^ (2 : ℕ) / (16 * Ω ^ (3 : ℕ)) ≤ -b0_mod ∧ |b0_mod| ≤ 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ∧
    Δ ^ (2 : ℕ) / (20 * Ω ^ (3 : ℕ)) ≤ -b0 ∧ |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ∧
    |v| ≤ 122000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ)) ∧
    |v| ≤ |b0| ∧
    b1 = (l1 : ℝ) * b0 ∧ b2 = (l2 : ℝ) * b0 + v ∧ b3 = ((l2 : ℝ) - (l1 : ℝ)) * b0 + v ∧
    |b1| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ∧
    |b2| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ∧
    |b3| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ∧
    160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ≤ (D : ℝ) / 4 := by
  have hU_pos : 0 < U := by linarith
  let ufun : ℝ → ℝ := fun t => ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / t) ^ ((1 : ℝ) / 4)
  have hufun_eq : ∀ t : ℝ, 0 < t → ufun t = Cma * t ^ (-(1 : ℝ) / 4) := by
    intro t ht
    dsimp only [ufun]; rw [hCma_def]
    rw [Real.div_rpow (by positivity) ht.le, show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by norm_num,
      Real.rpow_neg ht.le, div_eq_mul_inv]
  have hu0_pow4 : u0 ^ (4 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ) := by
    rw [hu0_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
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
    have := pow_lt_pow_left₀ (not_le.mp hlt) hu0_pos.le (by norm_num : 4 ≠ 0); linarith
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
    have := pow_lt_pow_left₀ (not_le.mp hlt) (by positivity) (by norm_num : 4 ≠ 0); linarith
  have hb0_mod_eq : b0_mod = -(1 : ℝ) / 4 * Cma * (r : ℝ) ^ (-(5 : ℝ) / 4) := by
    rw [hb0_mod_def, hu0_def,
      show ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) = Cma * (r : ℝ) ^ (-(1 : ℝ) / 4) from hufun_eq (r : ℝ) hr_pos]
    have hpow : (r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ) = (r : ℝ) ^ (-(5 : ℝ) / 4) := by
      rw [show (r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ) = (r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hr_pos]; norm_num
    rw [mul_div_assoc, mul_div_assoc, hpow]; ring
  -- Helper for secant error of any l with 0 < l <= 5 * U^5
  have hsec_bound : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ 5 * U ^ (5 : ℕ) →
      |(ufun ((r + l : ℕ) : ℝ) - ufun (r : ℝ)) / (l : ℝ) - b0_mod| ≤ 1000 * Δ / ((l : ℝ) * Ω ^ (3 : ℕ)) := by
    intro l hl1 hl_hi
    have hl_rpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
    have hsec := u_secant_approx hCma_pos hr_pos hl_rpos
    have huf1 : ufun ((r + l : ℕ) : ℝ) = Cma * ((r : ℝ) + (l : ℝ)) ^ (-(1 : ℝ) / 4) := by
      rw [Nat.cast_add]; exact hufun_eq _ (by linarith)
    have huf0 : ufun (r : ℝ) = Cma * (r : ℝ) ^ (-(1 : ℝ) / 4) := hufun_eq _ hr_pos
    rw [← huf1, ← huf0, ← hb0_mod_eq] at hsec
    have hrew : Cma * (r : ℝ) ^ (-(9 : ℝ) / 4) = u0 / (r : ℝ) ^ (2 : ℕ) := by
      rw [hu0_def, show ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) = Cma * (r : ℝ) ^ (-(1 : ℝ) / 4) from hufun_eq (r : ℝ) hr_pos,
        mul_div_assoc]
      congr 1; rw [← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_sub hr_pos]; norm_num
    have h1 : (5 : ℝ) / 16 * (l : ℝ) * (Cma * (r : ℝ) ^ (-(9 : ℝ) / 4)) ≤ 1500 * (l : ℝ) * (D : ℝ) / R0 ^ (2 : ℕ) := by
      rw [hrew]
      have hr2 : (R0 / 40) ^ (2 : ℕ) ≤ (r : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hr_lo 2
      have hdiv : u0 / (r : ℝ) ^ (2 : ℕ) ≤ 3 * (D : ℝ) / (R0 / 40) ^ (2 : ℕ) :=
        (div_le_div_of_nonneg_right hu0_hi (pow_pos hr_pos 2).le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hr2)
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (5 : ℝ) / 16 * (l : ℝ))
      have hrhs : (5 : ℝ) / 16 * (l : ℝ) * (3 * (D : ℝ) / (R0 / 40) ^ (2 : ℕ)) =
          1500 * (l : ℝ) * (D : ℝ) / R0 ^ (2 : ℕ) := by field_simp [hR0_pos.ne']; try ring
      linarith
    have h2 : 1500 * (l : ℝ) * (D : ℝ) / R0 ^ (2 : ℕ) ≤ 1000 * Δ / ((l : ℝ) * Ω ^ (3 : ℕ)) := by
      rw [hD_eq, hR0_eq]
      have hrew2 : 1500 * (l : ℝ) * (H * Δ) / (H * Ω ^ (3 : ℕ) / Δ) ^ (2 : ℕ) =
          (1500 * (l : ℝ) ^ (2 : ℕ) * (Δ ^ (2 : ℕ) / H) / Ω ^ (3 : ℕ)) * (Δ / ((l : ℝ) * Ω ^ (3 : ℕ))) := by
        field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hl_rpos.ne']; try ring
      rw [hrew2]
      have hfac : 1500 * (l : ℝ) ^ (2 : ℕ) * (Δ ^ (2 : ℕ) / H) / Ω ^ (3 : ℕ) ≤ 1000 := by
        have hl2 : (l : ℝ) ^ (2 : ℕ) ≤ 25 * U ^ (10 : ℕ) := by
          have := pow_le_pow_left₀ hl_rpos.le hl_hi 2; linarith [show (5 * U ^ (5 : ℕ)) ^ (2 : ℕ) = 25 * U ^ (10 : ℕ) by ring]
        have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
          have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
        have hU13 : U ^ (13 : ℕ) ≤ U ^ (150 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        have hprod : 1500 * (l : ℝ) ^ (2 : ℕ) / Ω ^ (3 : ℕ) ≤ 37500 * U ^ (150 : ℕ) := by
          rw [div_eq_mul_inv, ← one_div]
          have h1' := mul_le_mul hl2 hΩinv3 (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 1500)
          linarith [show 25 * U ^ (10 : ℕ) * U ^ (3 : ℕ) = 25 * U ^ (13 : ℕ) by ring]
        have hmul := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)
        rw [show 1500 * (l : ℝ) ^ (2 : ℕ) * (Δ ^ (2 : ℕ) / H) / Ω ^ (3 : ℕ) =
          1500 * (l : ℝ) ^ (2 : ℕ) / Ω ^ (3 : ℕ) * (Δ ^ (2 : ℕ) / H) by ring]
        linarith [hΔ2H_U]
      have hmul := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ Δ / ((l : ℝ) * Ω ^ (3 : ℕ)))
      linarith [show 1000 * (Δ / ((l : ℝ) * Ω ^ (3 : ℕ))) = 1000 * Δ / ((l : ℝ) * Ω ^ (3 : ℕ)) by ring]
    linarith [show (5 : ℝ) / 16 * (l : ℝ) * Cma * (r : ℝ) ^ (-(9 : ℝ) / 4) =
      (5 : ℝ) / 16 * (l : ℝ) * (Cma * (r : ℝ) ^ (-(9 : ℝ) / 4)) by ring]
  have hl1_le_hi : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := le_trans (by exact_mod_cast hl12.le) hl2_hi
  have hb0_err : |b0 - b0_mod| ≤ 61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) := by
    have hsec1 := hsec_bound l1 hl1 hl1_le_hi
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
    have htri := abs_add_le (b0 - (ufun ((r + l1 : ℕ) : ℝ) - ufun (r : ℝ)) / (l1 : ℝ))
      ((ufun ((r + l1 : ℕ) : ℝ) - ufun (r : ℝ)) / (l1 : ℝ) - b0_mod)
    rw [sub_add_sub_cancel] at htri
    linarith [show 60000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) + 1000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) =
      61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) by ring]
  have hb0_mod_lo : Δ ^ (2 : ℕ) / (16 * Ω ^ (3 : ℕ)) ≤ -b0_mod := by
    rw [hb0_mod_def]
    have hneg : -(-(1 : ℝ) / 4 * u0 / (r : ℝ)) = u0 / (4 * (r : ℝ)) := by ring
    rw [hneg]
    have h1 : (D : ℝ) / 2 / (4 * (2 * R0)) ≤ u0 / (4 * (r : ℝ)) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans
        (div_le_div_of_nonneg_right hu0_lo (by positivity))
    have hlhs : (D : ℝ) / 2 / (4 * (2 * R0)) = Δ ^ (2 : ℕ) / (16 * Ω ^ (3 : ℕ)) := by
      rw [hD_eq, hR0_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    linarith
  have hb0_mod_abs : |b0_mod| ≤ 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    rw [hb0_mod_def, abs_div, abs_mul, abs_of_neg (by norm_num : -(1 : ℝ) / 4 < 0), abs_of_pos hu0_pos, abs_of_pos hr_pos]
    have h1 : (1 : ℝ) / 4 * u0 / (r : ℝ) ≤ (1 : ℝ) / 4 * (3 * (D : ℝ)) / (R0 / 40) :=
      (div_le_div_of_nonneg_right (by linarith) hr_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hr_lo)
    have hrhs : (1 : ℝ) / 4 * (3 * (D : ℝ)) / (R0 / 40) = 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
      rw [hD_eq, hR0_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    linarith
  have h61_small : 61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) ≤ Δ ^ (2 : ℕ) / (80 * Ω ^ (3 : ℕ)) := by
    have hl1_ge : (1 : ℝ) ≤ (l1 : ℝ) := by exact_mod_cast hl1
    have hΔ_ge : (61000 * 80 : ℝ) ≤ Δ := by
      linarith [one_le_pow₀ hU_ge1 (n := 300), show (61000 * 80 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 61000 * Δ * 80 ≤ Δ ^ (2 : ℕ) * (l1 : ℝ) := by
      have ha' := mul_le_mul_of_nonneg_right hΔ_ge hΔ_pos.le
      have hb' := le_mul_of_one_le_right (sq_nonneg Δ) hl1_ge
      linarith [sq Δ]
    have := mul_le_mul_of_nonneg_right h1 (pow_pos hΩ_pos 3).le
    linarith
  have hb0_lo : Δ ^ (2 : ℕ) / (20 * Ω ^ (3 : ℕ)) ≤ -b0 := by
    have h1 := (abs_le.mp hb0_err).2
    have hpos : 0 ≤ Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by positivity
    linarith [show Δ ^ (2 : ℕ) / (16 * Ω ^ (3 : ℕ)) = (1 / 16) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) by ring,
      show Δ ^ (2 : ℕ) / (80 * Ω ^ (3 : ℕ)) = (1 / 80) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) by ring,
      show Δ ^ (2 : ℕ) / (20 * Ω ^ (3 : ℕ)) = (1 / 20) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) by ring]
  have hb0_abs : |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    have htri := abs_add_le (b0 - b0_mod) b0_mod
    rw [sub_add_cancel] at htri
    have hpos : 0 ≤ Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by positivity
    linarith [show Δ ^ (2 : ℕ) / (80 * Ω ^ (3 : ℕ)) = (1 / 80) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) by ring,
      show 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 30 * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) by ring,
      show 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 31 * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) by ring]
  have hv_ub : |v| ≤ 122000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ)) := by
    have hsec2 := hsec_bound l2 (by omega) hl2_hi
    have hdiff2 : |((d2 : ℝ) - (d0 : ℝ)) - (l2 : ℝ) * b0_mod| ≤ 61000 * Δ / Ω ^ (3 : ℕ) := by
      have hrew : ((d2 : ℝ) - (d0 : ℝ)) - (l2 : ℝ) * b0_mod =
          (((d2 : ℝ) + (a : ℝ) / 2 - ufun ((r + l2 : ℕ) : ℝ)) -
           ((d0 : ℝ) + (a : ℝ) / 2 - ufun (r : ℝ))) +
          (l2 : ℝ) * ((ufun ((r + l2 : ℕ) : ℝ) - ufun (r : ℝ)) / (l2 : ℝ) - b0_mod) := by
        field_simp [hl2_rpos.ne']; try ring
      rw [hrew]
      have ha1 := (abs_sub _ _).trans (add_le_add hd2_ap hd0_ap)
      have ha2 : |(l2 : ℝ) * ((ufun ((r + l2 : ℕ) : ℝ) - ufun (r : ℝ)) / (l2 : ℝ) - b0_mod)| ≤
          1000 * Δ / Ω ^ (3 : ℕ) := by
        rw [abs_mul, abs_of_pos hl2_rpos]
        have := mul_le_mul_of_nonneg_left hsec2 hl2_rpos.le
        have hrew2 : (l2 : ℝ) * (1000 * Δ / ((l2 : ℝ) * Ω ^ (3 : ℕ))) = 1000 * Δ / Ω ^ (3 : ℕ) := by
          field_simp [hl2_rpos.ne', hΩ_pos.ne']
        linarith
      have htri := abs_add_le (((d2 : ℝ) + (a : ℝ) / 2 - ufun ((r + l2 : ℕ) : ℝ)) -
           ((d0 : ℝ) + (a : ℝ) / 2 - ufun (r : ℝ)))
          ((l2 : ℝ) * ((ufun ((r + l2 : ℕ) : ℝ) - ufun (r : ℝ)) / (l2 : ℝ) - b0_mod))
      linarith [show 30000 * Δ / Ω ^ (3 : ℕ) + 30000 * Δ / Ω ^ (3 : ℕ) + 1000 * Δ / Ω ^ (3 : ℕ) =
        61000 * Δ / Ω ^ (3 : ℕ) by ring]
    have hv_rew : v = (((d2 : ℝ) - (d0 : ℝ)) - (l2 : ℝ) * b0_mod) - (l2 : ℝ) * (b0 - b0_mod) := by
      rw [hv_def, hb0_def]; ring
    rw [hv_rew]
    have htri := abs_sub (((d2 : ℝ) - (d0 : ℝ)) - (l2 : ℝ) * b0_mod) ((l2 : ℝ) * (b0 - b0_mod))
    have h2 : |(l2 : ℝ) * (b0 - b0_mod)| ≤ 61000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ)) := by
      rw [abs_mul, abs_of_pos hl2_rpos]
      have := mul_le_mul_of_nonneg_left hb0_err hl2_rpos.le
      have hrew : (l2 : ℝ) * (61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ))) =
          61000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ)) := by ring
      linarith
    have h1 : 61000 * Δ / Ω ^ (3 : ℕ) ≤ 61000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ)) := by
      have hratio : (1 : ℝ) ≤ (l2 : ℝ) / (l1 : ℝ) := (one_le_div hl1_rpos).mpr (by exact_mod_cast hl12.le)
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 61000))
        (by positivity : 0 ≤ Δ / Ω ^ (3 : ℕ))
      linarith [show 61000 * Δ / Ω ^ (3 : ℕ) = 61000 * 1 * (Δ / Ω ^ (3 : ℕ)) by ring]
    linarith
  have hv_le_U5 : |v| ≤ 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) := by
    have hl1_ge1 : (1 : ℝ) ≤ (l1 : ℝ) := by exact_mod_cast hl1
    have hrat : (l2 : ℝ) / (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := (div_le_self hl2_rpos.le hl1_ge1).trans hl2_hi
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by norm_num : (0 : ℝ) ≤ 122000))
      (by positivity : 0 ≤ Δ / Ω ^ (3 : ℕ))
    linarith [show 122000 * (5 * U ^ (5 : ℕ)) * (Δ / Ω ^ (3 : ℕ)) = 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) by ring]
  have hv_le_b0 : |v| ≤ |b0| := by
    have hb0_abs_lo : Δ ^ (2 : ℕ) / (20 * Ω ^ (3 : ℕ)) ≤ |b0| := by
      have := neg_le_abs b0; linarith
    have h1 : 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) ≤ Δ ^ (2 : ℕ) / (20 * Ω ^ (3 : ℕ)) := by
      have hΔ_ge : 20 * 610000 * U ^ (5 : ℕ) ≤ Δ := by
        have hU5 : U ^ (5 : ℕ) ≤ U ^ (300 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        have hconst : (20 * 610000 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) := by norm_num
        have := mul_le_mul hconst hU5 (by positivity) (by positivity)
        linarith [hΔ_big]
      have hmul := mul_le_mul_of_nonneg_right hΔ_ge (by positivity : 0 ≤ Δ / (20 * Ω ^ (3 : ℕ)))
      have hlhs : 20 * 610000 * U ^ (5 : ℕ) * (Δ / (20 * Ω ^ (3 : ℕ))) = 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) := by
        field_simp [hΩ_pos.ne']; try ring
      have hrhs : Δ * (Δ / (20 * Ω ^ (3 : ℕ))) = Δ ^ (2 : ℕ) / (20 * Ω ^ (3 : ℕ)) := by ring
      linarith
    linarith
  have hb1_eq : b1 = (l1 : ℝ) * b0 := by rw [hb1_def, hb0_def]; field_simp [hl1_rpos.ne']
  have hb2_eq : b2 = (l2 : ℝ) * b0 + v := by rw [hb2_def, hv_def, hb0_def]; ring
  have hb3_eq : b3 = ((l2 : ℝ) - (l1 : ℝ)) * b0 + v := by rw [hb3_def, hv_def, hb0_def]; field_simp [hl1_rpos.ne']; try ring
  have hb1_abs : |b1| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    rw [hb1_eq, abs_mul, abs_of_pos hl1_rpos]
    have hmul := mul_le_mul hl1_le_hi hb0_abs (abs_nonneg b0) (by positivity)
    have h155 : 5 * U ^ (5 : ℕ) * (31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) = 155 * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) := by ring
    have h160 : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 160 * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) := by ring
    rw [h155] at hmul; rw [h160]
    exact hmul.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hv_le_5 : |v| ≤ 5 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    have hU5_ge1 : (1 : ℝ) ≤ U ^ (5 : ℕ) := one_le_pow₀ hU_ge1
    have hpos : 0 ≤ Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by positivity
    have h2 : |v| ≤ Δ ^ (2 : ℕ) / (20 * Ω ^ (3 : ℕ)) := by
      have hΔ_ge : 20 * 610000 * U ^ (5 : ℕ) ≤ Δ := by
        have hU5 : U ^ (5 : ℕ) ≤ U ^ (300 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        have := mul_le_mul (show (20 * 610000 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num) hU5 (by positivity) (by positivity)
        linarith [hΔ_big]
      have hmul := mul_le_mul_of_nonneg_right hΔ_ge (by positivity : 0 ≤ Δ / (20 * Ω ^ (3 : ℕ)))
      have hlhs : 20 * 610000 * U ^ (5 : ℕ) * (Δ / (20 * Ω ^ (3 : ℕ))) = 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) := by
        field_simp [hΩ_pos.ne']; try ring
      have hrhs : Δ * (Δ / (20 * Ω ^ (3 : ℕ))) = Δ ^ (2 : ℕ) / (20 * Ω ^ (3 : ℕ)) := by ring
      linarith
    have h3 : Δ ^ (2 : ℕ) / (20 * Ω ^ (3 : ℕ)) ≤ 5 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 20 ≤ 5 * U ^ (5 : ℕ) by linarith) hpos
      linarith [show (1 : ℝ) / 20 * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) = Δ ^ (2 : ℕ) / (20 * Ω ^ (3 : ℕ)) by ring,
        show 5 * U ^ (5 : ℕ) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) = 5 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) by ring]
    exact h2.trans h3
  have hb2_abs : |b2| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    rw [hb2_eq]
    have h1 := abs_add_le ((l2 : ℝ) * b0) v
    rw [abs_mul, abs_of_pos hl2_rpos] at h1
    have h2 := mul_le_mul hl2_hi hb0_abs (abs_nonneg b0) (by positivity)
    linarith [show 5 * U ^ (5 : ℕ) * (31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) + 5 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) =
      160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) by ring]
  have hb3_abs : |b3| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    rw [hb3_eq]
    have h1 := abs_add_le (((l2 : ℝ) - (l1 : ℝ)) * b0) v
    have hl21_pos : (0 : ℝ) < (l2 : ℝ) - (l1 : ℝ) := by
      have : (l1 : ℝ) < (l2 : ℝ) := by exact_mod_cast hl12
      linarith
    rw [abs_mul, abs_of_pos hl21_pos] at h1
    have hl21_le : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := by linarith
    have h2 := mul_le_mul hl21_le hb0_abs (abs_nonneg b0) (by positivity)
    linarith [show 5 * U ^ (5 : ℕ) * (31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) + 5 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) =
      160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) by ring]
  have hb_small_D : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ≤ (D : ℝ) / 4 := by
    rw [hD_eq]
    have hrew : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) =
        (640 * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) * (Δ / H)) * (H * Δ / 4) := by
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew]
    have hfac : 640 * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) * (Δ / H) ≤ 1 := by
      have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
        have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
      have hU8 : U ^ (8 : ℕ) ≤ U ^ (150 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hΔ1 : (1 : ℝ) ≤ Δ := by
        linarith [one_le_pow₀ hU_ge1 (n := 300), show (1 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num]
      have hΔ_le : Δ / H ≤ Δ ^ (2 : ℕ) / H := by
        apply div_le_div_of_nonneg_right _ hH_pos.le
        have := mul_le_mul_of_nonneg_left hΔ1 hΔ_pos.le; linarith [sq Δ]
      have hprod : 640 * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) ≤ (10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ) := by
        rw [div_eq_mul_inv, ← one_div]
        have := mul_le_mul_of_nonneg_left hΩinv3 (by positivity : 0 ≤ 640 * U ^ (5 : ℕ))
        have hrew2 : 640 * U ^ (5 : ℕ) * U ^ (3 : ℕ) = 640 * U ^ (8 : ℕ) := by ring
        have hconst : (640 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) := by norm_num
        have := mul_le_mul hconst hU8 (by positivity) (by positivity)
        linarith
      have := mul_le_mul hprod hΔ_le (by positivity) (by positivity)
      linarith [hΔ2H_U]
    exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans (by rw [one_mul])
  exact ⟨hu0_pow4, hu0_lo, hu0_hi, hb0_err, hb0_mod_lo, hb0_mod_abs, hb0_lo, hb0_abs,
    hv_ub, hv_le_b0, hb1_eq, hb2_eq, hb3_eq, hb1_abs, hb2_abs, hb3_abs, hb_small_D⟩

/-- Integer approximation for a single `Shat_{a, b}(d)` term. -/
private lemma Shat_close_int {m D a d d' l : ℕ} {H Δ Ω U : ℝ}
    (hD_pos : 1 ≤ D) (ha_pos : 1 ≤ a) (hd_gt : D < d) (hd'_gt : D < d')
    (hH_pos : 0 < H) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hH_def : H = (m : ℝ) ^ ((1 : ℝ) / 5))
    (hD_eq : (D : ℝ) = H * Δ) (ha_eq : (a : ℝ) = Δ * Ω)
    (hΩ_hi : Ω ≤ U) (hΩ_inv : 1 / Ω ≤ U)
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ 1)
    (hΔ_big : (10 : ℝ) ^ (38 : ℕ) * U ^ (300 : ℕ) ≤ Δ)
    (hb_abs : |(d' : ℝ) - (d : ℝ)| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hh0 : ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊)
    (hh0a : ∃ q : ℕ, m ≤ q * (d + a) ^ 2 ∧ q * (d + a) ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊)
    (hh1 : ∃ q : ℕ, m ≤ q * d' ^ 2 ∧ q * d' ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊)
    (hh1a : ∃ q : ℕ, m ≤ q * (d' + a) ^ 2 ∧ q * (d' + a) ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊)
    (hRa_diff : |((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
      (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d' : ℝ) ^ (2 : ℕ) * ((d' : ℝ) + (a : ℝ)) ^ (2 : ℕ))) - (-(l : ℤ) : ℝ)| ≤ 20 / Δ) :
    let b : ℝ := (d' : ℝ) - (d : ℝ)
    ∃ sz : ℤ,
      |((-(b - (a : ℝ)) * ((m : ℝ) / (d : ℝ) ^ 2) + (b + (a : ℝ)) * ((m : ℝ) / ((d : ℝ) + (a : ℝ)) ^ 2) -
          (b + (a : ℝ)) * ((m : ℝ) / ((d : ℝ) + b) ^ 2) + (b - (a : ℝ)) * ((m : ℝ) / ((d : ℝ) + (a : ℝ) + b) ^ 2)) -
        ((m : ℝ) * (a : ℝ) ^ 3 / ((d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2) -
          (m : ℝ) * (a : ℝ) ^ 3 / (((d : ℝ) + b) ^ 2 * ((d : ℝ) + (a : ℝ) + b) ^ 2))) - (sz : ℝ)| ≤ 21 / Δ := by
  intro b
  rcases hit_approx_H2 hD_pos hd_gt hh0 with ⟨q0, hq0_lo, hq0_hi⟩
  rcases hit_approx_H2 hD_pos (by omega : D < d + a) hh0a with ⟨q0a, hq0a_lo, hq0a_hi⟩
  rcases hit_approx_H2 hD_pos hd'_gt hh1 with ⟨q1, hq1_lo, hq1_hi⟩
  rcases hit_approx_H2 hD_pos (by omega : D < d' + a) hh1a with ⟨q1a, hq1a_lo, hq1a_hi⟩
  set bz : ℤ := (d' : ℤ) - (d : ℤ)
  have hbz : (bz : ℝ) = b := by dsimp only [bz, b]; push_cast; ring
  set sz : ℤ := -(bz - (a : ℤ)) * (q0 : ℤ) + (bz + (a : ℤ)) * (q0a : ℤ) -
    (bz + (a : ℤ)) * (q1 : ℤ) + (bz - (a : ℤ)) * (q1a : ℤ) - (-(l : ℤ))
  refine ⟨sz, ?_⟩
  have hdb : (d : ℝ) + b = (d' : ℝ) := by dsimp only [b]; ring
  have hdab : (d : ℝ) + (a : ℝ) + b = ((d' + a : ℕ) : ℝ) := by dsimp only [b]; push_cast; ring
  have hda : (d : ℝ) + (a : ℝ) = ((d + a : ℕ) : ℝ) := by push_cast; rfl
  set e0 := (q0 : ℝ) - (m : ℝ) / (d : ℝ) ^ 2
  set e0a := (q0a : ℝ) - (m : ℝ) / ((d + a : ℕ) : ℝ) ^ 2
  set e1 := (q1 : ℝ) - (m : ℝ) / (d' : ℝ) ^ 2
  set e1a := (q1a : ℝ) - (m : ℝ) / ((d' + a : ℕ) : ℝ) ^ 2
  have hrew :
      ((-(b - (a : ℝ)) * ((m : ℝ) / (d : ℝ) ^ 2) + (b + (a : ℝ)) * ((m : ℝ) / ((d : ℝ) + (a : ℝ)) ^ 2) -
          (b + (a : ℝ)) * ((m : ℝ) / ((d : ℝ) + b) ^ 2) + (b - (a : ℝ)) * ((m : ℝ) / ((d : ℝ) + (a : ℝ) + b) ^ 2)) -
        ((m : ℝ) * (a : ℝ) ^ 3 / ((d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2) -
          (m : ℝ) * (a : ℝ) ^ 3 / (((d : ℝ) + b) ^ 2 * ((d : ℝ) + (a : ℝ) + b) ^ 2))) - (sz : ℝ) =
      ((b - (a : ℝ)) * (e0 - e1a) + (b + (a : ℝ)) * (e1 - e0a)) -
        (((m : ℝ) * (a : ℝ) ^ 3 / ((d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2) -
          (m : ℝ) * (a : ℝ) ^ 3 / ((d' : ℝ) ^ 2 * ((d' : ℝ) + (a : ℝ)) ^ 2)) - (-(l : ℤ) : ℝ)) := by
    rw [hdb, hdab, hda]
    dsimp only [sz, e0, e0a, e1, e1a]
    push_cast; rw [hbz]; ring
  rw [hrew]
  set Mε := H / (D : ℝ) ^ (2 : ℕ)
  have hMε_eq : (m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ) ^ (2 : ℕ) = Mε := by dsimp only [Mε]; rw [← hH_def]
  rw [hMε_eq] at hq0_hi hq0a_hi hq1_hi hq1a_hi
  have he01 : |e0 - e1a| ≤ Mε := by rw [abs_le]; constructor <;> linarith
  have he10 : |e1 - e0a| ≤ Mε := by rw [abs_le]; constructor <;> linarith
  have hba_le : |b - (a : ℝ)| ≤ |b| + (a : ℝ) := by
    have := abs_sub b (a : ℝ); rwa [abs_of_pos (by exact_mod_cast ha_pos : (0 : ℝ) < (a : ℝ))] at this
  have hbp_le : |b + (a : ℝ)| ≤ |b| + (a : ℝ) := by
    have := abs_add_le b (a : ℝ); rwa [abs_of_pos (by exact_mod_cast ha_pos : (0 : ℝ) < (a : ℝ))] at this
  have hS_err : |(b - (a : ℝ)) * (e0 - e1a) + (b + (a : ℝ)) * (e1 - e0a)| ≤ 2 * (|b| + (a : ℝ)) * Mε := by
    calc
      |(b - (a : ℝ)) * (e0 - e1a) + (b + (a : ℝ)) * (e1 - e0a)|
          ≤ |(b - (a : ℝ)) * (e0 - e1a)| + |(b + (a : ℝ)) * (e1 - e0a)| := abs_add_le _ _
      _ = |b - (a : ℝ)| * |e0 - e1a| + |b + (a : ℝ)| * |e1 - e0a| := by rw [abs_mul, abs_mul]
      _ ≤ (|b| + (a : ℝ)) * Mε + (|b| + (a : ℝ)) * Mε := add_le_add
            (mul_le_mul hba_le he01 (abs_nonneg _) (by positivity))
            (mul_le_mul hbp_le he10 (abs_nonneg _) (by positivity))
      _ = 2 * (|b| + (a : ℝ)) * Mε := by ring
  have hS_small : 2 * (|b| + (a : ℝ)) * Mε ≤ 1 / Δ := by
    have hMε2 : Mε = 1 / (H * Δ ^ (2 : ℕ)) := by
      dsimp only [Mε]; rw [hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']
    rw [hMε2]
    have hΔ1 : (1 : ℝ) ≤ Δ := by
      linarith [one_le_pow₀ hU_ge1 (n := 300), show (1 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num]
    have ha_le_b : (a : ℝ) ≤ U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
      rw [ha_eq, le_div_iff₀ (pow_pos hΩ_pos 3)]
      have hΩ4 : Ω ^ (4 : ℕ) ≤ U ^ (5 : ℕ) :=
        (pow_le_pow_left₀ hΩ_pos.le hΩ_hi 4).trans (pow_le_pow_right₀ hU_ge1 (by omega))
      have hΔ2 : Δ ≤ Δ ^ (2 : ℕ) := by
        have := mul_le_mul_of_nonneg_left hΔ1 hΔ_pos.le; linarith [sq Δ]
      have := mul_le_mul hΩ4 hΔ2 hΔ_pos.le (by positivity)
      linarith [show Δ * Ω * Ω ^ (3 : ℕ) = Ω ^ (4 : ℕ) * Δ by ring]
    have hsum_le : |b| + (a : ℝ) ≤ 161 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
      have : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) + U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) =
          161 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity : 0 ≤ 1 / (H * Δ ^ (2 : ℕ)))
    have hrew2 : 2 * (161 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * (1 / (H * Δ ^ (2 : ℕ))) =
        (322 * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) * (Δ / H)) * (1 / Δ) := by
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew2] at hmul
    have hfac : 322 * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) * (Δ / H) ≤ 1 := by
      have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
        have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
      have hU8 : U ^ (8 : ℕ) ≤ U ^ (150 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hΔ_le : Δ / H ≤ Δ ^ (2 : ℕ) / H := by
        apply div_le_div_of_nonneg_right _ hH_pos.le
        have := mul_le_mul_of_nonneg_left hΔ1 hΔ_pos.le; linarith [sq Δ]
      have hprod : 322 * U ^ (5 : ℕ) / Ω ^ (3 : ℕ) ≤ (10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ) := by
        rw [div_eq_mul_inv, ← one_div]
        have h1' := mul_le_mul_of_nonneg_left hΩinv3 (by positivity : 0 ≤ 322 * U ^ (5 : ℕ))
        have h2' := mul_le_mul (show (322 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) by norm_num) hU8 (by positivity) (by positivity)
        linarith [show 322 * U ^ (5 : ℕ) * U ^ (3 : ℕ) = 322 * U ^ (8 : ℕ) by ring]
      have := mul_le_mul hprod hΔ_le (by positivity) (by positivity)
      linarith [hΔ2H_U]
    exact hmul.trans ((mul_le_mul_of_nonneg_right hfac (by positivity)).trans (by rw [one_mul]))
  have htri := abs_sub ((b - (a : ℝ)) * (e0 - e1a) + (b + (a : ℝ)) * (e1 - e0a))
    (((m : ℝ) * (a : ℝ) ^ 3 / ((d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2) -
      (m : ℝ) * (a : ℝ) ^ 3 / ((d' : ℝ) ^ 2 * ((d' : ℝ) + (a : ℝ)) ^ 2)) - (-(l : ℤ) : ℝ))
  linarith [show 1 / Δ + 20 / Δ = 21 / Δ by ring]

/-- Algebraic expansion of `Upsilon` via `Shat_remainder_bound` and `inv_pow5/6_shift_bound`. -/
private lemma upsilon_alg_approx {m D a l1 l2 d0 d1 : ℕ}
    {H U Δ Ω b0 v b1 b2 b3 : ℝ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hD_rpos : (0 : ℝ) < (D : ℝ)) (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hd0_gt : D < d0) (hd1_gt : D < d1)
    (hH_pos : 0 < H) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hΩ_hi : Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (ha_eq : (a : ℝ) = Δ * Ω) (hm_eq : (m : ℝ) = H ^ (5 : ℕ))
    (hΔ_big : (10 : ℝ) ^ (38 : ℕ) * U ^ (300 : ℕ) ≤ Δ)
    (ha_le_D4 : 4 * (a : ℝ) ≤ (D : ℝ))
    (hd1_eq : (d1 : ℝ) = (d0 : ℝ) + b1)
    (hb1_eq : b1 = (l1 : ℝ) * b0) (hb2_eq : b2 = (l2 : ℝ) * b0 + v)
    (hb3_eq : b3 = ((l2 : ℝ) - (l1 : ℝ)) * b0 + v)
    (hb1_abs : |b1| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb2_abs : |b2| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb3_abs : |b3| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb_small_D : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ≤ (D : ℝ) / 4) :
    let Shat : ℝ → ℝ → ℝ := fun d b =>
      (-(b - (a : ℝ)) * ((m : ℝ) / d ^ 2) + (b + (a : ℝ)) * ((m : ℝ) / (d + (a : ℝ)) ^ 2) -
        (b + (a : ℝ)) * ((m : ℝ) / (d + b) ^ 2) + (b - (a : ℝ)) * ((m : ℝ) / (d + (a : ℝ) + b) ^ 2)) -
      ((m : ℝ) * (a : ℝ) ^ 3 / (d ^ 2 * (d + (a : ℝ)) ^ 2) -
        (m : ℝ) * (a : ℝ) ^ 3 / ((d + b) ^ 2 * (d + (a : ℝ) + b) ^ 2))
    let Upsilon : ℝ :=
      (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Shat (d0 : ℝ) b1 -
      (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Shat (d0 : ℝ) b2 +
      (l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * Shat (d1 : ℝ) b3
    let p1 : ℝ := 3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * b0 * v ^ (2 : ℕ) +
      (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)) * v ^ (3 : ℕ)
    let p2 : ℝ := -5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * b0 ^ (3 : ℕ) * v -
      15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) * b0 ^ (2 : ℕ) * v ^ (2 : ℕ) -
      5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * (3 * (l2 : ℝ) - 2 * (l1 : ℝ)) * b0 * v ^ (3 : ℕ) -
      (5 : ℝ) / 2 * (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)) * v ^ (4 : ℕ)
    |Upsilon - ((m : ℝ) / (d0 : ℝ) ^ (5 : ℕ)) * (-4 * (a : ℝ) * p1 + (10 * (a : ℝ) ^ (2 : ℕ) * p1 - 4 * (a : ℝ) * p2) / (d0 : ℝ))| ≤
      (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) := by
  intro Shat Upsilon p1 p2
  have hd0_ge : (D : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0_gt.le
  have hd1_ge : (D : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd1_gt.le
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d1 : ℝ) := by linarith
  have hΔ1 : (1 : ℝ) ≤ Δ := by
    linarith [one_le_pow₀ hU_ge1 (n := 300), show (1 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num]
  have ha_le_B : (a : ℝ) ≤ U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    rw [ha_eq, le_div_iff₀ (pow_pos hΩ_pos 3)]
    have hΩ4 : Ω ^ (4 : ℕ) ≤ U ^ (5 : ℕ) :=
      (pow_le_pow_left₀ hΩ_pos.le hΩ_hi 4).trans (pow_le_pow_right₀ hU_ge1 (by omega))
    have hΔ2 : Δ ≤ Δ ^ (2 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hΔ1 hΔ_pos.le; linarith [sq Δ]
    have := mul_le_mul hΩ4 hΔ2 hΔ_pos.le (by positivity)
    linarith [show Δ * Ω * Ω ^ (3 : ℕ) = Ω ^ (4 : ℕ) * Δ by ring]
  set B5 : ℝ := U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)
  have hB5_pos : 0 < B5 := by dsimp only [B5]; positivity
  have hB5_mul : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 160 * B5 := by dsimp only [B5]; ring
  rw [hB5_mul] at hb1_abs hb2_abs hb3_abs hb_small_D
  have hscale : (m : ℝ) * (a : ℝ) * B5 ^ (5 : ℕ) / (D : ℝ) ^ (7 : ℕ) =
      Δ ^ (4 : ℕ) * U ^ (25 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ)) := by
    dsimp only [B5]; rw [hm_eq, ha_eq, hD_eq, mul_pow, div_pow, mul_pow]
    field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
  -- Helper: Shat remainder for any d >= D and |b| <= 160 * B5
  have hShat_err : ∀ d b : ℝ, (D : ℝ) ≤ d → |b| ≤ 160 * B5 →
      |Shat d b - ((m : ℝ) / d ^ 5) * (-4 * (a : ℝ) * b ^ 3 + (10 * (a : ℝ) * b ^ 4 + 10 * (a : ℝ) ^ 2 * b ^ 3) / d)| ≤
      (10 : ℝ) ^ (17 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (25 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) := by
    intro d b hd_ge hb_le
    have hd_pos : 0 < d := by linarith
    have ha_d4 : |(a : ℝ)| ≤ d / 4 := by rw [abs_of_pos ha_rpos]; linarith
    have hb_d4 : |b| ≤ d / 4 := hb_le.trans (hb_small_D.trans (by linarith))
    have hrem := Shat_remainder_bound hm_pos hd_pos ha_d4 hb_d4
    rw [abs_of_pos ha_rpos] at hrem
    have hab_le : (a : ℝ) + |b| ≤ 161 * B5 := by linarith
    have hb3 : |b| ^ (3 : ℕ) ≤ 160 ^ (3 : ℕ) * B5 ^ (3 : ℕ) := by
      have := pow_le_pow_left₀ (abs_nonneg b) hb_le 3; rwa [mul_pow] at this
    have hab2 : ((a : ℝ) + |b|) ^ (2 : ℕ) ≤ 161 ^ (2 : ℕ) * B5 ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hab_le 2; rwa [mul_pow] at this
    have hprod : |b| ^ (3 : ℕ) * ((a : ℝ) + |b|) ^ (2 : ℕ) ≤ (160 ^ (3 : ℕ) * 161 ^ (2 : ℕ)) * B5 ^ (5 : ℕ) := by
      have := mul_le_mul hb3 hab2 (by positivity) (by positivity)
      linarith [show 160 ^ (3 : ℕ) * B5 ^ (3 : ℕ) * (161 ^ (2 : ℕ) * B5 ^ (2 : ℕ)) =
        (160 ^ (3 : ℕ) * 161 ^ (2 : ℕ)) * B5 ^ (5 : ℕ) by ring]
    have hd7 : (D : ℝ) ^ (7 : ℕ) ≤ d ^ (7 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd_ge 7
    have hnum := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 20000 * (m : ℝ) * (a : ℝ))
    have hdiv := (div_le_div_of_nonneg_right (by linarith : 20000 * (m : ℝ) * (a : ℝ) * |b| ^ (3 : ℕ) * ((a : ℝ) + |b|) ^ (2 : ℕ) ≤
      (20000 * (160 ^ (3 : ℕ) * 161 ^ (2 : ℕ))) * ((m : ℝ) * (a : ℝ) * B5 ^ (5 : ℕ))) (pow_pos hd_pos 7).le).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 7) hd7)
    have hrew_sc : (20000 * (160 ^ (3 : ℕ) * 161 ^ (2 : ℕ))) * ((m : ℝ) * (a : ℝ) * B5 ^ (5 : ℕ)) / (D : ℝ) ^ (7 : ℕ) =
        (20000 * (160 ^ (3 : ℕ) * 161 ^ (2 : ℕ))) * ((m : ℝ) * (a : ℝ) * B5 ^ (5 : ℕ) / (D : ℝ) ^ (7 : ℕ)) := by ring
    rw [hrew_sc, hscale] at hdiv
    have hconst : (20000 * (160 ^ (3 : ℕ) * 161 ^ (2 : ℕ)) : ℝ) ≤ (10 : ℝ) ^ (17 : ℕ) := by norm_num
    exact hrem.trans (hdiv.trans (mul_le_mul_of_nonneg_right hconst (by positivity)))
  have he1 := hShat_err (d0 : ℝ) b1 hd0_ge hb1_abs
  have he2 := hShat_err (d0 : ℝ) b2 hd0_ge hb2_abs
  have he3 := hShat_err (d1 : ℝ) b3 hd1_ge hb3_abs
  -- Shift term 3 from d1 = d0 + b1 to d0
  have hb1_d04 : |b1| ≤ (d0 : ℝ) / 4 := hb1_abs.trans (hb_small_D.trans (by linarith))
  have hsh5 := inv_pow5_shift_bound hd0_pos hb1_d04
  have hsh6 := inv_pow6_shift_bound hd0_pos hb1_d04
  have h3_shift :
      |((m : ℝ) / (d1 : ℝ) ^ 5) * (-4 * (a : ℝ) * b3 ^ 3 + (10 * (a : ℝ) * b3 ^ 4 + 10 * (a : ℝ) ^ 2 * b3 ^ 3) / (d1 : ℝ)) -
        ((m : ℝ) / (d0 : ℝ) ^ 5) * (-4 * (a : ℝ) * b3 ^ 3 + (10 * (a : ℝ) * (b3 ^ 4 + 2 * b1 * b3 ^ 3) + 10 * (a : ℝ) ^ 2 * b3 ^ 3) / (d0 : ℝ))| ≤
      2 * (10 : ℝ) ^ (17 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (25 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) := by
    have hrew :
        ((m : ℝ) / (d1 : ℝ) ^ 5) * (-4 * (a : ℝ) * b3 ^ 3 + (10 * (a : ℝ) * b3 ^ 4 + 10 * (a : ℝ) ^ 2 * b3 ^ 3) / (d1 : ℝ)) -
        ((m : ℝ) / (d0 : ℝ) ^ 5) * (-4 * (a : ℝ) * b3 ^ 3 + (10 * (a : ℝ) * (b3 ^ 4 + 2 * b1 * b3 ^ 3) + 10 * (a : ℝ) ^ 2 * b3 ^ 3) / (d0 : ℝ)) =
        (-4 * (m : ℝ) * (a : ℝ) * b3 ^ 3) * (1 / ((d0 : ℝ) + b1) ^ (5 : ℕ) - (1 / (d0 : ℝ) ^ (5 : ℕ) - 5 * b1 / (d0 : ℝ) ^ (6 : ℕ))) +
        ((m : ℝ) * (10 * (a : ℝ) * b3 ^ 4 + 10 * (a : ℝ) ^ 2 * b3 ^ 3)) * (1 / ((d0 : ℝ) + b1) ^ (6 : ℕ) - 1 / (d0 : ℝ) ^ (6 : ℕ)) := by
      rw [hd1_eq]; field_simp [hd0_pos.ne', (show (d0 : ℝ) + b1 ≠ 0 by linarith)]; try ring
    rw [hrew]
    have hd07 : (D : ℝ) ^ (7 : ℕ) ≤ (d0 : ℝ) ^ (7 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 7
    have hb3_3 : |b3| ^ (3 : ℕ) ≤ 160 ^ (3 : ℕ) * B5 ^ (3 : ℕ) := by
      have := pow_le_pow_left₀ (abs_nonneg b3) hb3_abs 3; rwa [mul_pow] at this
    have hb1_2 : b1 ^ (2 : ℕ) ≤ 160 ^ (2 : ℕ) * B5 ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ (abs_nonneg b1) hb1_abs 2; rwa [sq_abs, mul_pow] at this
    have ht1 : |(-4 * (m : ℝ) * (a : ℝ) * b3 ^ 3) * (1 / ((d0 : ℝ) + b1) ^ (5 : ℕ) - (1 / (d0 : ℝ) ^ (5 : ℕ) - 5 * b1 / (d0 : ℝ) ^ (6 : ℕ)))| ≤
        (10 : ℝ) ^ (17 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (25 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos hm_pos, abs_of_pos ha_rpos, abs_pow]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hb3_3 (by positivity : 0 ≤ 4 * (m : ℝ) * (a : ℝ))) hsh5 (abs_nonneg _) (by positivity)
      have h2 : 4 * (m : ℝ) * (a : ℝ) * (160 ^ (3 : ℕ) * B5 ^ (3 : ℕ)) * (5000 * b1 ^ (2 : ℕ) / (d0 : ℝ) ^ (7 : ℕ)) ≤
          (4 * 5000 * 160 ^ (5 : ℕ)) * ((m : ℝ) * (a : ℝ) * B5 ^ (5 : ℕ) / (D : ℝ) ^ (7 : ℕ)) := by
        have hnum := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb1_2 (by norm_num : (0 : ℝ) ≤ 5000))
          (by positivity : 0 ≤ 4 * (m : ℝ) * (a : ℝ) * (160 ^ (3 : ℕ) * B5 ^ (3 : ℕ)))
        have hdiv := (div_le_div_of_nonneg_right hnum (pow_pos hd0_pos 7).le).trans
          (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 7) hd07)
        linarith [show 4 * (m : ℝ) * (a : ℝ) * (160 ^ (3 : ℕ) * B5 ^ (3 : ℕ)) * (5000 * b1 ^ (2 : ℕ) / (d0 : ℝ) ^ (7 : ℕ)) =
            4 * (m : ℝ) * (a : ℝ) * (160 ^ (3 : ℕ) * B5 ^ (3 : ℕ)) * (5000 * b1 ^ (2 : ℕ)) / (d0 : ℝ) ^ (7 : ℕ) by ring,
          show 4 * (m : ℝ) * (a : ℝ) * (160 ^ (3 : ℕ) * B5 ^ (3 : ℕ)) * (5000 * (160 ^ (2 : ℕ) * B5 ^ (2 : ℕ))) / (D : ℝ) ^ (7 : ℕ) =
            (4 * 5000 * 160 ^ (5 : ℕ)) * ((m : ℝ) * (a : ℝ) * B5 ^ (5 : ℕ) / (D : ℝ) ^ (7 : ℕ)) by ring]
      rw [hscale] at h2
      have hconst : (4 * 5000 * 160 ^ (5 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (17 : ℕ) := by norm_num
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hconst (by positivity)))
    have ht2 : |((m : ℝ) * (10 * (a : ℝ) * b3 ^ 4 + 10 * (a : ℝ) ^ 2 * b3 ^ 3)) * (1 / ((d0 : ℝ) + b1) ^ (6 : ℕ) - 1 / (d0 : ℝ) ^ (6 : ℕ))| ≤
        (10 : ℝ) ^ (17 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (25 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) := by
      rw [abs_mul, abs_mul, abs_of_pos hm_pos]
      have hfac : |10 * (a : ℝ) * b3 ^ 4 + 10 * (a : ℝ) ^ 2 * b3 ^ 3| ≤ 10 * (a : ℝ) * (161 * 160 ^ (3 : ℕ) * B5 ^ (4 : ℕ)) := by
        have hrew2 : 10 * (a : ℝ) * b3 ^ 4 + 10 * (a : ℝ) ^ 2 * b3 ^ 3 = 10 * (a : ℝ) * b3 ^ 3 * (b3 + (a : ℝ)) := by ring
        rw [hrew2, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_pos ha_rpos, abs_pow]
        have hsum : |b3 + (a : ℝ)| ≤ 161 * B5 := (abs_add_le b3 (a : ℝ)).trans (by rw [abs_of_pos ha_rpos]; linarith)
        have hprod := mul_le_mul hb3_3 hsum (abs_nonneg _) (by positivity)
        have := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 10 * (a : ℝ))
        linarith [show 160 ^ (3 : ℕ) * B5 ^ (3 : ℕ) * (161 * B5) = 161 * 160 ^ (3 : ℕ) * B5 ^ (4 : ℕ) by ring]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hfac hm_pos.le) hsh6 (abs_nonneg _) (by positivity)
      have h2 : (m : ℝ) * (10 * (a : ℝ) * (161 * 160 ^ (3 : ℕ) * B5 ^ (4 : ℕ))) * (5000 * |b1| / (d0 : ℝ) ^ (7 : ℕ)) ≤
          (10 * 5000 * 161 * 160 ^ (4 : ℕ)) * ((m : ℝ) * (a : ℝ) * B5 ^ (5 : ℕ) / (D : ℝ) ^ (7 : ℕ)) := by
        have hnum := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb1_abs (by norm_num : (0 : ℝ) ≤ 5000))
          (by positivity : 0 ≤ (m : ℝ) * (10 * (a : ℝ) * (161 * 160 ^ (3 : ℕ) * B5 ^ (4 : ℕ))))
        have hdiv := (div_le_div_of_nonneg_right hnum (pow_pos hd0_pos 7).le).trans
          (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 7) hd07)
        linarith [show (m : ℝ) * (10 * (a : ℝ) * (161 * 160 ^ (3 : ℕ) * B5 ^ (4 : ℕ))) * (5000 * |b1| / (d0 : ℝ) ^ (7 : ℕ)) =
            (m : ℝ) * (10 * (a : ℝ) * (161 * 160 ^ (3 : ℕ) * B5 ^ (4 : ℕ))) * (5000 * |b1|) / (d0 : ℝ) ^ (7 : ℕ) by ring,
          show (m : ℝ) * (10 * (a : ℝ) * (161 * 160 ^ (3 : ℕ) * B5 ^ (4 : ℕ))) * (5000 * (160 * B5)) / (D : ℝ) ^ (7 : ℕ) =
            (10 * 5000 * 161 * 160 ^ (4 : ℕ)) * ((m : ℝ) * (a : ℝ) * B5 ^ (5 : ℕ) / (D : ℝ) ^ (7 : ℕ)) by ring]
      rw [hscale] at h2
      have hconst : (10 * 5000 * 161 * 160 ^ (4 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (17 : ℕ) := by norm_num
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hconst (by positivity)))
    have htri := abs_add_le ((-4 * (m : ℝ) * (a : ℝ) * b3 ^ 3) * (1 / ((d0 : ℝ) + b1) ^ (5 : ℕ) - (1 / (d0 : ℝ) ^ (5 : ℕ) - 5 * b1 / (d0 : ℝ) ^ (6 : ℕ))))
      (((m : ℝ) * (10 * (a : ℝ) * b3 ^ 4 + 10 * (a : ℝ) ^ 2 * b3 ^ 3)) * (1 / ((d0 : ℝ) + b1) ^ (6 : ℕ) - 1 / (d0 : ℝ) ^ (6 : ℕ)))
    linarith
  -- Exact polynomial identity combining the three main terms into p1 and p2
  set M1 := ((m : ℝ) / (d0 : ℝ) ^ 5) * (-4 * (a : ℝ) * b1 ^ 3 + (10 * (a : ℝ) * b1 ^ 4 + 10 * (a : ℝ) ^ 2 * b1 ^ 3) / (d0 : ℝ))
  set M2 := ((m : ℝ) / (d0 : ℝ) ^ 5) * (-4 * (a : ℝ) * b2 ^ 3 + (10 * (a : ℝ) * b2 ^ 4 + 10 * (a : ℝ) ^ 2 * b2 ^ 3) / (d0 : ℝ))
  set M3 := ((m : ℝ) / (d0 : ℝ) ^ 5) * (-4 * (a : ℝ) * b3 ^ 3 + (10 * (a : ℝ) * (b3 ^ 4 + 2 * b1 * b3 ^ 3) + 10 * (a : ℝ) ^ 2 * b3 ^ 3) / (d0 : ℝ))
  have halg : (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * M1 -
      (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * M2 +
      (l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * M3 =
      ((m : ℝ) / (d0 : ℝ) ^ (5 : ℕ)) * (-4 * (a : ℝ) * p1 + (10 * (a : ℝ) ^ (2 : ℕ) * p1 - 4 * (a : ℝ) * p2) / (d0 : ℝ)) := by
    dsimp only [M1, M2, M3, p1, p2]
    rw [hb1_eq, hb2_eq, hb3_eq]
    field_simp [hd0_pos.ne']
    ring
  have he3_tot : |Shat (d1 : ℝ) b3 - M3| ≤
      3 * (10 : ℝ) ^ (17 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (25 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) := by
    have htri := abs_add_le (Shat (d1 : ℝ) b3 - ((m : ℝ) / (d1 : ℝ) ^ 5) * (-4 * (a : ℝ) * b3 ^ 3 + (10 * (a : ℝ) * b3 ^ 4 + 10 * (a : ℝ) ^ 2 * b3 ^ 3) / (d1 : ℝ)))
      (((m : ℝ) / (d1 : ℝ) ^ 5) * (-4 * (a : ℝ) * b3 ^ 3 + (10 * (a : ℝ) * b3 ^ 4 + 10 * (a : ℝ) ^ 2 * b3 ^ 3) / (d1 : ℝ)) - M3)
    rw [sub_add_sub_cancel] at htri
    linarith
  -- Bound the coefficients l2^2*(l2-l1)^2, l1^2*(l2-l1)^2, l1^2*l2^2 <= 625 * U^20
  have hl1_le : (l1 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl12.le
  have hl21_nn : 0 ≤ (l2 : ℝ) - (l1 : ℝ) := by linarith
  have hl21_le : (l2 : ℝ) - (l1 : ℝ) ≤ (l2 : ℝ) := by linarith
  have hl2_4 : (l2 : ℝ) ^ (4 : ℕ) ≤ 625 * U ^ (20 : ℕ) := by
    have := pow_le_pow_left₀ hl2_rpos.le hl2_hi 4
    linarith [show (5 * U ^ (5 : ℕ)) ^ (4 : ℕ) = 625 * U ^ (20 : ℕ) by ring]
  have hc1_le : (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) ≤ 625 * U ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl21_nn hl21_le 2) (sq_nonneg (l2 : ℝ))
    linarith [show (l2 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) = (l2 : ℝ) ^ (4 : ℕ) by ring]
  have hc2_le : (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) ≤ 625 * U ^ (20 : ℕ) := by
    have := mul_le_mul (pow_le_pow_left₀ hl1_rpos.le hl1_le 2) (pow_le_pow_left₀ hl21_nn hl21_le 2) (sq_nonneg _) (sq_nonneg _)
    linarith [show (l2 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) = (l2 : ℝ) ^ (4 : ℕ) by ring]
  have hc3_le : (l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) ≤ 625 * U ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl1_rpos.le hl1_le 2) (sq_nonneg (l2 : ℝ))
    linarith [show (l2 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) = (l2 : ℝ) ^ (4 : ℕ) by ring]
  rw [← halg]
  have hdiff : Upsilon - ((l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * M1 -
        (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * M2 +
        (l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * M3) =
      (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b1 - M1) -
      (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b2 - M2) +
      (l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * (Shat (d1 : ℝ) b3 - M3) := by
    dsimp only [Upsilon]; ring
  rw [hdiff]
  set Ebase := Δ ^ (4 : ℕ) * U ^ (25 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))
  have htri1 := abs_add_le ((l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b1 - M1) -
      (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b2 - M2))
      ((l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * (Shat (d1 : ℝ) b3 - M3))
  have htri2 := abs_sub ((l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b1 - M1))
      ((l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b2 - M2))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ))] at htri2
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ))] at htri2
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ))] at htri1
  have ht1 := mul_le_mul hc1_le he1 (abs_nonneg _) (by positivity)
  have ht2 := mul_le_mul hc2_le he2 (abs_nonneg _) (by positivity)
  have ht3 := mul_le_mul hc3_le he3_tot (abs_nonneg _) (by positivity)
  have hrew : 625 * U ^ (20 : ℕ) * ((10 : ℝ) ^ (17 : ℕ) * Ebase) +
      625 * U ^ (20 : ℕ) * ((10 : ℝ) ^ (17 : ℕ) * Ebase) +
      625 * U ^ (20 : ℕ) * (3 * (10 : ℝ) ^ (17 : ℕ) * Ebase) =
      (5 * 625 * (10 : ℝ) ^ (17 : ℕ)) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) := by
    dsimp only [Ebase]; ring
  have hconst : (5 * 625 * (10 : ℝ) ^ (17 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (21 : ℕ) := by norm_num
  have hnn : 0 ≤ Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ)) := by positivity
  have := mul_le_mul_of_nonneg_right hconst hnn
  linarith

-- Main pointwise `Upsilon` approximation: extracts `s : ℕ` with `1 <= s <= 10^15 * U^33`
-- and pins `A0 * v^2` to `s` within `E_s(s)`.
set_option maxHeartbeats 2400000 in
private lemma upsilon_main_approx {m D a l1 l2 r d0 d1 d2 : ℕ}
    {H U Δ Ω R0 u0 b0 b0_mod v b1 b2 b3 : ℝ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hD_pos : 1 ≤ D) (hD_rpos : (0 : ℝ) < (D : ℝ))
    (ha_pos : 1 ≤ a) (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hl1 : 1 ≤ l1) (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hd0_gt : D < d0) (hd1_gt : D < d1) (hd2_gt : D < d2) (hd0_le : d0 ≤ 2 * D)
    (hH_pos : 0 < H) (hU_big : (10 : ℝ) ^ (15 : ℕ) ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hR0_pos : 0 < R0) (hu0_pos : 0 < u0) (hr_pos : (0 : ℝ) < (r : ℝ))
    (hH_def : H = (m : ℝ) ^ ((1 : ℝ) / 5))
    (hΩ_hi : Ω ≤ U) (hΩ_inv : 1 / Ω ≤ U) (hΩ_inv12 : 1 / Ω ^ (12 : ℕ) ≤ U ^ (9 : ℕ))
    (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (ha_eq : (a : ℝ) = Δ * Ω) (hm_eq : (m : ℝ) = H ^ (5 : ℕ))
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ 1)
    (hΔ_big : (10 : ℝ) ^ (38 : ℕ) * U ^ (300 : ℕ) ≤ Δ)
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ H)
    (ha_le_D4 : 4 * (a : ℝ) ≤ (D : ℝ))
    (hu0_pow4 : u0 ^ (4 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ))
    (hu0_lo : (D : ℝ) / 2 ≤ u0) (hu0_hi : u0 ≤ 3 * (D : ℝ))
    (hb0_mod_def : b0_mod = -(1 : ℝ) / 4 * u0 / (r : ℝ))
    (hb0_err : |b0 - b0_mod| ≤ 61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)))
    (hb0_mod_abs : |b0_mod| ≤ 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb0_abs : |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hv_ub : |v| ≤ 122000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ)))
    (hv_le_b0 : |v| ≤ |b0|)
    (hv_gt : Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ) < |v|)
    (hb1_def : b1 = (d1 : ℝ) - (d0 : ℝ)) (hb2_def : b2 = (d2 : ℝ) - (d0 : ℝ)) (hb3_def : b3 = (d2 : ℝ) - (d1 : ℝ))
    (hb1_eq : b1 = (l1 : ℝ) * b0) (hb2_eq : b2 = (l2 : ℝ) * b0 + v) (hb3_eq : b3 = ((l2 : ℝ) - (l1 : ℝ)) * b0 + v)
    (hb1_abs : |b1| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb2_abs : |b2| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb3_abs : |b3| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb_small_D : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ≤ (D : ℝ) / 4)
    (hd0_ap : |(d0 : ℝ) + (a : ℝ) / 2 - u0| ≤ 30000 * Δ / Ω ^ (3 : ℕ))
    (hhits : ∀ d ∈ ({d0, d0 + a, d1, d1 + a, d2, d2 + a} : Finset ℕ),
      ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊)
    (hc0 : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)| ≤ 10 / Δ)
    (hc1 : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l1 : ℕ) : ℝ)| ≤ 10 / Δ)
    (hc2 : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l2 : ℕ) : ℝ)| ≤ 10 / Δ) :
    let A0 : ℝ := 3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) / (a : ℝ) ^ (2 : ℕ)
    ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) * U ^ (33 : ℕ) ∧
      (2 : ℝ) / 3 * (s : ℝ) / A0 ≤ v ^ (2 : ℕ) ∧
      v ^ (2 : ℕ) ≤ 2 * (s : ℝ) / A0 ∧
      |A0 * v ^ (2 : ℕ) - (s : ℝ)| ≤
        40000 * U ^ (20 : ℕ) / Δ +
        2 * (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) +
        ((10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ)) * (2 * (s : ℝ)) +
        ((10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ))) * (2 * (s : ℝ)) +
        (24 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0) +
        (10 : ℝ) ^ (7 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * Real.sqrt ((s : ℝ) / A0) := by
  intro A0
  have hU_ge1 : (1 : ℝ) ≤ U := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) by norm_num]
  have hU_pos : 0 < U := by linarith
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by
    linarith [one_le_pow₀ hU_ge1 (n := 300), show (1 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num]
  have hl1_ge1 : (1 : ℝ) ≤ (l1 : ℝ) := by exact_mod_cast hl1
  have hl21_ge1 : (1 : ℝ) ≤ (l2 : ℝ) - (l1 : ℝ) := by
    have : ((l1 + 1 : ℕ) : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl12
    push_cast at this; linarith
  have hl2_ge2 : (2 : ℝ) ≤ (l2 : ℝ) := by linarith
  have hl1_le_l2 : (l1 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl12.le
  have hA0_pos : 0 < A0 := by dsimp only [A0]; positivity
  have hd0_ge : (D : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0_gt.le
  have hd0_le_r : (d0 : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hd0_le
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by linarith
  have hd1_eq : (d1 : ℝ) = (d0 : ℝ) + b1 := by rw [hb1_def]; ring
  let Shat : ℝ → ℝ → ℝ := fun d b =>
    (-(b - (a : ℝ)) * ((m : ℝ) / d ^ 2) + (b + (a : ℝ)) * ((m : ℝ) / (d + (a : ℝ)) ^ 2) -
      (b + (a : ℝ)) * ((m : ℝ) / (d + b) ^ 2) + (b - (a : ℝ)) * ((m : ℝ) / (d + (a : ℝ) + b) ^ 2)) -
    ((m : ℝ) * (a : ℝ) ^ 3 / (d ^ 2 * (d + (a : ℝ)) ^ 2) -
      (m : ℝ) * (a : ℝ) ^ 3 / ((d + b) ^ 2 * (d + (a : ℝ) + b) ^ 2))
  set Upsilon : ℝ :=
    (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Shat (d0 : ℝ) b1 -
    (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Shat (d0 : ℝ) b2 +
    (l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * Shat (d1 : ℝ) b3
  -- Step A: Integer approximation |Upsilon - sz| <= 40000 * U^20 / Δ
  have hRa_diff1 : |((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
      (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ))) - (-(l1 : ℤ) : ℝ)| ≤ 20 / Δ := by
    have hrew : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ))) - (-(l1 : ℤ) : ℝ) =
        ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)) -
        ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l1 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hrew]; exact (abs_sub _ _).trans (by linarith [hc0, hc1, show 10 / Δ + 10 / Δ = 20 / Δ by ring])
  have hRa_diff2 : |((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
      (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ))) - (-(l2 : ℤ) : ℝ)| ≤ 20 / Δ := by
    have hrew : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ))) - (-(l2 : ℤ) : ℝ) =
        ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)) -
        ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l2 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hrew]; exact (abs_sub _ _).trans (by linarith [hc0, hc2, show 10 / Δ + 10 / Δ = 20 / Δ by ring])
  have hRa_diff3 : |((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
      (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ))) - (-((l2 - l1 : ℕ) : ℤ) : ℝ)| ≤ 20 / Δ := by
    have hcast : ((l2 - l1 : ℕ) : ℝ) = (l2 : ℝ) - (l1 : ℝ) := Nat.cast_sub hl12.le
    have hrew : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ))) - (-((l2 - l1 : ℕ) : ℤ) : ℝ) =
        ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l1 : ℕ) : ℝ)) -
        ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l2 : ℕ) : ℝ)) := by
      push_cast; rw [hcast]; ring
    rw [hrew]; exact (abs_sub _ _).trans (by linarith [hc1, hc2, show 10 / Δ + 10 / Δ = 20 / Δ by ring])
  obtain ⟨s1, hs1⟩ := Shat_close_int hD_pos ha_pos hd0_gt hd1_gt hH_pos hU_ge1 hΔ_pos hΩ_pos
    hH_def hD_eq ha_eq hΩ_hi hΩ_inv hΔ2H_U hΔ_big (hb1_def ▸ hb1_abs)
    (hhits d0 (by simp)) (hhits (d0 + a) (by simp)) (hhits d1 (by simp)) (hhits (d1 + a) (by simp)) hRa_diff1
  obtain ⟨s2, hs2⟩ := Shat_close_int hD_pos ha_pos hd0_gt hd2_gt hH_pos hU_ge1 hΔ_pos hΩ_pos
    hH_def hD_eq ha_eq hΩ_hi hΩ_inv hΔ2H_U hΔ_big (hb2_def ▸ hb2_abs)
    (hhits d0 (by simp)) (hhits (d0 + a) (by simp)) (hhits d2 (by simp)) (hhits (d2 + a) (by simp)) hRa_diff2
  obtain ⟨s3, hs3⟩ := Shat_close_int hD_pos ha_pos hd1_gt hd2_gt hH_pos hU_ge1 hΔ_pos hΩ_pos
    hH_def hD_eq ha_eq hΩ_hi hΩ_inv hΔ2H_U hΔ_big (hb3_def ▸ hb3_abs)
    (hhits d1 (by simp)) (hhits (d1 + a) (by simp)) (hhits d2 (by simp)) (hhits (d2 + a) (by simp)) hRa_diff3
  rw [← hb1_def] at hs1; rw [← hb2_def] at hs2; rw [← hb3_def] at hs3
  set sz : ℤ := (l2 : ℤ) ^ (2 : ℕ) * ((l2 : ℤ) - (l1 : ℤ)) ^ (2 : ℕ) * s1 -
    (l1 : ℤ) ^ (2 : ℕ) * ((l2 : ℤ) - (l1 : ℤ)) ^ (2 : ℕ) * s2 +
    (l1 : ℤ) ^ (2 : ℕ) * (l2 : ℤ) ^ (2 : ℕ) * s3
  have hl2_4 : (l2 : ℝ) ^ (4 : ℕ) ≤ 625 * U ^ (20 : ℕ) := by
    have := pow_le_pow_left₀ hl2_rpos.le hl2_hi 4
    linarith [show (5 * U ^ (5 : ℕ)) ^ (4 : ℕ) = 625 * U ^ (20 : ℕ) by ring]
  have hc1_le : (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) ≤ 625 * U ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith : (l2 : ℝ) - (l1 : ℝ) ≤ (l2 : ℝ)) 2) (sq_nonneg (l2 : ℝ))
    linarith [show (l2 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) = (l2 : ℝ) ^ (4 : ℕ) by ring]
  have hc2_le : (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) ≤ 625 * U ^ (20 : ℕ) := by
    have := mul_le_mul (pow_le_pow_left₀ hl1_rpos.le hl1_le_l2 2) (pow_le_pow_left₀ (by linarith) (by linarith : (l2 : ℝ) - (l1 : ℝ) ≤ (l2 : ℝ)) 2) (sq_nonneg _) (sq_nonneg _)
    linarith [show (l2 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) = (l2 : ℝ) ^ (4 : ℕ) by ring]
  have hc3_le : (l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) ≤ 625 * U ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl1_rpos.le hl1_le_l2 2) (sq_nonneg (l2 : ℝ))
    linarith [show (l2 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) = (l2 : ℝ) ^ (4 : ℕ) by ring]
  have hUps_sz : |Upsilon - (sz : ℝ)| ≤ 40000 * U ^ (20 : ℕ) / Δ := by
    have hrew : Upsilon - (sz : ℝ) =
        (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b1 - (s1 : ℝ)) -
        (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b2 - (s2 : ℝ)) +
        (l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * (Shat (d1 : ℝ) b3 - (s3 : ℝ)) := by
      dsimp only [Upsilon, sz]; push_cast; ring
    rw [hrew]
    have htri1 := abs_add_le ((l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b1 - (s1 : ℝ)) -
        (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b2 - (s2 : ℝ)))
        ((l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * (Shat (d1 : ℝ) b3 - (s3 : ℝ)))
    have htri2 := abs_sub ((l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b1 - (s1 : ℝ)))
        ((l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Shat (d0 : ℝ) b2 - (s2 : ℝ)))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ))] at htri2
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l1 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ))] at htri2
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) ^ (2 : ℕ))] at htri1
    have ht1 := mul_le_mul hc1_le hs1 (abs_nonneg _) (by positivity)
    have ht2 := mul_le_mul hc2_le hs2 (abs_nonneg _) (by positivity)
    have ht3 := mul_le_mul hc3_le hs3 (abs_nonneg _) (by positivity)
    have hnn : 0 ≤ U ^ (20 : ℕ) / Δ := by positivity
    linarith [show 625 * U ^ (20 : ℕ) * (21 / Δ) + 625 * U ^ (20 : ℕ) * (21 / Δ) + 625 * U ^ (20 : ℕ) * (21 / Δ) =
      39375 * (U ^ (20 : ℕ) / Δ) by ring, show 40000 * U ^ (20 : ℕ) / Δ = 40000 * (U ^ (20 : ℕ) / Δ) by ring]
  -- Step B: Algebraic expansion |Upsilon - Upsilon_alg| <= 10^21 * Δ^4 * U^45 / (H^2 * Ω^14)
  set p1 : ℝ := 3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * b0 * v ^ (2 : ℕ) +
    (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)) * v ^ (3 : ℕ)
  set p2 : ℝ := -5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * b0 ^ (3 : ℕ) * v -
    15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) * b0 ^ (2 : ℕ) * v ^ (2 : ℕ) -
    5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * (3 * (l2 : ℝ) - 2 * (l1 : ℝ)) * b0 * v ^ (3 : ℕ) -
    (5 : ℝ) / 2 * (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)) * v ^ (4 : ℕ)
  have hUps_alg := upsilon_alg_approx hm_pos hD_rpos ha_rpos hl1_rpos hl2_rpos hl12 hd0_gt hd1_gt
    hH_pos hU_ge1 hΔ_pos hΩ_pos hΩ_hi hl2_hi hD_eq ha_eq hm_eq hΔ_big ha_le_D4 hd1_eq
    hb1_eq hb2_eq hb3_eq hb1_abs hb2_abs hb3_abs hb_small_D
  change |Upsilon - ((m : ℝ) / (d0 : ℝ) ^ (5 : ℕ)) * (-4 * (a : ℝ) * p1 + (10 * (a : ℝ) ^ (2 : ℕ) * p1 - 4 * (a : ℝ) * p2) / (d0 : ℝ))| ≤ _ at hUps_alg
  -- Step C: Compare Upsilon_alg with A0 * v^2 using half-a cancellation
  set d0h : ℝ := (d0 : ℝ) + (a : ℝ) / 2
  have hd0h_lo : (D : ℝ) ≤ d0h := by dsimp only [d0h]; linarith
  have hd0h_hi : d0h ≤ 3 * (D : ℝ) := by dsimp only [d0h]; linarith
  have hd0h_pos : 0 < d0h := by linarith
  -- Split Upsilon_alg - A0 * v^2 =
  --   m * p1 * ((-4*a/d0^5 + 10*a^2/d0^6) - (-4*a/d0h^5))
  --   + (-4*m*a/d0h^5) * (l1^3*(2*l2-l1)*v^3)
  --   + (-4*m*a*p2/d0^6)
  --   + (-12*m*a*l1^3*l2*(l2-l1)*v^2) * ((b0 - b0_mod)/d0h^5 + b0_mod*(1/d0h^5 - 1/u0^5))
  have hmain_id : (-12 : ℝ) * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * b0_mod * v ^ (2 : ℕ) / u0 ^ (5 : ℕ) =
      A0 * v ^ (2 : ℕ) := by
    rw [hb0_mod_def]; dsimp only [A0]
    have hu05 : u0 ^ (5 : ℕ) = u0 * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) := by
      rw [← hu0_pow4]; ring
    rw [hu05]; field_simp [hm_pos.ne', ha_rpos.ne', hu0_pos.ne', hr_pos.ne']; try ring
  have hsplit_alg :
      ((m : ℝ) / (d0 : ℝ) ^ (5 : ℕ)) * (-4 * (a : ℝ) * p1 + (10 * (a : ℝ) ^ (2 : ℕ) * p1 - 4 * (a : ℝ) * p2) / (d0 : ℝ)) - A0 * v ^ (2 : ℕ) =
      (m : ℝ) * p1 * ((-4 * (a : ℝ) / (d0 : ℝ) ^ (5 : ℕ) + 10 * (a : ℝ) ^ (2 : ℕ) / (d0 : ℝ) ^ (6 : ℕ)) - (-4 * (a : ℝ) / d0h ^ (5 : ℕ))) +
      (-4 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)) * v ^ (3 : ℕ) / d0h ^ (5 : ℕ)) +
      (-4 * (m : ℝ) * (a : ℝ) * p2 / (d0 : ℝ) ^ (6 : ℕ)) +
      (-12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) * (b0 - b0_mod) / d0h ^ (5 : ℕ)) +
      (-12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) * b0_mod * (1 / d0h ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ))) := by
    rw [← hmain_id]; dsimp only [p1]; field_simp [hd0_pos.ne', hd0h_pos.ne', hu0_pos.ne']; try ring
  -- Bound |p1| <= 160 * l1^3 * l2 * (l2-l1) * (Δ^2/Ω^3) * v^2
  have hp1_abs : |p1| ≤ 160 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * v ^ (2 : ℕ) := by
    dsimp only [p1]
    have ht1 : |3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * b0 * v ^ (2 : ℕ)| ≤
        93 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * v ^ (2 : ℕ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))),
        abs_of_nonneg (sq_nonneg v)]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb0_abs (by positivity : 0 ≤ 3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)))) (sq_nonneg v)
      linarith [show 3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * v ^ (2 : ℕ) =
        93 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * v ^ (2 : ℕ) by ring]
    have ht2 : |(l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)) * v ^ (3 : ℕ)| ≤
        62 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * v ^ (2 : ℕ) := by
      have h2l_pos : 0 < 2 * (l2 : ℝ) - (l1 : ℝ) := by linarith
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ))),
        show |v ^ (3 : ℕ)| = |v| * v ^ (2 : ℕ) by rw [abs_pow, pow_succ', sq_abs]]
      have h2l : 2 * (l2 : ℝ) - (l1 : ℝ) ≤ 2 * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) :=
        (by linarith : 2 * (l2 : ℝ) - (l1 : ℝ) ≤ 2 * (l2 : ℝ)).trans (le_mul_of_one_le_right (by positivity) hl21_ge1)
      have h1 := mul_le_mul_of_nonneg_left h2l (pow_pos hl1_rpos 3).le
      have h2 := mul_le_mul h1 (hv_le_b0.trans hb0_abs) (abs_nonneg v) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg v)
      linarith [show (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) * (31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * v ^ (2 : ℕ) =
        62 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * v ^ (2 : ℕ) by ring]
    have htri := abs_add_le (3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * b0 * v ^ (2 : ℕ))
      ((l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)) * v ^ (3 : ℕ))
    have hnn : 0 ≤ (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * v ^ (2 : ℕ) := by positivity
    linarith
  -- Term C1: half-a shift remainder <= 10^21 * Δ^4 * U^45 / (H^2 * Ω^14)
  have hC1 : |(m : ℝ) * p1 * ((-4 * (a : ℝ) / (d0 : ℝ) ^ (5 : ℕ) + 10 * (a : ℝ) ^ (2 : ℕ) / (d0 : ℝ) ^ (6 : ℕ)) - (-4 * (a : ℝ) / d0h ^ (5 : ℕ)))| ≤
      (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) := by
    rw [abs_mul, abs_mul, abs_of_pos hm_pos]
    have hsh := shift_half_a_bound hd0_pos ha_rpos (by linarith)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hp1_abs hm_pos.le) hsh (abs_nonneg _) (by positivity)
    have hd07 : (D : ℝ) ^ (7 : ℕ) ≤ (d0 : ℝ) ^ (7 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 7
    have hshD : 50 * (a : ℝ) ^ (3 : ℕ) / (d0 : ℝ) ^ (7 : ℕ) ≤ 50 * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (7 : ℕ) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 7) hd07
    have hv2_ub : v ^ (2 : ℕ) ≤ (122000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ))) ^ (2 : ℕ) := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg v) hv_ub 2
    have hl_prod : (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * ((l2 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) ≤ 3125 * U ^ (25 : ℕ) := by
      have hrew : (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * ((l2 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) =
          (l1 : ℝ) * (l2 : ℝ) ^ (3 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) := by field_simp [hl1_rpos.ne']; try ring
      rw [hrew]
      have hl1_hi : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := hl1_le_l2.trans hl2_hi
      have hl21_hi : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := by linarith
      have hl2_3 : (l2 : ℝ) ^ (3 : ℕ) ≤ 125 * U ^ (15 : ℕ) := by
        have := pow_le_pow_left₀ hl2_rpos.le hl2_hi 3; linarith [show (5 * U ^ (5 : ℕ)) ^ (3 : ℕ) = 125 * U ^ (15 : ℕ) by ring]
      have ha1 := mul_le_mul hl1_hi hl2_3 (by positivity) (by positivity)
      have ha2 := mul_le_mul ha1 hl21_hi (by positivity) (by positivity)
      linarith [show 5 * U ^ (5 : ℕ) * (125 * U ^ (15 : ℕ)) * (5 * U ^ (5 : ℕ)) = 3125 * U ^ (25 : ℕ) by ring]
    have h2 : (m : ℝ) * (160 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * v ^ (2 : ℕ)) *
        (50 * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (7 : ℕ)) ≤
        (160 * 50 * 122000 ^ (2 : ℕ) * 3125) * (U ^ (25 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (6 : ℕ))) := by
      have hm1 := mul_le_mul_of_nonneg_left hv2_ub (by positivity : 0 ≤ (m : ℝ) * (160 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))))
      have hm2 := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ 50 * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (7 : ℕ))
      have hrew : (m : ℝ) * (160 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))) *
            (122000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ))) ^ (2 : ℕ) * (50 * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (7 : ℕ)) =
          (160 * 50 * 122000 ^ (2 : ℕ)) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * ((l2 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ)) *
            (1 / (H ^ (2 : ℕ) * Ω ^ (6 : ℕ))) := by
        rw [hm_eq, ha_eq, hD_eq, mul_pow, mul_pow, mul_pow, div_pow]
        field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hl1_rpos.ne']; try ring
      rw [hrew] at hm2
      have hm3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl_prod (by norm_num : (0 : ℝ) ≤ 160 * 50 * 122000 ^ (2 : ℕ)))
        (by positivity : 0 ≤ 1 / (H ^ (2 : ℕ) * Ω ^ (6 : ℕ)))
      rw [show (m : ℝ) * (160 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * v ^ (2 : ℕ)) *
          (50 * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (7 : ℕ)) =
          (m : ℝ) * (160 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))) * v ^ (2 : ℕ) *
          (50 * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (7 : ℕ)) by ring]
      linarith [show 160 * 50 * 122000 ^ (2 : ℕ) * (3125 * U ^ (25 : ℕ)) * (1 / (H ^ (2 : ℕ) * Ω ^ (6 : ℕ))) =
        (160 * 50 * 122000 ^ (2 : ℕ) * 3125) * (U ^ (25 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (6 : ℕ))) by ring]
    have h3 : U ^ (25 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (6 : ℕ)) ≤ Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ)) := by
      have hrew : U ^ (25 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (6 : ℕ)) =
          (Ω ^ (8 : ℕ) / (Δ ^ (4 : ℕ) * U ^ (20 : ℕ))) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) := by
        field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hU_pos.ne']; try ring
      rw [hrew]
      have hfac : Ω ^ (8 : ℕ) / (Δ ^ (4 : ℕ) * U ^ (20 : ℕ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hΩ8 : Ω ^ (8 : ℕ) ≤ U ^ (20 : ℕ) :=
          (pow_le_pow_left₀ hΩ_pos.le hΩ_hi 8).trans (pow_le_pow_right₀ hU_ge1 (by omega))
        exact hΩ8.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hΔ_ge1))
      exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans (by rw [one_mul])
    have hconst : (160 * 50 * 122000 ^ (2 : ℕ) * 3125 : ℝ) ≤ (10 : ℝ) ^ (21 : ℕ) := by norm_num
    have hstep := h1.trans (mul_le_mul_of_nonneg_left hshD (by positivity))
    exact hstep.trans (h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans (mul_le_mul_of_nonneg_right hconst (by positivity))))
  -- Term C2: |-4 * m * a * l1^3 * (2*l2 - l1) * v^3 / d0h^5| <= 8 * Ω / Δ^4 * l1^3 * l2 * |v|^3
  have hC2 : |-4 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)) * v ^ (3 : ℕ) / d0h ^ (5 : ℕ)| ≤
      (8 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * |v| ^ (3 : ℕ) := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hm_pos, abs_of_pos ha_rpos,
      abs_of_pos (pow_pos hl1_rpos 3), abs_of_pos (by linarith : 0 < 2 * (l2 : ℝ) - (l1 : ℝ)),
      abs_pow, abs_of_pos (pow_pos hd0h_pos 5)]
    have h2l : 2 * (l2 : ℝ) - (l1 : ℝ) ≤ 2 * (l2 : ℝ) := by linarith
    have hd5 : (D : ℝ) ^ (5 : ℕ) ≤ d0h ^ (5 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0h_lo 5
    have hnum := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2l (by positivity : 0 ≤ 4 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ))) (pow_nonneg (abs_nonneg v) 3)
    have hdiv := (div_le_div_of_nonneg_right hnum (pow_pos hd0h_pos 5).le).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 5) hd5)
    have hrhs : 4 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ)) * |v| ^ (3 : ℕ) / (D : ℝ) ^ (5 : ℕ) =
        (8 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * |v| ^ (3 : ℕ) := by
      rw [hm_eq, ha_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
    linarith
  -- Term C3: |-4 * m * a * p2 / d0^6| <= 5 * 10^6 * (l1^3 * l2^2 * (l2 - l1)^2 * Δ / (H * Ω^8)) * |v|
  have hC3 : |-4 * (m : ℝ) * (a : ℝ) * p2 / (d0 : ℝ) ^ (6 : ℕ)| ≤
      5 * (10 : ℝ) ^ (6 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * |v| := by
    have hp2_abs : |p2| ≤ 40 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * |b0| ^ (3 : ℕ) * |v| := by
      dsimp only [p2]
      have h1 : |-5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * b0 ^ (3 : ℕ) * v| ≤
          5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * |b0| ^ (3 : ℕ) * |v| := by
        rw [abs_mul, abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos (pow_pos hl1_rpos 3),
          abs_of_pos (pow_pos hl2_rpos 2), abs_of_pos (by positivity : 0 < ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ))]
      have h2 : |15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) * b0 ^ (2 : ℕ) * v ^ (2 : ℕ)| ≤
          15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * |b0| ^ (3 : ℕ) * |v| := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by positivity : 0 < 15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)))]
        have hl21_sq : (l2 : ℝ) - (l1 : ℝ) ≤ ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) := by
          have := le_mul_of_one_le_right (by linarith : 0 ≤ (l2 : ℝ) - (l1 : ℝ)) hl21_ge1; linarith [sq ((l2 : ℝ) - (l1 : ℝ))]
        have hbv : |b0| ^ (2 : ℕ) * |v| ^ (2 : ℕ) ≤ |b0| ^ (3 : ℕ) * |v| := by
          have := mul_le_mul_of_nonneg_left hv_le_b0 (by positivity : 0 ≤ |b0| ^ (2 : ℕ) * |v|)
          linarith [show |b0| ^ (2 : ℕ) * |v| * |v| = |b0| ^ (2 : ℕ) * |v| ^ (2 : ℕ) by ring,
            show |b0| ^ (2 : ℕ) * |v| * |b0| = |b0| ^ (3 : ℕ) * |v| by ring]
        have := mul_le_mul (mul_le_mul_of_nonneg_left hl21_sq (by positivity : 0 ≤ 15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ))) hbv (by positivity) (by positivity)
        linarith [show 15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) * (|b0| ^ (2 : ℕ) * |v| ^ (2 : ℕ)) =
          15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) * |b0| ^ (2 : ℕ) * |v| ^ (2 : ℕ) by ring,
          show 15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (|b0| ^ (3 : ℕ) * |v|) =
          15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * |b0| ^ (3 : ℕ) * |v| by ring]
      have h3 : |5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * (3 * (l2 : ℝ) - 2 * (l1 : ℝ)) * b0 * v ^ (3 : ℕ)| ≤
          15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * |b0| ^ (3 : ℕ) * |v| := by
        have h3l_pos : 0 < 3 * (l2 : ℝ) - 2 * (l1 : ℝ) := by linarith
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * (3 * (l2 : ℝ) - 2 * (l1 : ℝ)))]
        have hl3 : 3 * (l2 : ℝ) - 2 * (l1 : ℝ) ≤ 3 * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) :=
          (by linarith : 3 * (l2 : ℝ) - 2 * (l1 : ℝ) ≤ 3 * (l2 : ℝ)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl21_ge1))
        have hbv : |b0| * |v| ^ (3 : ℕ) ≤ |b0| ^ (3 : ℕ) * |v| := by
          have hv2 : |v| ^ (2 : ℕ) ≤ |b0| ^ (2 : ℕ) := pow_le_pow_left₀ (abs_nonneg v) hv_le_b0 2
          have := mul_le_mul_of_nonneg_left hv2 (by positivity : 0 ≤ |b0| * |v|)
          linarith [show |b0| * |v| * |v| ^ (2 : ℕ) = |b0| * |v| ^ (3 : ℕ) by ring,
            show |b0| * |v| * |b0| ^ (2 : ℕ) = |b0| ^ (3 : ℕ) * |v| by ring]
        have := mul_le_mul (mul_le_mul_of_nonneg_left hl3 (by positivity : 0 ≤ 5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ))) hbv (by positivity) (by positivity)
        linarith [show 5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * (3 * (l2 : ℝ) - 2 * (l1 : ℝ)) * (|b0| * |v| ^ (3 : ℕ)) =
          5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * (3 * (l2 : ℝ) - 2 * (l1 : ℝ)) * |b0| * |v| ^ (3 : ℕ) by ring,
          show 5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * (3 * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ)) * (|b0| ^ (3 : ℕ) * |v|) =
          15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * |b0| ^ (3 : ℕ) * |v| by ring]
      have h4 : |(5 : ℝ) / 2 * (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)) * v ^ (4 : ℕ)| ≤
          5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * |b0| ^ (3 : ℕ) * |v| := by
        have h2l_pos : 0 < 2 * (l2 : ℝ) - (l1 : ℝ) := by linarith
        rw [abs_mul, abs_pow, abs_of_pos (by positivity : 0 < (5 : ℝ) / 2 * (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)))]
        have hl4 : 2 * (l2 : ℝ) - (l1 : ℝ) ≤ 2 * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) := by
          have h1' : (l2 : ℝ) ≤ (l2 : ℝ) ^ (2 : ℕ) := by have := le_mul_of_one_le_right hl2_rpos.le (by linarith : (1 : ℝ) ≤ (l2 : ℝ)); linarith [sq (l2 : ℝ)]
          exact (by linarith : 2 * (l2 : ℝ) - (l1 : ℝ) ≤ 2 * (l2 : ℝ) ^ (2 : ℕ)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl21_ge1))
        have hbv : |v| ^ (4 : ℕ) ≤ |b0| ^ (3 : ℕ) * |v| := by
          have hv3 : |v| ^ (3 : ℕ) ≤ |b0| ^ (3 : ℕ) := pow_le_pow_left₀ (abs_nonneg v) hv_le_b0 3
          have := mul_le_mul_of_nonneg_right hv3 (abs_nonneg v)
          linarith [show |v| ^ (3 : ℕ) * |v| = |v| ^ (4 : ℕ) by ring]
        have := mul_le_mul (mul_le_mul_of_nonneg_left hl4 (by positivity : 0 ≤ (5 : ℝ) / 2 * (l1 : ℝ) ^ (3 : ℕ))) hbv (by positivity) (by positivity)
        linarith [show (5 : ℝ) / 2 * (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ)) * (|b0| ^ (3 : ℕ) * |v|) =
          5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * |b0| ^ (3 : ℕ) * |v| by ring]
      set T1 := -5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * b0 ^ (3 : ℕ) * v
      set T2 := 15 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) * b0 ^ (2 : ℕ) * v ^ (2 : ℕ)
      set T3 := 5 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * (3 * (l2 : ℝ) - 2 * (l1 : ℝ)) * b0 * v ^ (3 : ℕ)
      set T4 := (5 : ℝ) / 2 * (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)) * v ^ (4 : ℕ)
      have ha1 := abs_sub (T1 - T2 - T3) T4
      have ha2 := abs_sub (T1 - T2) T3
      have ha3 := abs_sub T1 T2
      linarith
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hm_pos, abs_of_pos ha_rpos, abs_of_pos (pow_pos hd0_pos 6)]
    have hb03 : |b0| ^ (3 : ℕ) ≤ 31 ^ (3 : ℕ) * (Δ ^ (6 : ℕ) / Ω ^ (9 : ℕ)) := by
      have := pow_le_pow_left₀ (abs_nonneg b0) hb0_abs 3
      rwa [show (31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) ^ (3 : ℕ) = 31 ^ (3 : ℕ) * (Δ ^ (6 : ℕ) / Ω ^ (9 : ℕ)) by ring] at this
    have hd06 : (D : ℝ) ^ (6 : ℕ) ≤ (d0 : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 6
    have hp2_b : |p2| ≤ (40 * 31 ^ (3 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Δ ^ (6 : ℕ) / Ω ^ (9 : ℕ)) * |v| := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb03 (by positivity : 0 ≤ 40 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ))) (abs_nonneg v)
      linarith [hp2_abs, show 40 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (31 ^ (3 : ℕ) * (Δ ^ (6 : ℕ) / Ω ^ (9 : ℕ))) * |v| =
        (40 * 31 ^ (3 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Δ ^ (6 : ℕ) / Ω ^ (9 : ℕ)) * |v| by ring]
    have hdiv := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2_b (by positivity : 0 ≤ 4 * (m : ℝ) * (a : ℝ))) (pow_pos hd0_pos 6).le).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 6) hd06)
    have hrew : 4 * (m : ℝ) * (a : ℝ) * ((40 * 31 ^ (3 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * (Δ ^ (6 : ℕ) / Ω ^ (9 : ℕ)) * |v|) / (D : ℝ) ^ (6 : ℕ) =
        (4 * 40 * 31 ^ (3 : ℕ)) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * |v| := by
      rw [hm_eq, ha_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew] at hdiv
    have hconst : (4 * 40 * 31 ^ (3 : ℕ) : ℝ) ≤ 5 * (10 : ℝ) ^ (6 : ℕ) := by norm_num
    have hnn : 0 ≤ ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * |v| := by positivity
    have := mul_le_mul_of_nonneg_right hconst hnn
    linarith
  -- Term C4: |b0 - b0_mod| term <= (10^6 / (3 * l1 * Δ)) * (A0 * v^2)
  have hC4 : |-12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) * (b0 - b0_mod) / d0h ^ (5 : ℕ)| ≤
      ((10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ)) * (A0 * v ^ (2 : ℕ)) := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hd0h_pos 5),
      show |-12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ)| =
        12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) by
        rw [show -12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) =
          -(12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ)) by ring,
          abs_neg, abs_of_nonneg (by positivity)]]
    have hd5 : (D : ℝ) ^ (5 : ℕ) ≤ d0h ^ (5 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0h_lo 5
    have hdiv := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb0_err (by positivity : 0 ≤ 12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ))) (pow_pos hd0h_pos 5).le).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 5) hd5)
    have hrew : 12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) *
          (61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ))) / (D : ℝ) ^ (5 : ℕ) =
        (732000 / (3 * (l1 : ℝ) * Δ)) * (A0 * v ^ (2 : ℕ)) := by
      dsimp only [A0]; rw [hm_eq, ha_eq, hD_eq, mul_pow, mul_pow]
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hl1_rpos.ne']; try ring
    rw [hrew] at hdiv
    have hconst : (732000 : ℝ) / (3 * (l1 : ℝ) * Δ) ≤ (10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact hdiv.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
  -- Term C5: |1/d0h^5 - 1/u0^5| term <= (10^12 / (H * Ω^3)) * (A0 * v^2)
  have hC5 : |-12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) * b0_mod * (1 / d0h ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ))| ≤
      ((10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ))) * (A0 * v ^ (2 : ℕ)) := by
    have hinv5 : |1 / d0h ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ)| ≤ 4 * (10 : ℝ) ^ (8 : ℕ) * Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ)) := by
      have hid : 1 / d0h ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ) =
          (u0 - d0h) * (u0 ^ 4 + u0 ^ 3 * d0h + u0 ^ 2 * d0h ^ 2 + u0 * d0h ^ 3 + d0h ^ 4) / (d0h ^ 5 * u0 ^ 5) := by
        field_simp [hd0h_pos.ne', hu0_pos.ne']; try ring
      rw [hid, abs_div, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < u0 ^ 4 + u0 ^ 3 * d0h + u0 ^ 2 * d0h ^ 2 + u0 * d0h ^ 3 + d0h ^ 4),
        abs_of_pos (by positivity : 0 < d0h ^ 5 * u0 ^ 5)]
      have hpoly : u0 ^ 4 + u0 ^ 3 * d0h + u0 ^ 2 * d0h ^ 2 + u0 * d0h ^ 3 + d0h ^ 4 ≤ 405 * (D : ℝ) ^ 4 := by
        have h1 : u0 ^ 4 ≤ 81 * (D : ℝ) ^ 4 := by have := pow_le_pow_left₀ hu0_pos.le hu0_hi 4; linarith [show (3 * (D : ℝ)) ^ 4 = 81 * (D : ℝ) ^ 4 by ring]
        have h2 : u0 ^ 3 * d0h ≤ 81 * (D : ℝ) ^ 4 := by
          have := mul_le_mul (pow_le_pow_left₀ hu0_pos.le hu0_hi 3) hd0h_hi hd0h_pos.le (by positivity)
          linarith [show (3 * (D : ℝ)) ^ 3 * (3 * (D : ℝ)) = 81 * (D : ℝ) ^ 4 by ring]
        have h3 : u0 ^ 2 * d0h ^ 2 ≤ 81 * (D : ℝ) ^ 4 := by
          have := mul_le_mul (pow_le_pow_left₀ hu0_pos.le hu0_hi 2) (pow_le_pow_left₀ hd0h_pos.le hd0h_hi 2) (by positivity) (by positivity)
          linarith [show (3 * (D : ℝ)) ^ 2 * (3 * (D : ℝ)) ^ 2 = 81 * (D : ℝ) ^ 4 by ring]
        have h4 : u0 * d0h ^ 3 ≤ 81 * (D : ℝ) ^ 4 := by
          have := mul_le_mul hu0_hi (pow_le_pow_left₀ hd0h_pos.le hd0h_hi 3) (by positivity) (by positivity)
          linarith [show (3 * (D : ℝ)) * (3 * (D : ℝ)) ^ 3 = 81 * (D : ℝ) ^ 4 by ring]
        have h5 : d0h ^ 4 ≤ 81 * (D : ℝ) ^ 4 := by have := pow_le_pow_left₀ hd0h_pos.le hd0h_hi 4; linarith [show (3 * (D : ℝ)) ^ 4 = 81 * (D : ℝ) ^ 4 by ring]
        linarith
      have hden : (D : ℝ) ^ 10 / 32 ≤ d0h ^ 5 * u0 ^ 5 := by
        have h1 : (D : ℝ) ^ 5 ≤ d0h ^ 5 := pow_le_pow_left₀ hD_rpos.le hd0h_lo 5
        have h2 : (D : ℝ) ^ 5 / 32 ≤ u0 ^ 5 := by
          have := pow_le_pow_left₀ (by positivity) hu0_lo 5; linarith [show ((D : ℝ) / 2) ^ 5 = (D : ℝ) ^ 5 / 32 by ring]
        have := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith [show (D : ℝ) ^ 5 * ((D : ℝ) ^ 5 / 32) = (D : ℝ) ^ 10 / 32 by ring]
      have hnum := mul_le_mul hd0_ap hpoly (by positivity) (by positivity)
      have hdiv := (div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ d0h ^ 5 * u0 ^ 5)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      have hrew : (30000 * Δ / Ω ^ (3 : ℕ)) * (405 * (D : ℝ) ^ 4) / ((D : ℝ) ^ 10 / 32) =
          (30000 * 405 * 32) * (Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ))) := by
        field_simp [hD_rpos.ne', hΩ_pos.ne']; try ring
      rw [hrew] at hdiv
      have hconst : (30000 * 405 * 32 : ℝ) ≤ 4 * (10 : ℝ) ^ (8 : ℕ) := by norm_num
      have := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ)))
      linarith [show 4 * (10 : ℝ) ^ (8 : ℕ) * (Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ))) =
        4 * (10 : ℝ) ^ (8 : ℕ) * Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ)) by ring]
    rw [abs_mul, abs_mul,
      show |-12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ)| =
        12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) by
        rw [show -12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) =
          -(12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ)) by ring,
          abs_neg, abs_of_nonneg (by positivity)]]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hb0_mod_abs (by positivity : 0 ≤ 12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ))) hinv5 (abs_nonneg _) (by positivity)
    have hrew : 12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) *
          (30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) * (4 * (10 : ℝ) ^ (8 : ℕ) * Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ))) =
        (48 * (10 : ℝ) ^ (9 : ℕ) / (H * Ω ^ (3 : ℕ))) * (A0 * v ^ (2 : ℕ)) := by
      dsimp only [A0]; rw [hm_eq, ha_eq, hD_eq, mul_pow, mul_pow]
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew] at h1
    have hconst : (48 * (10 : ℝ) ^ (9 : ℕ) : ℝ) / (H * Ω ^ (3 : ℕ)) ≤ (10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
  -- Combine all errors into |A0 * v^2 - sz| <= E_tot(v)
  set E0a : ℝ := 40000 * U ^ (20 : ℕ) / Δ
  set E0b : ℝ := 2 * (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ)))
  set E1a : ℝ := ((10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ)) * (A0 * v ^ (2 : ℕ))
  set E1b : ℝ := ((10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ))) * (A0 * v ^ (2 : ℕ))
  set E2v : ℝ := (8 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * |v| ^ (3 : ℕ)
  set E3v : ℝ := 5 * (10 : ℝ) ^ (6 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * |v|
  have hAv_sz : |A0 * v ^ (2 : ℕ) - (sz : ℝ)| ≤ E0a + E0b + E1a + E1b + E2v + E3v := by
    have h1 : |((m : ℝ) / (d0 : ℝ) ^ (5 : ℕ)) * (-4 * (a : ℝ) * p1 + (10 * (a : ℝ) ^ (2 : ℕ) * p1 - 4 * (a : ℝ) * p2) / (d0 : ℝ)) - A0 * v ^ (2 : ℕ)| ≤
        (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) + E1a + E1b + E2v + E3v := by
      rw [hsplit_alg]
      set X1 := (m : ℝ) * p1 * ((-4 * (a : ℝ) / (d0 : ℝ) ^ (5 : ℕ) + 10 * (a : ℝ) ^ (2 : ℕ) / (d0 : ℝ) ^ (6 : ℕ)) - (-4 * (a : ℝ) / d0h ^ (5 : ℕ)))
      set X2 := -4 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (2 * (l2 : ℝ) - (l1 : ℝ)) * v ^ (3 : ℕ) / d0h ^ (5 : ℕ)
      set X3 := -4 * (m : ℝ) * (a : ℝ) * p2 / (d0 : ℝ) ^ (6 : ℕ)
      set X4 := -12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) * (b0 - b0_mod) / d0h ^ (5 : ℕ)
      set X5 := -12 * (m : ℝ) * (a : ℝ) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * v ^ (2 : ℕ) * b0_mod * (1 / d0h ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ))
      have ha1 := abs_add_le (X1 + X2 + X3 + X4) X5
      have ha2 := abs_add_le (X1 + X2 + X3) X4
      have ha3 := abs_add_le (X1 + X2) X3
      have ha4 := abs_add_le X1 X2
      linarith
    have htri1 := abs_add_le (A0 * v ^ (2 : ℕ) - ((m : ℝ) / (d0 : ℝ) ^ (5 : ℕ)) * (-4 * (a : ℝ) * p1 + (10 * (a : ℝ) ^ (2 : ℕ) * p1 - 4 * (a : ℝ) * p2) / (d0 : ℝ)))
      (((m : ℝ) / (d0 : ℝ) ^ (5 : ℕ)) * (-4 * (a : ℝ) * p1 + (10 * (a : ℝ) ^ (2 : ℕ) * p1 - 4 * (a : ℝ) * p2) / (d0 : ℝ)) - Upsilon)
    have htri2 := abs_add_le (A0 * v ^ (2 : ℕ) - Upsilon) (Upsilon - (sz : ℝ))
    rw [sub_add_sub_cancel] at htri1 htri2
    rw [abs_sub_comm] at h1 hUps_alg
    dsimp only [E0a, E0b]
    linarith
  -- Step D: Prove each error term <= (1/12) * A0 * v^2, so |A0 * v^2 - sz| <= (1/2) * A0 * v^2!
  have hA0_lo_coeff : 6 / (Δ ^ (2 : ℕ) * Ω ^ (2 : ℕ)) ≤ A0 := by
    dsimp only [A0]; rw [ha_eq, mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : (1 : ℝ) ≤ (l1 : ℝ) ^ (3 : ℕ) := one_le_pow₀ hl1_ge1
    have h2 : (2 : ℝ) ≤ (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) := by
      have := mul_le_mul h1 hl2_ge2 (by norm_num) (by positivity); linarith
    have h3 : (2 : ℝ) ≤ (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) :=
      h2.trans (le_mul_of_one_le_right (by positivity) hl21_ge1)
    linarith
  have hv_gt1 : Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) < |v| := by linarith [show 0 ≤ Real.sqrt Δ * U ^ (12 : ℕ) by positivity]
  have hv_gt2 : Real.sqrt Δ * U ^ (12 : ℕ) < |v| := by linarith [show 0 ≤ Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) by positivity]
  have hE0a_le : E0a ≤ A0 * v ^ (2 : ℕ) / 12 := by
    have hv2 : Δ * U ^ (24 : ℕ) ≤ v ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hv_gt2.le 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hΔ_pos.le] at this
      rwa [show Δ * (U ^ (12 : ℕ)) ^ (2 : ℕ) = Δ * U ^ (24 : ℕ) by ring] at this
    have hAv : 6 * U ^ (24 : ℕ) / (Δ * Ω ^ (2 : ℕ)) ≤ A0 * v ^ (2 : ℕ) := by
      have := mul_le_mul hA0_lo_coeff hv2 (by positivity) (by positivity)
      have hrew : 6 / (Δ ^ (2 : ℕ) * Ω ^ (2 : ℕ)) * (Δ * U ^ (24 : ℕ)) = 6 * U ^ (24 : ℕ) / (Δ * Ω ^ (2 : ℕ)) := by
        field_simp [hΔ_pos.ne', hΩ_pos.ne']; try ring
      linarith
    have h1 : E0a ≤ 6 * U ^ (24 : ℕ) / (Δ * Ω ^ (2 : ℕ)) / 12 := by
      dsimp only [E0a]
      have hΩ2 : Ω ^ (2 : ℕ) ≤ U ^ (2 : ℕ) := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 2
      have hU2 : 80000 ≤ U ^ (2 : ℕ) := by
        have := pow_le_pow_left₀ (by positivity) hU_big 2; norm_num at this; linarith
      have hmul := mul_le_mul hU2 hΩ2 (by positivity) (by positivity)
      have hrew : 40000 * U ^ (20 : ℕ) / Δ = (80000 * Ω ^ (2 : ℕ) / U ^ (4 : ℕ)) * (6 * U ^ (24 : ℕ) / (Δ * Ω ^ (2 : ℕ)) / 12) := by
        field_simp [hΔ_pos.ne', hΩ_pos.ne', hU_pos.ne']; try ring
      rw [hrew]
      have hfac : 80000 * Ω ^ (2 : ℕ) / U ^ (4 : ℕ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show U ^ (2 : ℕ) * U ^ (2 : ℕ) = U ^ (4 : ℕ) by ring]
      exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans (by rw [one_mul])
    linarith
  have hE0b_le : E0b ≤ A0 * v ^ (2 : ℕ) / 12 := by
    have hv2 : Δ ^ (6 : ℕ) / H ^ (2 : ℕ) * U ^ (56 : ℕ) ≤ v ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hv_gt1.le 2
      rw [sq_abs, mul_pow, div_pow] at this
      rwa [show (Δ ^ (3 : ℕ)) ^ (2 : ℕ) / H ^ (2 : ℕ) * (U ^ (28 : ℕ)) ^ (2 : ℕ) = Δ ^ (6 : ℕ) / H ^ (2 : ℕ) * U ^ (56 : ℕ) by ring] at this
    have hAv : 6 * Δ ^ (4 : ℕ) * U ^ (56 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (2 : ℕ)) ≤ A0 * v ^ (2 : ℕ) := by
      have := mul_le_mul hA0_lo_coeff hv2 (by positivity) (by positivity)
      have hrew : 6 / (Δ ^ (2 : ℕ) * Ω ^ (2 : ℕ)) * (Δ ^ (6 : ℕ) / H ^ (2 : ℕ) * U ^ (56 : ℕ)) =
          6 * Δ ^ (4 : ℕ) * U ^ (56 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (2 : ℕ)) := by
        field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
      linarith
    have h1 : E0b ≤ 6 * Δ ^ (4 : ℕ) * U ^ (56 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (2 : ℕ)) / 12 := by
      dsimp only [E0b]
      have hrew : 2 * (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) =
          (4 * (10 : ℝ) ^ (21 : ℕ) * (1 / Ω ^ (12 : ℕ)) / U ^ (11 : ℕ)) *
            (6 * Δ ^ (4 : ℕ) * U ^ (56 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (2 : ℕ)) / 12) := by
        field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hU_pos.ne']; try ring
      rw [hrew]
      have hfac : 4 * (10 : ℝ) ^ (21 : ℕ) * (1 / Ω ^ (12 : ℕ)) / U ^ (11 : ℕ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hU2 : 4 * (10 : ℝ) ^ (21 : ℕ) ≤ U ^ (2 : ℕ) := by
          have := pow_le_pow_left₀ (by positivity) hU_big 2; norm_num at this; linarith
        have := mul_le_mul hU2 hΩ_inv12 (by positivity) (by positivity)
        linarith [show U ^ (2 : ℕ) * U ^ (9 : ℕ) = U ^ (11 : ℕ) by ring]
      exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans (by rw [one_mul])
    linarith
  have hE1a_le : E1a ≤ A0 * v ^ (2 : ℕ) / 12 := by
    dsimp only [E1a]
    have hfac : (10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hΔ6 : (10 : ℝ) ^ (6 : ℕ) * 12 ≤ 3 * Δ := by
        have hU300 : (1 : ℝ) ≤ U ^ (300 : ℕ) := one_le_pow₀ hU_ge1
        have hΔ38 : (10 : ℝ) ^ (38 : ℕ) ≤ Δ := (le_mul_of_one_le_right (by positivity) hU300).trans hΔ_big
        have hnum : 4 * (10 : ℝ) ^ (6 : ℕ) ≤ (10 : ℝ) ^ (38 : ℕ) := by norm_num
        linarith
      exact hΔ6.trans (by
        have := le_mul_of_one_le_right (by positivity : 0 ≤ 3 * Δ) hl1_ge1
        linarith [show 1 * (3 * (l1 : ℝ) * Δ) = 3 * Δ * (l1 : ℝ) by ring])
    have := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ A0 * v ^ (2 : ℕ))
    linarith
  have hE1b_le : E1b ≤ A0 * v ^ (2 : ℕ) / 12 := by
    dsimp only [E1b]
    have hfac : (10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
        have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
      have hΩ3 : 1 / U ^ (3 : ℕ) ≤ Ω ^ (3 : ℕ) := by
        rw [div_le_iff₀ (pow_pos hU_pos 3)]; rw [div_le_iff₀ (pow_pos hΩ_pos 3)] at hΩinv3; linarith
      have hU3 : U ^ (3 : ℕ) ≤ U ^ (150 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hΔ2 : (1 : ℝ) ≤ Δ ^ (2 : ℕ) := one_le_pow₀ hΔ_ge1
      have hH_lo : (10 : ℝ) ^ (20 : ℕ) * U ^ (3 : ℕ) ≤ H := by
        have := mul_le_mul hΔ2 (mul_le_mul_of_nonneg_left hU3 (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ))) (by positivity) (by positivity)
        linarith [hH_ge_Δ2]
      have hmul := mul_le_mul hH_lo hΩ3 (by positivity) (by positivity)
      have hlhs : (10 : ℝ) ^ (20 : ℕ) * U ^ (3 : ℕ) * (1 / U ^ (3 : ℕ)) = (10 : ℝ) ^ (20 : ℕ) := by
        field_simp [hU_pos.ne']
      rw [hlhs] at hmul
      norm_num at hmul ⊢; linarith
    have := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ A0 * v ^ (2 : ℕ))
    linarith
  have hE2v_le : E2v ≤ A0 * v ^ (2 : ℕ) / 12 := by
    dsimp only [E2v]
    have hrew : (8 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * |v| ^ (3 : ℕ) =
        (8 * Ω ^ (3 : ℕ) * |v| / (3 * ((l2 : ℝ) - (l1 : ℝ)) * Δ ^ (2 : ℕ))) * (A0 * v ^ (2 : ℕ)) := by
      dsimp only [A0]; rw [ha_eq, mul_pow, show |v| ^ (3 : ℕ) = |v| * v ^ (2 : ℕ) by rw [pow_succ', sq_abs]]
      field_simp [hΔ_pos.ne', hΩ_pos.ne', hl1_rpos.ne', hl2_rpos.ne', (by linarith : (l2 : ℝ) - (l1 : ℝ) ≠ 0)]; try ring
    rw [hrew]
    have hfac : 8 * Ω ^ (3 : ℕ) * |v| / (3 * ((l2 : ℝ) - (l1 : ℝ)) * Δ ^ (2 : ℕ)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : Ω ^ (3 : ℕ) * |v| ≤ 610000 * U ^ (5 : ℕ) * Δ := by
        have hrat : (l2 : ℝ) / (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := (div_le_self hl2_rpos.le hl1_ge1).trans hl2_hi
        have hv1 : |v| ≤ 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) :=
          hv_ub.trans (by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by norm_num : (0 : ℝ) ≤ 122000)) (by positivity : 0 ≤ Δ / Ω ^ (3 : ℕ))
            linarith [show 122000 * (5 * U ^ (5 : ℕ)) * (Δ / Ω ^ (3 : ℕ)) = 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) by ring])
        have := mul_le_mul_of_nonneg_left hv1 (pow_pos hΩ_pos 3).le
        have hrew2 : Ω ^ (3 : ℕ) * (610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ))) = 610000 * U ^ (5 : ℕ) * Δ := by
          field_simp [hΩ_pos.ne']
        linarith
      have hU5 : U ^ (5 : ℕ) ≤ U ^ (300 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hΔ_ge : 32 * 610000 * U ^ (5 : ℕ) ≤ Δ := by
        have := mul_le_mul (show (32 * 610000 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num) hU5 (by positivity) (by positivity)
        linarith [hΔ_big]
      have h2 : 32 * 610000 * U ^ (5 : ℕ) * Δ ≤ Δ ^ (2 : ℕ) := by
        have := mul_le_mul_of_nonneg_right hΔ_ge hΔ_pos.le; linarith [sq Δ]
      have h3 : 3 * Δ ^ (2 : ℕ) ≤ 3 * ((l2 : ℝ) - (l1 : ℝ)) * Δ ^ (2 : ℕ) := by
        have := le_mul_of_one_le_right (by positivity : 0 ≤ 3 * Δ ^ (2 : ℕ)) hl21_ge1
        linarith [show 3 * ((l2 : ℝ) - (l1 : ℝ)) * Δ ^ (2 : ℕ) = 3 * Δ ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) by ring]
      linarith [show 8 * Ω ^ (3 : ℕ) * |v| * 12 = 96 * (Ω ^ (3 : ℕ) * |v|) by ring,
        show 96 * (610000 * U ^ (5 : ℕ) * Δ) = 3 * (32 * 610000 * U ^ (5 : ℕ) * Δ) by ring]
    have := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ A0 * v ^ (2 : ℕ))
    linarith
  have hE3v_le : E3v ≤ A0 * v ^ (2 : ℕ) / 12 := by
    dsimp only [E3v]
    have hv_pos : 0 < |v| := lt_trans (by positivity) hv_gt1
    have hrew : 5 * (10 : ℝ) ^ (6 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * |v| =
        (5 * (10 : ℝ) ^ (6 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * Δ ^ (3 : ℕ) / (3 * H * Ω ^ (6 : ℕ) * |v|)) * (A0 * v ^ (2 : ℕ)) := by
      dsimp only [A0]; rw [ha_eq, mul_pow, ← sq_abs v]
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hl1_rpos.ne', hl2_rpos.ne', (by linarith : (l2 : ℝ) - (l1 : ℝ) ≠ 0), hv_pos.ne']; try ring
    rw [hrew]
    have hfac : 5 * (10 : ℝ) ^ (6 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * Δ ^ (3 : ℕ) / (3 * H * Ω ^ (6 : ℕ) * |v|) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hl_sq : (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 25 * U ^ (10 : ℕ) := by
        have := mul_le_mul hl2_hi (by linarith : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ)) (by linarith) (by positivity)
        linarith [show 5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ)) = 25 * U ^ (10 : ℕ) by ring]
      have hΩinv6 : 1 / Ω ^ (6 : ℕ) ≤ U ^ (6 : ℕ) := by
        have := pow_le_pow_left₀ (by positivity) hΩ_inv 6; rwa [div_pow, one_pow] at this
      have hΩ6 : 1 / U ^ (6 : ℕ) ≤ Ω ^ (6 : ℕ) := by
        rw [div_le_iff₀ (pow_pos hU_pos 6)]; rw [div_le_iff₀ (pow_pos hΩ_pos 6)] at hΩinv6; linarith
      have hrhs_lo : 3 * Δ ^ (3 : ℕ) * U ^ (22 : ℕ) ≤ 3 * H * Ω ^ (6 : ℕ) * |v| := by
        have h1 := mul_le_mul hΩ6 hv_gt1.le (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * H)
        have hlhs : 3 * H * (1 / U ^ (6 : ℕ) * (Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ))) = 3 * Δ ^ (3 : ℕ) * U ^ (22 : ℕ) := by
          field_simp [hH_pos.ne', hU_pos.ne']; try ring
        linarith [show 3 * H * (Ω ^ (6 : ℕ) * |v|) = 3 * H * Ω ^ (6 : ℕ) * |v| by ring]
      have hU12 : 5 * (10 : ℝ) ^ (6 : ℕ) * 25 * 12 ≤ 3 * U ^ (12 : ℕ) := by
        have h1 : U ≤ U ^ (12 : ℕ) := by
          have := pow_le_pow_right₀ hU_ge1 (show 1 ≤ 12 by omega); rwa [pow_one] at this
        norm_num at hU_big ⊢; linarith
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl_sq (by norm_num : (0 : ℝ) ≤ 5 * (10 : ℝ) ^ (6 : ℕ) * 12)) (pow_pos hΔ_pos 3).le
      have h2 := mul_le_mul_of_nonneg_right hU12 (by positivity : 0 ≤ U ^ (10 : ℕ) * Δ ^ (3 : ℕ))
      linarith [show 5 * (10 : ℝ) ^ (6 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * Δ ^ (3 : ℕ) * 12 =
          5 * (10 : ℝ) ^ (6 : ℕ) * 12 * ((l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) * Δ ^ (3 : ℕ) by ring,
        show 5 * (10 : ℝ) ^ (6 : ℕ) * 12 * (25 * U ^ (10 : ℕ)) * Δ ^ (3 : ℕ) =
          (5 * (10 : ℝ) ^ (6 : ℕ) * 25 * 12) * (U ^ (10 : ℕ) * Δ ^ (3 : ℕ)) by ring,
        show 3 * U ^ (12 : ℕ) * (U ^ (10 : ℕ) * Δ ^ (3 : ℕ)) = 3 * Δ ^ (3 : ℕ) * U ^ (22 : ℕ) by ring]
    have := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ A0 * v ^ (2 : ℕ))
    linarith
  have hhalf : |A0 * v ^ (2 : ℕ) - (sz : ℝ)| ≤ A0 * v ^ (2 : ℕ) / 2 := by linarith
  have hv_pos_sq : 0 < A0 * v ^ (2 : ℕ) := by
    have hv_pos : 0 < |v| := lt_trans (by positivity) hv_gt1
    rw [← sq_abs v]; positivity
  have hsz_pos : (0 : ℝ) < (sz : ℝ) := by linarith [(abs_le.mp hhalf).2]
  have hsz_ge1 : (1 : ℤ) ≤ sz := by
    have : (0 : ℤ) < sz := by exact_mod_cast hsz_pos
    omega
  set s : ℕ := sz.toNat
  have hs_cast : (s : ℝ) = (sz : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ sz)
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; omega
  have hs_lo : A0 * v ^ (2 : ℕ) / 2 ≤ (s : ℝ) := by rw [hs_cast]; linarith [(abs_le.mp hhalf).2]
  have hs_hi : (s : ℝ) ≤ 3 / 2 * (A0 * v ^ (2 : ℕ)) := by rw [hs_cast]; linarith [(abs_le.mp hhalf).1]
  have hv2_lo : (2 : ℝ) / 3 * (s : ℝ) / A0 ≤ v ^ (2 : ℕ) := by rw [div_le_iff₀ hA0_pos]; linarith
  have hv2_hi : v ^ (2 : ℕ) ≤ 2 * (s : ℝ) / A0 := by rw [le_div_iff₀ hA0_pos]; linarith
  have hs_ub : (s : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) * U ^ (33 : ℕ) := by
    have hv2_ub : v ^ (2 : ℕ) ≤ (122000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ))) ^ (2 : ℕ) := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg v) hv_ub 2
    have h1 := mul_le_mul_of_nonneg_left hv2_ub (by positivity : 0 ≤ 3 / 2 * A0)
    have hrew : 3 / 2 * A0 * (122000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ))) ^ (2 : ℕ) =
        (9 / 2 * 122000 ^ (2 : ℕ)) * ((l1 : ℝ) * (l2 : ℝ) ^ (3 : ℕ) * ((l2 : ℝ) - (l1 : ℝ))) * (1 / Ω ^ (8 : ℕ)) := by
      dsimp only [A0]; rw [ha_eq, mul_pow, mul_pow, mul_pow, div_pow, div_pow]
      field_simp [hΔ_pos.ne', hΩ_pos.ne', hl1_rpos.ne']; try ring
    rw [hrew] at h1
    have hl_prod : (l1 : ℝ) * (l2 : ℝ) ^ (3 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 3125 * U ^ (25 : ℕ) := by
      have hl1_hi : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := hl1_le_l2.trans hl2_hi
      have hl21_hi : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := by linarith
      have hl2_3 : (l2 : ℝ) ^ (3 : ℕ) ≤ 125 * U ^ (15 : ℕ) := by
        have := pow_le_pow_left₀ hl2_rpos.le hl2_hi 3; linarith [show (5 * U ^ (5 : ℕ)) ^ (3 : ℕ) = 125 * U ^ (15 : ℕ) by ring]
      have ha1 := mul_le_mul hl1_hi hl2_3 (by positivity) (by positivity)
      have ha2 := mul_le_mul ha1 hl21_hi (by positivity) (by positivity)
      linarith [show 5 * U ^ (5 : ℕ) * (125 * U ^ (15 : ℕ)) * (5 * U ^ (5 : ℕ)) = 3125 * U ^ (25 : ℕ) by ring]
    have hΩinv8 : 1 / Ω ^ (8 : ℕ) ≤ U ^ (8 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 8; rwa [div_pow, one_pow] at this
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hl_prod (by positivity : 0 ≤ (9 : ℝ) / 2 * 122000 ^ (2 : ℕ))) hΩinv8 (by positivity) (by positivity)
    have hconst : (9 / 2 * 122000 ^ (2 : ℕ) * 3125 : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) := by norm_num
    have h3 := mul_le_mul_of_nonneg_right hconst (pow_pos hU_pos 33).le
    linarith [show 9 / 2 * 122000 ^ (2 : ℕ) * (3125 * U ^ (25 : ℕ)) * U ^ (8 : ℕ) =
      (9 / 2 * 122000 ^ (2 : ℕ) * 3125) * U ^ (33 : ℕ) by ring]
  -- Replace v by sqrt(2 * s / A0) in E1a, E1b, E2v, E3v
  have hv_le_rt : |v| ≤ Real.sqrt 2 * Real.sqrt ((s : ℝ) / A0) := by
    have h1 := Real.sqrt_le_sqrt hv2_hi
    rw [Real.sqrt_sq_eq_abs, show 2 * (s : ℝ) / A0 = 2 * ((s : ℝ) / A0) by ring, Real.sqrt_mul (by norm_num)] at h1
    exact h1
  have hrt2 : Real.sqrt 2 ≤ 2 := by
    have : Real.sqrt 2 ^ (2 : ℕ) ≤ 2 ^ (2 : ℕ) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    by_contra hlt; have := pow_lt_pow_left₀ (not_le.mp hlt) (by norm_num) (by norm_num : 2 ≠ 0); linarith
  have hAv_le_2s : A0 * v ^ (2 : ℕ) ≤ 2 * (s : ℝ) := by linarith
  have hE1a_s : E1a ≤ ((10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ)) * (2 * (s : ℝ)) :=
    mul_le_mul_of_nonneg_left hAv_le_2s (by positivity)
  have hE1b_s : E1b ≤ ((10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ))) * (2 * (s : ℝ)) :=
    mul_le_mul_of_nonneg_left hAv_le_2s (by positivity)
  have hE2v_s : E2v ≤ (24 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0) := by
    dsimp only [E2v]
    have hv3 : |v| ^ (3 : ℕ) ≤ 3 * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0) := by
      have h1 : |v| ^ (3 : ℕ) = v ^ (2 : ℕ) * |v| := by rw [pow_succ, sq_abs]
      rw [h1]
      have h2 := mul_le_mul hv2_hi hv_le_rt (abs_nonneg v) (by positivity)
      have h2rt2 : 2 * Real.sqrt 2 ≤ 3 := by
        have hsq : (2 * Real.sqrt 2) ^ (2 : ℕ) ≤ 3 ^ (2 : ℕ) := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        by_contra hlt; have := pow_lt_pow_left₀ (not_le.mp hlt) (by norm_num) (by norm_num : 2 ≠ 0); linarith
      have h3 := mul_le_mul_of_nonneg_right h2rt2 (by positivity : 0 ≤ ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0))
      linarith [show 2 * (s : ℝ) / A0 * (Real.sqrt 2 * Real.sqrt ((s : ℝ) / A0)) =
        (2 * Real.sqrt 2) * (((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0)) by ring,
        show 3 * (((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0)) = 3 * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0) by ring]
    have := mul_le_mul_of_nonneg_left hv3 (by positivity : 0 ≤ (8 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ))
    linarith [show (8 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * (3 * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0)) =
      (24 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0) by ring]
  have hE3v_s : E3v ≤ (10 : ℝ) ^ (7 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * Real.sqrt ((s : ℝ) / A0) := by
    dsimp only [E3v]
    have hv_le2 : |v| ≤ 2 * Real.sqrt ((s : ℝ) / A0) :=
      hv_le_rt.trans (mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg _))
    have := mul_le_mul_of_nonneg_left hv_le2 (by positivity : 0 ≤ 5 * (10 : ℝ) ^ (6 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))))
    linarith [show 5 * (10 : ℝ) ^ (6 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * (2 * Real.sqrt ((s : ℝ) / A0)) =
      (10 : ℝ) ^ (7 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * Real.sqrt ((s : ℝ) / A0) by ring]
  refine ⟨s, hs_ge1, hs_ub, hv2_lo, hv2_hi, ?_⟩
  rw [← hs_cast] at hAv_sz
  dsimp only [E0a, E0b] at hAv_sz
  linarith

-- Pointwise `Qoppa` approximation by `phi_k(r) = (6*k/a^2)*r - c3*r^(-5/4)`.
set_option maxHeartbeats 1600000 in
private lemma qoppa_phi_approx {m D a l1 l2 r d0 d1 d2 : ℕ}
    {H U Δ Ω R0 Cma u0 b0 b0_mod v b1 b2 : ℝ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hD_pos : 1 ≤ D) (hD_rpos : (0 : ℝ) < (D : ℝ))
    (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hd0_gt : D < d0) (hd1_gt : D < d1) (hd2_gt : D < d2) (hd0_le : d0 ≤ 2 * D)
    (hH_pos : 0 < H) (hU_ge1 : 1 ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hCma_pos : 0 < Cma) (hu0_pos : 0 < u0) (hr_pos : (0 : ℝ) < (r : ℝ))
    (hH_def : H = (m : ℝ) ^ ((1 : ℝ) / 5))
    (hΩ_hi : Ω ≤ U) (hΩ_inv : 1 / Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (ha_eq : (a : ℝ) = Δ * Ω) (hm_eq : (m : ℝ) = H ^ (5 : ℕ))
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ 1)
    (hΔ_big : (10 : ℝ) ^ (38 : ℕ) * U ^ (300 : ℕ) ≤ Δ)
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ H)
    (ha_le_D4 : 4 * (a : ℝ) ≤ (D : ℝ))
    (hu0_eq : u0 = Cma * (r : ℝ) ^ (-(1 : ℝ) / 4))
    (hu0_pow4 : u0 ^ (4 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ))
    (hu0_lo : (D : ℝ) / 2 ≤ u0) (hu0_hi : u0 ≤ 3 * (D : ℝ))
    (hb0_mod_def : b0_mod = -(1 : ℝ) / 4 * u0 / (r : ℝ))
    (hb0_err : |b0 - b0_mod| ≤ 61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)))
    (hb0_mod_abs : |b0_mod| ≤ 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb0_abs : |b0| ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hv_ub : |v| ≤ 122000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ)))
    (hv_le_b0 : |v| ≤ |b0|)
    (hb1_def : b1 = (d1 : ℝ) - (d0 : ℝ)) (hb2_def : b2 = (d2 : ℝ) - (d0 : ℝ))
    (hb1_eq : b1 = (l1 : ℝ) * b0) (hb2_eq : b2 = (l2 : ℝ) * b0 + v)
    (hb1_abs : |b1| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb2_abs : |b2| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
    (hb_small_D : 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) ≤ (D : ℝ) / 4)
    (hd0_ap : |(d0 : ℝ) + (a : ℝ) / 2 - u0| ≤ 30000 * Δ / Ω ^ (3 : ℕ))
    (hhits : ∀ d ∈ ({d0, d0 + a, d1, d1 + a, d2, d2 + a} : Finset ℕ),
      ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊) :
    let k : ℝ := (l1 : ℝ) * v
    let c3 : ℝ := (3 : ℝ) / 4 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * Cma / (a : ℝ) ^ (2 : ℕ)
    ∃ f : ℤ, |(6 * k / (a : ℝ) ^ (2 : ℕ)) * (r : ℝ) - c3 * (r : ℝ) ^ (-(5 : ℝ) / 4) - (f : ℝ)| ≤
      (10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
  intro k c3
  have hU_pos : 0 < U := by linarith
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by
    linarith [one_le_pow₀ hU_ge1 (n := 300), show (1 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num]
  have hd0_ge : (D : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0_gt.le
  have hd0_le_r : (d0 : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hd0_le
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by linarith
  have hl1_le_l2 : (l1 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl12.le
  have hl21_pos : (0 : ℝ) < (l2 : ℝ) - (l1 : ℝ) := by
    have : (l1 : ℝ) < (l2 : ℝ) := by exact_mod_cast hl12
    linarith
  have hl21_le : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := by linarith
  set δ : ℝ := (10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))
  set Qoppa : ℝ := (l1 : ℝ) * (((m : ℝ) / (d0 : ℝ) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
      ((m : ℝ) / ((d0 : ℝ) + b2) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ) + b2) ^ (2 : ℕ))) -
    (l2 : ℝ) * (((m : ℝ) / (d0 : ℝ) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
      ((m : ℝ) / ((d0 : ℝ) + b1) ^ (2 : ℕ) - (m : ℝ) / ((d0 : ℝ) + (a : ℝ) + b1) ^ (2 : ℕ)))
  obtain ⟨fz, hQ_close_f⟩ := qoppa_close_f_bound (H := H) (b1 := b1) (b2 := b2) (Qoppa := Qoppa)
    hD_pos hl1_rpos hl2_rpos hl12 hd0_gt hd1_gt hd2_gt hH_def hb1_def hb2_def rfl hhits
  refine ⟨fz, ?_⟩
  -- Term 1: |Qoppa - fz| <= 4 * l2 * H / D^2 <= 10^12 * U^15 / (Δ * Ω^5)
  have hT1 : |Qoppa - (fz : ℝ)| ≤ (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
    have h1 : 4 * (l2 : ℝ) * H / (D : ℝ) ^ (2 : ℕ) ≤ 20 * U ^ (5 : ℕ) / (H * Δ ^ (2 : ℕ)) := by
      rw [hD_eq, mul_pow]
      have hrew : 4 * (l2 : ℝ) * H / (H ^ (2 : ℕ) * Δ ^ (2 : ℕ)) = 4 * (l2 : ℝ) / (H * Δ ^ (2 : ℕ)) := by
        field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : 20 * U ^ (5 : ℕ) / (H * Δ ^ (2 : ℕ)) ≤ (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
      have hrew : 20 * U ^ (5 : ℕ) / (H * Δ ^ (2 : ℕ)) =
          (20 * Ω ^ (5 : ℕ) / ((10 : ℝ) ^ (12 : ℕ) * H * Δ * U ^ (10 : ℕ))) *
            ((10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))) := by
        field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hU_pos.ne']; try ring
      rw [hrew]
      have hfac : 20 * Ω ^ (5 : ℕ) / ((10 : ℝ) ^ (12 : ℕ) * H * Δ * U ^ (10 : ℕ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hΩ5 : Ω ^ (5 : ℕ) ≤ U ^ (10 : ℕ) :=
          (pow_le_pow_left₀ hΩ_pos.le hΩ_hi 5).trans (pow_le_pow_right₀ hU_ge1 (by omega))
        have hH1 : (1 : ℝ) ≤ H := by
          have : (1 : ℝ) ≤ Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΔ_ge1)
              (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hU_ge1))
          exact this.trans hH_ge_Δ2
        have hHD : (1 : ℝ) ≤ H * Δ := one_le_mul_of_one_le_of_one_le hH1 hΔ_ge1
        have h20 : (20 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) * (H * Δ) :=
          (by norm_num : (20 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ)).trans (le_mul_of_one_le_right (by positivity) hHD)
        have := mul_le_mul h20 hΩ5 (by positivity) (by positivity)
        linarith [show (10 : ℝ) ^ (12 : ℕ) * (H * Δ) * U ^ (10 : ℕ) = (10 : ℝ) ^ (12 : ℕ) * H * Δ * U ^ (10 : ℕ) by ring]
      exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans (by rw [one_mul])
    exact hQ_close_f.trans (h1.trans h2)
  -- Term 2: |Qoppa - Qmain| via Fab_remainder_bound + Q_alg
  set Qmain : ℝ := 6 * (m : ℝ) * (a : ℝ) * k / (d0 : ℝ) ^ (4 : ℕ) -
    12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ)
  have hQ_alg : (l1 : ℝ) * (6 * (m : ℝ) * (a : ℝ) * b2 / (d0 : ℝ) ^ 4 -
        12 * (m : ℝ) * (a : ℝ) * b2 * ((a : ℝ) + b2) / (d0 : ℝ) ^ 5) -
      (l2 : ℝ) * (6 * (m : ℝ) * (a : ℝ) * b1 / (d0 : ℝ) ^ 4 -
        12 * (m : ℝ) * (a : ℝ) * b1 * ((a : ℝ) + b1) / (d0 : ℝ) ^ 5) - Qmain =
      -12 * (m : ℝ) * (a : ℝ) * k * ((a : ℝ) + 2 * (l2 : ℝ) * b0 + v) / (d0 : ℝ) ^ (5 : ℕ) := by
    dsimp only [Qmain, k]; rw [hb1_eq, hb2_eq]; field_simp [hd0_pos.ne']; try ring
  have ha_le_B : (a : ℝ) ≤ U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
    rw [ha_eq, le_div_iff₀ (pow_pos hΩ_pos 3)]
    have hΩ4 : Ω ^ (4 : ℕ) ≤ U ^ (5 : ℕ) :=
      (pow_le_pow_left₀ hΩ_pos.le hΩ_hi 4).trans (pow_le_pow_right₀ hU_ge1 (by omega))
    have hΔ2 : Δ ≤ Δ ^ (2 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hΔ_ge1 hΔ_pos.le; linarith [sq Δ]
    have := mul_le_mul hΩ4 hΔ2 hΔ_pos.le (by positivity)
    linarith [show Δ * Ω * Ω ^ (3 : ℕ) = Ω ^ (4 : ℕ) * Δ by ring]
  have hk_ub : |k| ≤ 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) := by
    dsimp only [k]; rw [abs_mul, abs_of_pos hl1_rpos]
    have := mul_le_mul_of_nonneg_left hv_ub hl1_rpos.le
    have hrew : (l1 : ℝ) * (122000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ))) =
        122000 * (l2 : ℝ) * (Δ / Ω ^ (3 : ℕ)) := by field_simp [hl1_rpos.ne']; try ring
    rw [hrew] at this
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2_hi (by norm_num : (0 : ℝ) ≤ 122000)) (by positivity : 0 ≤ Δ / Ω ^ (3 : ℕ))
    linarith [show 122000 * (5 * U ^ (5 : ℕ)) * (Δ / Ω ^ (3 : ℕ)) = 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) by ring]
  have hT2 : |Qoppa - Qmain| ≤ 2 * (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
    have ha_d04 : |(a : ℝ)| ≤ (d0 : ℝ) / 4 := by rw [abs_of_pos ha_rpos]; linarith
    have hrem1 := Fab_remainder_bound hm_pos hd0_pos ha_d04 (hb1_abs.trans (by linarith))
    have hrem2 := Fab_remainder_bound hm_pos hd0_pos ha_d04 (hb2_abs.trans (by linarith))
    have hrem_one : ∀ b : ℝ, |b| ≤ 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) →
        15000 * (m : ℝ) * |(a : ℝ)| * |b| * (|(a : ℝ)| + |b|) ^ (2 : ℕ) / (d0 : ℝ) ^ (6 : ℕ) ≤
        (10 : ℝ) ^ (11 : ℕ) * (Δ * U ^ (15 : ℕ) / (H * Ω ^ (8 : ℕ))) := by
      intro b hb
      rw [abs_of_pos ha_rpos]
      set B5 := U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)
      have hb' : |b| ≤ 160 * B5 := by
        dsimp only [B5]
        linarith [show 160 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 160 * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) by ring]
      have hab : (a : ℝ) + |b| ≤ 161 * B5 := by linarith
      have hab2 : ((a : ℝ) + |b|) ^ (2 : ℕ) ≤ 161 ^ (2 : ℕ) * B5 ^ (2 : ℕ) := by
        have := pow_le_pow_left₀ (by positivity) hab 2; rwa [mul_pow] at this
      have hprod : |b| * ((a : ℝ) + |b|) ^ (2 : ℕ) ≤ (160 * 161 ^ (2 : ℕ)) * B5 ^ (3 : ℕ) := by
        have := mul_le_mul hb' hab2 (by positivity) (by positivity)
        linarith [show 160 * B5 * (161 ^ (2 : ℕ) * B5 ^ (2 : ℕ)) = (160 * 161 ^ (2 : ℕ)) * B5 ^ (3 : ℕ) by ring]
      have hd06 : (D : ℝ) ^ (6 : ℕ) ≤ (d0 : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 6
      have hdiv := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 15000 * (m : ℝ) * (a : ℝ))) (pow_pos hd0_pos 6).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 6) hd06)
      have hrew : 15000 * (m : ℝ) * (a : ℝ) * ((160 * 161 ^ (2 : ℕ)) * B5 ^ (3 : ℕ)) / (D : ℝ) ^ (6 : ℕ) =
          (15000 * 160 * 161 ^ (2 : ℕ)) * (Δ * U ^ (15 : ℕ) / (H * Ω ^ (8 : ℕ))) := by
        dsimp only [B5]; rw [hm_eq, ha_eq, hD_eq, mul_pow, div_pow, mul_pow]
        field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
      rw [hrew] at hdiv
      have hconst : (15000 * 160 * 161 ^ (2 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (11 : ℕ) := by norm_num
      have := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ Δ * U ^ (15 : ℕ) / (H * Ω ^ (8 : ℕ)))
      linarith [show 15000 * (m : ℝ) * (a : ℝ) * |b| * ((a : ℝ) + |b|) ^ (2 : ℕ) / (d0 : ℝ) ^ (6 : ℕ) =
        15000 * (m : ℝ) * (a : ℝ) * (|b| * ((a : ℝ) + |b|) ^ (2 : ℕ)) / (d0 : ℝ) ^ (6 : ℕ) by ring]
    have hrem_tot : (l1 : ℝ) * (15000 * (m : ℝ) * |(a : ℝ)| * |b2| * (|(a : ℝ)| + |b2|) ^ (2 : ℕ) / (d0 : ℝ) ^ (6 : ℕ)) +
        (l2 : ℝ) * (15000 * (m : ℝ) * |(a : ℝ)| * |b1| * (|(a : ℝ)| + |b1|) ^ (2 : ℕ) / (d0 : ℝ) ^ (6 : ℕ)) ≤
        (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
      have h1 := hrem_one b2 hb2_abs
      have h2 := hrem_one b1 hb1_abs
      have hsum : ((l1 : ℝ) + (l2 : ℝ)) * ((10 : ℝ) ^ (11 : ℕ) * (Δ * U ^ (15 : ℕ) / (H * Ω ^ (8 : ℕ)))) ≤
          (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
        have hl12_s : (l1 : ℝ) + (l2 : ℝ) ≤ 10 * U ^ (5 : ℕ) := by linarith
        have hrew : 10 * U ^ (5 : ℕ) * ((10 : ℝ) ^ (11 : ℕ) * (Δ * U ^ (15 : ℕ) / (H * Ω ^ (8 : ℕ)))) =
            (U ^ (5 : ℕ) / Ω ^ (3 : ℕ) * (Δ ^ (2 : ℕ) / H)) * ((10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))) := by
          field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
        have hfac : U ^ (5 : ℕ) / Ω ^ (3 : ℕ) * (Δ ^ (2 : ℕ) / H) ≤ 1 := by
          have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
            have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
          have hU8 : U ^ (8 : ℕ) ≤ U ^ (150 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
          have hprod : U ^ (5 : ℕ) / Ω ^ (3 : ℕ) ≤ (10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ) := by
            rw [div_eq_mul_inv, ← one_div]
            have := mul_le_mul_of_nonneg_left hΩinv3 (pow_pos hU_pos 5).le
            have h1' := mul_le_mul (show (1 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) by norm_num) hU8 (by positivity) (by positivity)
            linarith [show U ^ (5 : ℕ) * U ^ (3 : ℕ) = U ^ (8 : ℕ) by ring]
          have := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)
          linarith [hΔ2H_U]
        have := mul_le_mul_of_nonneg_right hl12_s (by positivity : 0 ≤ (10 : ℝ) ^ (11 : ℕ) * (Δ * U ^ (15 : ℕ) / (H * Ω ^ (8 : ℕ))))
        rw [hrew] at this
        exact this.trans ((mul_le_mul_of_nonneg_right hfac (by positivity)).trans (by rw [one_mul]))
      have ha1 := mul_le_mul_of_nonneg_left h1 hl1_rpos.le
      have ha2 := mul_le_mul_of_nonneg_left h2 hl2_rpos.le
      linarith
    have halg_b : |-12 * (m : ℝ) * (a : ℝ) * k * ((a : ℝ) + 2 * (l2 : ℝ) * b0 + v) / (d0 : ℝ) ^ (5 : ℕ)| ≤
        (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12),
        abs_of_pos hm_pos, abs_of_pos ha_rpos, abs_of_pos (pow_pos hd0_pos 5)]
      have hmid : |(a : ℝ) + 2 * (l2 : ℝ) * b0 + v| ≤ 350 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
        have ht1 := abs_add_le ((a : ℝ) + 2 * (l2 : ℝ) * b0) v
        have ht2 := abs_add_le (a : ℝ) (2 * (l2 : ℝ) * b0)
        rw [abs_of_pos ha_rpos, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hl2_rpos] at ht2
        have h2lb : 2 * (l2 : ℝ) * |b0| ≤ 310 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
          have := mul_le_mul hl2_hi hb0_abs (abs_nonneg b0) (by positivity)
          have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
          linarith [show 2 * (5 * U ^ (5 : ℕ) * (31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))) = 310 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) by ring]
        have hv_b : |v| ≤ 31 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by
          have hU5 : (1 : ℝ) ≤ U ^ (5 : ℕ) := one_le_pow₀ hU_ge1
          have := mul_le_mul_of_nonneg_left hU5 (by positivity : 0 ≤ 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))
          linarith [hv_le_b0.trans hb0_abs, show 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) * U ^ (5 : ℕ) = 31 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) by ring]
        have hnn : 0 ≤ U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) := by positivity
        linarith [show U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) + 310 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) +
          31 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 342 * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) by ring,
          show 350 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 350 * (U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) by ring]
      have hd05 : (D : ℝ) ^ (5 : ℕ) ≤ (d0 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 5
      have hprod := mul_le_mul hk_ub hmid (abs_nonneg _) (by positivity)
      have hdiv := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 12 * (m : ℝ) * (a : ℝ))) (pow_pos hd0_pos 5).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 5) hd05)
      have hrew : 12 * (m : ℝ) * (a : ℝ) * (610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) * (350 * U ^ (5 : ℕ) * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ))) / (D : ℝ) ^ (5 : ℕ) =
          (12 * 610000 * 350) * (U ^ (10 : ℕ) / (Δ * Ω ^ (5 : ℕ))) := by
        rw [hm_eq, ha_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
      rw [hrew] at hdiv
      have hU10 : U ^ (10 : ℕ) ≤ U ^ (15 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hconst : (12 * 610000 * 350 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) := by norm_num
      have h2 := div_le_div_of_nonneg_right (mul_le_mul hconst hU10 (by positivity) (by positivity)) (by positivity : 0 ≤ Δ * Ω ^ (5 : ℕ))
      linarith [show 12 * (m : ℝ) * (a : ℝ) * |k| * |(a : ℝ) + 2 * (l2 : ℝ) * b0 + v| / (d0 : ℝ) ^ (5 : ℕ) =
        12 * (m : ℝ) * (a : ℝ) * (|k| * |(a : ℝ) + 2 * (l2 : ℝ) * b0 + v|) / (d0 : ℝ) ^ (5 : ℕ) by ring,
        show (12 * 610000 * 350) * (U ^ (10 : ℕ) / (Δ * Ω ^ (5 : ℕ))) = (12 * 610000 * 350) * U ^ (10 : ℕ) / (Δ * Ω ^ (5 : ℕ)) by ring]
    set R1' := (((m : ℝ) / (d0 : ℝ) ^ 2 - (m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ 2) -
        ((m : ℝ) / ((d0 : ℝ) + b1) ^ 2 - (m : ℝ) / ((d0 : ℝ) + (a : ℝ) + b1) ^ 2)) -
      (6 * (m : ℝ) * (a : ℝ) * b1 / (d0 : ℝ) ^ 4 - 12 * (m : ℝ) * (a : ℝ) * b1 * ((a : ℝ) + b1) / (d0 : ℝ) ^ 5)
    set R2' := (((m : ℝ) / (d0 : ℝ) ^ 2 - (m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ 2) -
        ((m : ℝ) / ((d0 : ℝ) + b2) ^ 2 - (m : ℝ) / ((d0 : ℝ) + (a : ℝ) + b2) ^ 2)) -
      (6 * (m : ℝ) * (a : ℝ) * b2 / (d0 : ℝ) ^ 4 - 12 * (m : ℝ) * (a : ℝ) * b2 * ((a : ℝ) + b2) / (d0 : ℝ) ^ 5)
    have hQ_decomp : Qoppa - Qmain = (l1 : ℝ) * R2' - (l2 : ℝ) * R1' +
        (-12 * (m : ℝ) * (a : ℝ) * k * ((a : ℝ) + 2 * (l2 : ℝ) * b0 + v) / (d0 : ℝ) ^ (5 : ℕ)) := by
      rw [← hQ_alg]; dsimp only [Qoppa, R1', R2']; ring
    rw [hQ_decomp]
    have ht1 := abs_add_le ((l1 : ℝ) * R2' - (l2 : ℝ) * R1') (-12 * (m : ℝ) * (a : ℝ) * k * ((a : ℝ) + 2 * (l2 : ℝ) * b0 + v) / (d0 : ℝ) ^ (5 : ℕ))
    have ht2 := abs_sub ((l1 : ℝ) * R2') ((l2 : ℝ) * R1')
    rw [abs_mul, abs_of_pos hl1_rpos, abs_mul, abs_of_pos hl2_rpos] at ht2
    have hm1 := mul_le_mul_of_nonneg_left hrem2 hl1_rpos.le
    have hm2 := mul_le_mul_of_nonneg_left hrem1 hl2_rpos.le
    linarith [show (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) + (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) =
      2 * (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) by ring]
  -- Term 3: |Qmain - ((6*k/a^2)*r - c3*r^(-5/4))| <= 3 * 10^12 * U^15 / (Δ * Ω^5)
  have hphi_id1 : 6 * (m : ℝ) * (a : ℝ) * k / u0 ^ (4 : ℕ) = (6 * k / (a : ℝ) ^ (2 : ℕ)) * (r : ℝ) := by
    rw [hu0_pow4]; field_simp [hm_pos.ne', ha_rpos.ne', hr_pos.ne']; try ring
  have hphi_id2 : 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0_mod ^ (2 : ℕ) / u0 ^ (5 : ℕ) =
      c3 * (r : ℝ) ^ (-(5 : ℝ) / 4) := by
    rw [hb0_mod_def]; dsimp only [c3]
    have hu04' : u0 ^ (4 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ) := hu0_pow4
    have hpow : (r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ) = (r : ℝ) ^ (-(5 : ℝ) / 4) := by
      rw [show (r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ) = (r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hr_pos]; norm_num
    have hrew : 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * (-(1 : ℝ) / 4 * u0 / (r : ℝ)) ^ (2 : ℕ) / u0 ^ (5 : ℕ) =
        (3 : ℝ) / 4 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * ((m : ℝ) * (a : ℝ) / u0 ^ (4 : ℕ)) * (u0 / (r : ℝ) ^ (2 : ℕ)) := by
      field_simp [hu0_pos.ne', hr_pos.ne']; try ring
    rw [hrew, hu04', hu0_eq]
    have hstep : (m : ℝ) * (a : ℝ) / ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) = (r : ℝ) / (a : ℝ) ^ (2 : ℕ) := by
      field_simp [hm_pos.ne', ha_rpos.ne', hr_pos.ne']; try ring
    rw [hstep]
    have hstep2 : (r : ℝ) / (a : ℝ) ^ (2 : ℕ) * (Cma * (r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ) ^ (2 : ℕ)) =
        (Cma / (a : ℝ) ^ (2 : ℕ)) * ((r : ℝ) ^ (-(1 : ℝ) / 4) / (r : ℝ)) := by
      field_simp [ha_rpos.ne', hr_pos.ne']; try ring
    rw [mul_assoc, hstep2, hpow]; ring
  -- Clean bound: |d0 - u0| <= 30001 * Δ * U^4 / Ω^3
  have hd0_u0_clean : |(d0 : ℝ) - u0| ≤ 30001 * U ^ (4 : ℕ) * Δ / Ω ^ (3 : ℕ) := by
    have htri := abs_sub ((d0 : ℝ) + (a : ℝ) / 2 - u0) ((a : ℝ) / 2)
    rw [show (d0 : ℝ) + (a : ℝ) / 2 - u0 - (a : ℝ) / 2 = (d0 : ℝ) - u0 by ring, abs_of_pos (by positivity : 0 < (a : ℝ) / 2)] at htri
    have ha_le2 : (a : ℝ) / 2 ≤ U ^ (4 : ℕ) * Δ / Ω ^ (3 : ℕ) := by
      rw [ha_eq, div_le_div_iff₀ (by norm_num) (pow_pos hΩ_pos 3)]
      have hΩ4 : Ω ^ (4 : ℕ) ≤ U ^ (4 : ℕ) := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 4
      have := mul_le_mul_of_nonneg_right hΩ4 hΔ_pos.le
      have hpos : 0 ≤ U ^ (4 : ℕ) * Δ := by positivity
      linarith [show Δ * Ω * Ω ^ (3 : ℕ) = Ω ^ (4 : ℕ) * Δ by ring]
    have h1 : 30000 * Δ / Ω ^ (3 : ℕ) ≤ 30000 * U ^ (4 : ℕ) * Δ / Ω ^ (3 : ℕ) := by
      have hU4 : (1 : ℝ) ≤ U ^ (4 : ℕ) := one_le_pow₀ hU_ge1
      have := mul_le_mul_of_nonneg_left hU4 (by positivity : 0 ≤ 30000 * Δ / Ω ^ (3 : ℕ))
      linarith [show 30000 * Δ / Ω ^ (3 : ℕ) * U ^ (4 : ℕ) = 30000 * U ^ (4 : ℕ) * Δ / Ω ^ (3 : ℕ) by ring]
    linarith [show 30000 * U ^ (4 : ℕ) * Δ / Ω ^ (3 : ℕ) + U ^ (4 : ℕ) * Δ / Ω ^ (3 : ℕ) = 30001 * U ^ (4 : ℕ) * Δ / Ω ^ (3 : ℕ) by ring]
  have hT3a : |6 * (m : ℝ) * (a : ℝ) * k / (d0 : ℝ) ^ (4 : ℕ) - 6 * (m : ℝ) * (a : ℝ) * k / u0 ^ (4 : ℕ)| ≤
      (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
    have hrew : 6 * (m : ℝ) * (a : ℝ) * k / (d0 : ℝ) ^ (4 : ℕ) - 6 * (m : ℝ) * (a : ℝ) * k / u0 ^ (4 : ℕ) =
        6 * (m : ℝ) * (a : ℝ) * k * ((u0 - (d0 : ℝ)) * (u0 ^ 3 + u0 ^ 2 * (d0 : ℝ) + u0 * (d0 : ℝ) ^ 2 + (d0 : ℝ) ^ 3) / ((d0 : ℝ) ^ 4 * u0 ^ 4)) := by
      field_simp [hd0_pos.ne', hu0_pos.ne']; try ring
    rw [hrew,
      abs_mul (6 * (m : ℝ) * (a : ℝ) * k),
      abs_mul (6 * (m : ℝ) * (a : ℝ)) k,
      abs_of_pos (by positivity : 0 < 6 * (m : ℝ) * (a : ℝ)),
      abs_div,
      abs_mul (u0 - (d0 : ℝ)),
      abs_sub_comm,
      abs_of_pos (by positivity : 0 < u0 ^ 3 + u0 ^ 2 * (d0 : ℝ) + u0 * (d0 : ℝ) ^ 2 + (d0 : ℝ) ^ 3),
      abs_of_pos (by positivity : 0 < (d0 : ℝ) ^ 4 * u0 ^ 4)]
    have hpoly : u0 ^ 3 + u0 ^ 2 * (d0 : ℝ) + u0 * (d0 : ℝ) ^ 2 + (d0 : ℝ) ^ 3 ≤ 108 * (D : ℝ) ^ 3 := by
      have h1 : u0 ^ 3 ≤ 27 * (D : ℝ) ^ 3 := by have := pow_le_pow_left₀ hu0_pos.le hu0_hi 3; linarith [show (3 * (D : ℝ)) ^ 3 = 27 * (D : ℝ) ^ 3 by ring]
      have h2 : u0 ^ 2 * (d0 : ℝ) ≤ 27 * (D : ℝ) ^ 3 := by
        have := mul_le_mul (pow_le_pow_left₀ hu0_pos.le hu0_hi 2) (by linarith : (d0 : ℝ) ≤ 3 * (D : ℝ)) hd0_pos.le (by positivity)
        linarith [show (3 * (D : ℝ)) ^ 2 * (3 * (D : ℝ)) = 27 * (D : ℝ) ^ 3 by ring]
      have h3 : u0 * (d0 : ℝ) ^ 2 ≤ 27 * (D : ℝ) ^ 3 := by
        have := mul_le_mul hu0_hi (pow_le_pow_left₀ hd0_pos.le (by linarith : (d0 : ℝ) ≤ 3 * (D : ℝ)) 2) (by positivity) (by positivity)
        linarith [show 3 * (D : ℝ) * (3 * (D : ℝ)) ^ 2 = 27 * (D : ℝ) ^ 3 by ring]
      have h4 : (d0 : ℝ) ^ 3 ≤ 27 * (D : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ hd0_pos.le (by linarith : (d0 : ℝ) ≤ 3 * (D : ℝ)) 3; linarith [show (3 * (D : ℝ)) ^ 3 = 27 * (D : ℝ) ^ 3 by ring]
      linarith
    have hden : (D : ℝ) ^ 8 / 16 ≤ (d0 : ℝ) ^ 4 * u0 ^ 4 := by
      have h1 : (D : ℝ) ^ 4 ≤ (d0 : ℝ) ^ 4 := pow_le_pow_left₀ hD_rpos.le hd0_ge 4
      have h2 : (D : ℝ) ^ 4 / 16 ≤ u0 ^ 4 := by
        have := pow_le_pow_left₀ (by positivity) hu0_lo 4; linarith [show ((D : ℝ) / 2) ^ 4 = (D : ℝ) ^ 4 / 16 by ring]
      have := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith [show (D : ℝ) ^ 4 * ((D : ℝ) ^ 4 / 16) = (D : ℝ) ^ 8 / 16 by ring]
    have hdiv := (div_le_div_of_nonneg_right (mul_le_mul hd0_u0_clean hpoly (by positivity) (by positivity)) (by positivity : 0 ≤ (d0 : ℝ) ^ 4 * u0 ^ 4)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hk_ub (by positivity : 0 ≤ 6 * (m : ℝ) * (a : ℝ))) hdiv (by positivity) (by positivity)
    have hrew2 : 6 * (m : ℝ) * (a : ℝ) * (610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ))) *
          (30001 * U ^ (4 : ℕ) * Δ / Ω ^ (3 : ℕ) * (108 * (D : ℝ) ^ 3) / ((D : ℝ) ^ 8 / 16)) =
        (6 * 610000 * 30001 * 108 * 16 / (Δ * U ^ (6 : ℕ))) * (U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))) := by
      rw [hm_eq, ha_eq, hD_eq, mul_pow, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hU_pos.ne']; try ring
    rw [hrew2] at hmul
    have hfac : 6 * 610000 * 30001 * 108 * 16 / (Δ * U ^ (6 : ℕ)) ≤ (10 : ℝ) ^ (12 : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ U ^ (6 : ℕ) := one_le_pow₀ hU_ge1
      have hΔ_lo : (6 * 610000 * 30001 * 108 * 16 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) * Δ := by
        have h38 : (6 * 610000 * 30001 * 108 * 16 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) := by norm_num
        have hU300 : (1 : ℝ) ≤ U ^ (300 : ℕ) := one_le_pow₀ hU_ge1
        have hΔ38 : (10 : ℝ) ^ (38 : ℕ) ≤ Δ := by
          have := mul_le_mul_of_nonneg_left hU300 (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ))
          linarith [hΔ_big]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) by norm_num) hΔ_pos.le
        linarith
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (10 : ℝ) ^ (12 : ℕ) * Δ)
      linarith [show (10 : ℝ) ^ (12 : ℕ) * (Δ * U ^ (6 : ℕ)) = (10 : ℝ) ^ (12 : ℕ) * Δ * U ^ (6 : ℕ) by ring]
    have := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)))
    linarith [show (10 : ℝ) ^ (12 : ℕ) * (U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))) = (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) by ring]
  have hT3b : |12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ) -
        12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0_mod ^ (2 : ℕ) / u0 ^ (5 : ℕ)| ≤
      2 * (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
    have hrew : 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ) -
        12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0_mod ^ (2 : ℕ) / u0 ^ (5 : ℕ) =
        12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) *
          ((b0 - b0_mod) * (b0 + b0_mod) / (d0 : ℝ) ^ (5 : ℕ)) +
        12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0_mod ^ (2 : ℕ) *
          (1 / (d0 : ℝ) ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ)) := by
      field_simp [hd0_pos.ne', hu0_pos.ne']; try ring
    rw [hrew]
    -- Part 1: b0^2 - b0_mod^2
    have hp1 : |12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) *
          ((b0 - b0_mod) * (b0 + b0_mod) / (d0 : ℝ) ^ (5 : ℕ))| ≤
        (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
      rw [abs_mul (12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ)),
        abs_of_pos (by positivity : 0 < 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ)),
        abs_div, abs_mul (b0 - b0_mod), abs_of_pos (pow_pos hd0_pos 5)]
      have hsum_b : |b0 + b0_mod| ≤ 61 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) :=
        (abs_add_le b0 b0_mod).trans (by linarith [show 31 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) + 30 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) = 61 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ) by ring])
      have hd05 : (D : ℝ) ^ (5 : ℕ) ≤ (d0 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd0_ge 5
      have hprod := mul_le_mul hb0_err hsum_b (abs_nonneg _) (by positivity)
      have hdiv := (div_le_div_of_nonneg_right hprod (pow_pos hd0_pos 5).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hD_rpos 5) hd05)
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ))
      have hrew2 : 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) *
            (61000 * Δ / ((l1 : ℝ) * Ω ^ (3 : ℕ)) * (61 * Δ ^ (2 : ℕ) / Ω ^ (3 : ℕ)) / (D : ℝ) ^ (5 : ℕ)) =
          (12 * 61000 * 61) * ((l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) / (Δ * Ω ^ (5 : ℕ)) := by
        rw [hm_eq, ha_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hl1_rpos.ne']; try ring
      rw [hrew2] at hmul
      have hl_sq : (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 25 * U ^ (15 : ℕ) := by
        have h1 := mul_le_mul hl2_hi hl21_le hl21_pos.le (by positivity)
        have hU10 : U ^ (10 : ℕ) ≤ U ^ (15 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        linarith [show 5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ)) = 25 * U ^ (10 : ℕ) by ring]
      have hconst : (12 * 61000 * 61 * 25 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) := by norm_num
      have h2 : (12 * 61000 * 61) * ((l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) ≤ (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) := by
        have := mul_le_mul_of_nonneg_left hl_sq (by norm_num : (0 : ℝ) ≤ 12 * 61000 * 61)
        have := mul_le_mul_of_nonneg_right hconst (pow_pos hU_pos 15).le
        linarith
      exact hmul.trans (div_le_div_of_nonneg_right h2 (by positivity))
    -- Part 2: 1/d0^5 - 1/u0^5
    have hp2 : |12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0_mod ^ (2 : ℕ) *
          (1 / (d0 : ℝ) ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ))| ≤
        (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
      have hinv5 : |1 / (d0 : ℝ) ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ)| ≤
          4 * (10 : ℝ) ^ (8 : ℕ) * U ^ (4 : ℕ) * Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ)) := by
        have hid : 1 / (d0 : ℝ) ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ) =
            (u0 - (d0 : ℝ)) * (u0 ^ 4 + u0 ^ 3 * (d0 : ℝ) + u0 ^ 2 * (d0 : ℝ) ^ 2 + u0 * (d0 : ℝ) ^ 3 + (d0 : ℝ) ^ 4) / ((d0 : ℝ) ^ 5 * u0 ^ 5) := by
          field_simp [hd0_pos.ne', hu0_pos.ne']; try ring
        rw [hid, abs_div, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < u0 ^ 4 + u0 ^ 3 * (d0 : ℝ) + u0 ^ 2 * (d0 : ℝ) ^ 2 + u0 * (d0 : ℝ) ^ 3 + (d0 : ℝ) ^ 4),
          abs_of_pos (by positivity : 0 < (d0 : ℝ) ^ 5 * u0 ^ 5)]
        have hpoly : u0 ^ 4 + u0 ^ 3 * (d0 : ℝ) + u0 ^ 2 * (d0 : ℝ) ^ 2 + u0 * (d0 : ℝ) ^ 3 + (d0 : ℝ) ^ 4 ≤ 405 * (D : ℝ) ^ 4 := by
          have hd03 : (d0 : ℝ) ≤ 3 * (D : ℝ) := by linarith
          have h1 : u0 ^ 4 ≤ 81 * (D : ℝ) ^ 4 := by have := pow_le_pow_left₀ hu0_pos.le hu0_hi 4; linarith [show (3 * (D : ℝ)) ^ 4 = 81 * (D : ℝ) ^ 4 by ring]
          have h2 : u0 ^ 3 * (d0 : ℝ) ≤ 81 * (D : ℝ) ^ 4 := by
            have := mul_le_mul (pow_le_pow_left₀ hu0_pos.le hu0_hi 3) hd03 hd0_pos.le (by positivity)
            linarith [show (3 * (D : ℝ)) ^ 3 * (3 * (D : ℝ)) = 81 * (D : ℝ) ^ 4 by ring]
          have h3 : u0 ^ 2 * (d0 : ℝ) ^ 2 ≤ 81 * (D : ℝ) ^ 4 := by
            have := mul_le_mul (pow_le_pow_left₀ hu0_pos.le hu0_hi 2) (pow_le_pow_left₀ hd0_pos.le hd03 2) (by positivity) (by positivity)
            linarith [show (3 * (D : ℝ)) ^ 2 * (3 * (D : ℝ)) ^ 2 = 81 * (D : ℝ) ^ 4 by ring]
          have h4 : u0 * (d0 : ℝ) ^ 3 ≤ 81 * (D : ℝ) ^ 4 := by
            have := mul_le_mul hu0_hi (pow_le_pow_left₀ hd0_pos.le hd03 3) (by positivity) (by positivity)
            linarith [show 3 * (D : ℝ) * (3 * (D : ℝ)) ^ 3 = 81 * (D : ℝ) ^ 4 by ring]
          have h5 : (d0 : ℝ) ^ 4 ≤ 81 * (D : ℝ) ^ 4 := by have := pow_le_pow_left₀ hd0_pos.le hd03 4; linarith [show (3 * (D : ℝ)) ^ 4 = 81 * (D : ℝ) ^ 4 by ring]
          linarith
        have hden : (D : ℝ) ^ 10 / 32 ≤ (d0 : ℝ) ^ 5 * u0 ^ 5 := by
          have h1 : (D : ℝ) ^ 5 ≤ (d0 : ℝ) ^ 5 := pow_le_pow_left₀ hD_rpos.le hd0_ge 5
          have h2 : (D : ℝ) ^ 5 / 32 ≤ u0 ^ 5 := by
            have := pow_le_pow_left₀ (by positivity) hu0_lo 5; linarith [show ((D : ℝ) / 2) ^ 5 = (D : ℝ) ^ 5 / 32 by ring]
          have := mul_le_mul h1 h2 (by positivity) (by positivity)
          linarith [show (D : ℝ) ^ 5 * ((D : ℝ) ^ 5 / 32) = (D : ℝ) ^ 10 / 32 by ring]
        have hdiv := (div_le_div_of_nonneg_right (mul_le_mul hd0_u0_clean hpoly (by positivity) (by positivity)) (by positivity : 0 ≤ (d0 : ℝ) ^ 5 * u0 ^ 5)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        have hrew2 : 30001 * U ^ (4 : ℕ) * Δ / Ω ^ (3 : ℕ) * (405 * (D : ℝ) ^ 4) / ((D : ℝ) ^ 10 / 32) =
            (30001 * 405 * 32) * (U ^ (4 : ℕ) * Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ))) := by
          field_simp [hD_rpos.ne', hΩ_pos.ne']; try ring
        rw [hrew2] at hdiv
        have hconst : (30001 * 405 * 32 : ℝ) ≤ 4 * (10 : ℝ) ^ (8 : ℕ) := by norm_num
        have := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ U ^ (4 : ℕ) * Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ)))
        linarith [show 4 * (10 : ℝ) ^ (8 : ℕ) * (U ^ (4 : ℕ) * Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ))) =
          4 * (10 : ℝ) ^ (8 : ℕ) * U ^ (4 : ℕ) * Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ)) by ring]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0_mod ^ (2 : ℕ))]
      have hb0m2 : b0_mod ^ (2 : ℕ) ≤ 900 * (Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ)) := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg b0_mod) hb0_mod_abs 2
        rw [div_pow, mul_pow] at this
        linarith [show (30 : ℝ) ^ (2 : ℕ) * (Δ ^ (2 : ℕ)) ^ (2 : ℕ) / (Ω ^ (3 : ℕ)) ^ (2 : ℕ) = 900 * (Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ)) by ring]
      have hl3 : (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 125 * U ^ (15 : ℕ) := by
        have hl1_hi : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := hl1_le_l2.trans hl2_hi
        have ha1 := mul_le_mul hl1_hi hl2_hi hl2_rpos.le (by positivity)
        have ha2 := mul_le_mul ha1 hl21_le hl21_pos.le (by positivity)
        linarith [show 5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ)) * (5 * U ^ (5 : ℕ)) = 125 * U ^ (15 : ℕ) by ring]
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl3 (by norm_num : (0 : ℝ) ≤ 12)) (by positivity : 0 ≤ (m : ℝ) * (a : ℝ))) hb0m2 (sq_nonneg _) (by positivity)) hinv5 (abs_nonneg _) (by positivity)
      have hrew2 : 12 * (125 * U ^ (15 : ℕ)) * ((m : ℝ) * (a : ℝ)) * (900 * (Δ ^ (4 : ℕ) / Ω ^ (6 : ℕ))) *
            (4 * (10 : ℝ) ^ (8 : ℕ) * U ^ (4 : ℕ) * Δ / ((D : ℝ) ^ (6 : ℕ) * Ω ^ (3 : ℕ))) =
          (12 * 125 * 900 * 4 * (10 : ℝ) ^ (8 : ℕ) * U ^ (4 : ℕ) / (H * Ω ^ (3 : ℕ)) * Δ) * (U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))) := by
        rw [hm_eq, ha_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
      rw [hrew2] at h1
      have hfac : 12 * 125 * 900 * 4 * (10 : ℝ) ^ (8 : ℕ) * U ^ (4 : ℕ) / (H * Ω ^ (3 : ℕ)) * Δ ≤ (10 : ℝ) ^ (12 : ℕ) := by
        have hΩinv3 : 1 / Ω ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := by
          have := pow_le_pow_left₀ (by positivity) hΩ_inv 3; rwa [div_pow, one_pow] at this
        have hrew3 : 12 * 125 * 900 * 4 * (10 : ℝ) ^ (8 : ℕ) * U ^ (4 : ℕ) / (H * Ω ^ (3 : ℕ)) * Δ =
            (12 * 125 * 900 * 4 * (10 : ℝ) ^ (8 : ℕ)) * (U ^ (4 : ℕ) * (1 / Ω ^ (3 : ℕ))) * (Δ / H) := by
          field_simp [hH_pos.ne', hΩ_pos.ne']; try ring
        rw [hrew3]
        have hΔ_le : Δ / H ≤ Δ ^ (2 : ℕ) / H := div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left hΔ_ge1 hΔ_pos.le; linarith [sq Δ]) hH_pos.le
        have hU7 : U ^ (7 : ℕ) ≤ U ^ (150 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
        have hprod : U ^ (4 : ℕ) * (1 / Ω ^ (3 : ℕ)) ≤ U ^ (150 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hΩinv3 (pow_pos hU_pos 4).le
          linarith [show U ^ (4 : ℕ) * U ^ (3 : ℕ) = U ^ (7 : ℕ) by ring]
        have hconst : (12 * 125 * 900 * 4 * (10 : ℝ) ^ (8 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) * (10 : ℝ) ^ (20 : ℕ) := by norm_num
        have hstep1 := mul_le_mul hconst hprod (by positivity) (by positivity)
        have hstep2 := mul_le_mul hstep1 hΔ_le (by positivity) (by positivity)
        linarith [show (10 : ℝ) ^ (12 : ℕ) * (10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ) * (Δ ^ (2 : ℕ) / H) =
          (10 : ℝ) ^ (12 : ℕ) * (Δ ^ (2 : ℕ) / H * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ))) by ring,
          mul_le_mul_of_nonneg_left hΔ2H_U (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ))]
      have := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)))
      have hLHS_rew : 12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0_mod ^ (2 : ℕ) *
            |1 / (d0 : ℝ) ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ)| =
          12 * ((l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) * ((m : ℝ) * (a : ℝ)) * b0_mod ^ (2 : ℕ) *
            |1 / (d0 : ℝ) ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ)| := by ring
      linarith [show (10 : ℝ) ^ (12 : ℕ) * (U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))) = (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) by ring]
    have htri := abs_add_le (12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * ((b0 - b0_mod) * (b0 + b0_mod) / (d0 : ℝ) ^ (5 : ℕ)))
      (12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0_mod ^ (2 : ℕ) * (1 / (d0 : ℝ) ^ (5 : ℕ) - 1 / u0 ^ (5 : ℕ)))
    linarith [show (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) + (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) =
      2 * (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) by ring]
  -- Combine T1, T2, T3a, T3b
  have hQmain_phi : |Qmain - ((6 * k / (a : ℝ) ^ (2 : ℕ)) * (r : ℝ) - c3 * (r : ℝ) ^ (-(5 : ℝ) / 4))| ≤
      3 * (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
    rw [← hphi_id1, ← hphi_id2]
    dsimp only [Qmain]
    have hrew : (6 * (m : ℝ) * (a : ℝ) * k / (d0 : ℝ) ^ (4 : ℕ) -
          12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ)) -
        (6 * (m : ℝ) * (a : ℝ) * k / u0 ^ (4 : ℕ) -
          12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0_mod ^ (2 : ℕ) / u0 ^ (5 : ℕ)) =
        (6 * (m : ℝ) * (a : ℝ) * k / (d0 : ℝ) ^ (4 : ℕ) - 6 * (m : ℝ) * (a : ℝ) * k / u0 ^ (4 : ℕ)) -
        (12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0 ^ (2 : ℕ) / (d0 : ℝ) ^ (5 : ℕ) -
          12 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (m : ℝ) * (a : ℝ) * b0_mod ^ (2 : ℕ) / u0 ^ (5 : ℕ)) := by ring
    rw [hrew]
    exact (abs_sub _ _).trans (by linarith [show (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) +
      2 * (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) = 3 * (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) by ring])
  have htri1 := abs_add_le (((6 * k / (a : ℝ) ^ (2 : ℕ)) * (r : ℝ) - c3 * (r : ℝ) ^ (-(5 : ℝ) / 4)) - Qmain) (Qmain - Qoppa)
  have htri2 := abs_add_le (((6 * k / (a : ℝ) ^ (2 : ℕ)) * (r : ℝ) - c3 * (r : ℝ) ^ (-(5 : ℝ) / 4)) - Qoppa) (Qoppa - (fz : ℝ))
  rw [sub_add_sub_cancel] at htri1 htri2
  rw [abs_sub_comm] at hQmain_phi hT2
  dsimp only [δ]
  have hnn : 0 ≤ U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by positivity
  linarith [show (10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) = (10 : ℝ) ^ (13 : ℕ) * (U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))) by ring,
    show (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) = (10 : ℝ) ^ (12 : ℕ) * (U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))) by ring,
    show 2 * (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) = 2 * (10 : ℝ) ^ (12 : ℕ) * (U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))) by ring,
    show 3 * (10 : ℝ) ^ (12 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) = 3 * (10 : ℝ) ^ (12 : ℕ) * (U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))) by ring]

-- Fiber bound for a fixed `(s, k)` via `crude_frac_bound` on `phi_k(r)`.
set_option maxHeartbeats 1200000 in
private lemma phi_fiber_bound {m D a l1 l2 : ℕ} {H U Δ Ω R0 Cma : ℝ} {k : ℤ} {Fib : Finset ℕ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hD_rpos : (0 : ℝ) < (D : ℝ)) (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hl1 : 1 ≤ l1) (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hH_pos : 0 < H) (hU_big : (10 : ℝ) ^ (15 : ℕ) ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hR0_pos : 0 < R0) (hCma_pos : 0 < Cma)
    (hΩ_inv : 1 / Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (hD_eq : (D : ℝ) = H * Δ) (ha_eq : (a : ℝ) = Δ * Ω)
    (hR0_def : R0 = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ))
    (hR0_eq : R0 = H * Ω ^ (3 : ℕ) / Δ)
    (hCma_def : Cma = ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4))
    (hΔ_big : (10 : ℝ) ^ (38 : ℕ) * U ^ (300 : ℕ) ≤ Δ)
    (hH_ge_Δ2 : Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ H)
    (hk_vcut : (l1 : ℝ) * (Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ)) < |(k : ℝ)|)
    (hk_s1 : (2 : ℝ) / 3 / (3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) / (a : ℝ) ^ (2 : ℕ)) ≤ ((k : ℝ) / (l1 : ℝ)) ^ (2 : ℕ))
    (hk_ub : |(k : ℝ)| ≤ 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)))
    (hFib : ∀ r ∈ Fib,
      R0 / 40 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R0 ∧
      ∃ f : ℤ, |(6 * (k : ℝ) / (a : ℝ) ^ (2 : ℕ)) * (r : ℝ) -
        ((3 : ℝ) / 4 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * Cma / (a : ℝ) ^ (2 : ℕ)) * (r : ℝ) ^ (-(5 : ℝ) / 4) - (f : ℝ)| ≤
        (10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))) :
    (Fib.card : ℝ) ≤ 3 * (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) := by
  have hU_ge1 : (1 : ℝ) ≤ U := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) by norm_num]
  have hU_pos : 0 < U := by linarith
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by
    linarith [one_le_pow₀ hU_ge1 (n := 300), show (1 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num]
  have hl21_pos : (0 : ℝ) < (l2 : ℝ) - (l1 : ℝ) := by
    have : (l1 : ℝ) < (l2 : ℝ) := by exact_mod_cast hl12
    linarith
  have hl21_le : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := by linarith
  have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := (by exact_mod_cast hl12.le : (l1 : ℝ) ≤ (l2 : ℝ)).trans hl2_hi
  set R1 : ℝ := R0 / 40
  set R2 : ℝ := 2 * R0
  set c3 : ℝ := (3 : ℝ) / 4 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * Cma / (a : ℝ) ^ (2 : ℕ)
  set δ : ℝ := (10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ))
  set α : ℝ := 6 * (k : ℝ) / (a : ℝ) ^ (2 : ℕ)
  set F : ℝ := 3 * |(k : ℝ)| / (a : ℝ) ^ (2 : ℕ)
  set V : ℝ := 18 * |(k : ℝ)| * R0 / (a : ℝ) ^ (2 : ℕ)
  have hk_pos : 0 < |(k : ℝ)| := lt_trans (by positivity) hk_vcut
  have hF_pos : 0 < F := by dsimp only [F]; positivity
  have hV_nn : 0 ≤ V := by dsimp only [V]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_half : δ < (1 : ℝ) / 2 := by
    dsimp only [δ]
    have hΩinv5 : 1 / Ω ^ (5 : ℕ) ≤ U ^ (5 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 5; rwa [div_pow, one_pow] at this
    have h1 : (10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) ≤ (10 : ℝ) ^ (13 : ℕ) * U ^ (20 : ℕ) / Δ := by
      rw [show (10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) = ((10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / Δ) * (1 / Ω ^ (5 : ℕ)) by ring]
      have := mul_le_mul_of_nonneg_left hΩinv5 (by positivity : 0 ≤ (10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / Δ)
      linarith [show (10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / Δ * U ^ (5 : ℕ) = (10 : ℝ) ^ (13 : ℕ) * U ^ (20 : ℕ) / Δ by ring]
    have hU20 : U ^ (20 : ℕ) ≤ U ^ (300 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have h2 : (10 : ℝ) ^ (13 : ℕ) * U ^ (20 : ℕ) / Δ < 1 / 2 := by
      rw [div_lt_iff₀ hΔ_pos]
      have := mul_le_mul (show (2 * (10 : ℝ) ^ (13 : ℕ)) < (10 : ℝ) ^ (38 : ℕ) by norm_num).le hU20 (by positivity) (by positivity)
      have hpos : 0 < U ^ (300 : ℕ) := pow_pos hU_pos 300
      have hlt' : 2 * (10 : ℝ) ^ (13 : ℕ) * U ^ (300 : ℕ) < (10 : ℝ) ^ (38 : ℕ) * U ^ (300 : ℕ) :=
        mul_lt_mul_of_pos_right (by norm_num) hpos
      linarith [hΔ_big]
    linarith
  let φ : ℝ → ℝ := fun t => α * t - c3 * t ^ (-(5 : ℝ) / 4)
  let φ' : ℝ → ℝ := fun t => α + (5 : ℝ) / 4 * c3 * t ^ (-(9 : ℝ) / 4)
  have hderiv : ∀ t ∈ Set.Icc R1 R2, HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by dsimp only [R1]; positivity) ht.1
    have h1 : HasDerivAt (fun x => α * x) α t := by simpa using (hasDerivAt_id t).const_mul α
    have h2 : HasDerivAt (fun x => c3 * x ^ (-(5 : ℝ) / 4)) (c3 * ((-(5 : ℝ) / 4) * t ^ (-(9 : ℝ) / 4))) t := by
      have hpow := Real.hasDerivAt_rpow_const (x := t) (p := -(5 : ℝ) / 4) (Or.inl ht_pos.ne')
      exact (hpow.const_mul c3).congr_deriv (by rw [show -(5 : ℝ) / 4 - 1 = -(9 : ℝ) / 4 by norm_num])
    exact (h1.sub h2).congr_deriv (by dsimp only [φ']; ring)
  -- Bound the nonlinear derivative term (5/4)*c3*t^(-9/4) <= F
  have hnl_le : ∀ t ∈ Set.Icc R1 R2, 0 ≤ (5 : ℝ) / 4 * c3 * t ^ (-(9 : ℝ) / 4) ∧
      (5 : ℝ) / 4 * c3 * t ^ (-(9 : ℝ) / 4) ≤ F := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by dsimp only [R1]; positivity) ht.1
    constructor
    · dsimp only [c3]; positivity
    · have hpow_le : t ^ (-(9 : ℝ) / 4) ≤ R1 ^ (-(9 : ℝ) / 4) := by
        rw [show -(9 : ℝ) / 4 = -((9 : ℝ) / 4) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_neg (by dsimp only [R1]; positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by dsimp only [R1]; positivity) _)
          (Real.rpow_le_rpow (by dsimp only [R1]; positivity) ht.1 (by norm_num))
      have hCma_R1 : Cma * R1 ^ (-(1 : ℝ) / 4) ≤ 3 * (D : ℝ) := by
        have h4 : (Cma * R1 ^ (-(1 : ℝ) / 4)) ^ (4 : ℕ) ≤ (3 * (D : ℝ)) ^ (4 : ℕ) := by
          rw [mul_pow, hCma_def,
            ← Real.rpow_natCast (((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)) 4,
            ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (R1 ^ (-(1 : ℝ) / 4)) 4,
            ← Real.rpow_mul (by dsimp only [R1]; positivity)]
          norm_num
          rw [Real.rpow_neg_one, ← div_eq_mul_inv]
          dsimp only [R1]
          have hma3 : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) = R0 * (D : ℝ) ^ (4 : ℕ) := by
            rw [hR0_def]; field_simp [hD_rpos.ne']
          rw [hma3]
          have hrew : R0 * (D : ℝ) ^ (4 : ℕ) / (R0 / 40) = 40 * (D : ℝ) ^ (4 : ℕ) := by field_simp [hR0_pos.ne']
          rw [hrew]; linarith [show (3 * (D : ℝ)) ^ (4 : ℕ) = 81 * (D : ℝ) ^ (4 : ℕ) by ring, pow_pos hD_rpos 4]
        by_contra hlt
        have := pow_lt_pow_left₀ (not_le.mp hlt) (by positivity) (by norm_num : 4 ≠ 0); linarith
      have hR1_pow : R1 ^ (-(9 : ℝ) / 4) = R1 ^ (-(1 : ℝ) / 4) / R1 ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast R1 2, ← Real.rpow_sub (by dsimp only [R1]; positivity)]; norm_num
      have h1 : (5 : ℝ) / 4 * c3 * t ^ (-(9 : ℝ) / 4) ≤ (5 : ℝ) / 4 * c3 * R1 ^ (-(9 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hpow_le (by dsimp only [c3]; positivity)
      have h2 : (5 : ℝ) / 4 * c3 * R1 ^ (-(9 : ℝ) / 4) ≤ 5000 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (D : ℝ) / ((a : ℝ) ^ (2 : ℕ) * R0 ^ (2 : ℕ)) := by
        dsimp only [c3]; rw [hR1_pow]
        have hrew : (5 : ℝ) / 4 * ((3 : ℝ) / 4 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * Cma / (a : ℝ) ^ (2 : ℕ)) * (R1 ^ (-(1 : ℝ) / 4) / R1 ^ (2 : ℕ)) =
            (15 / 16) * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (Cma * R1 ^ (-(1 : ℝ) / 4)) / ((a : ℝ) ^ (2 : ℕ) * R1 ^ (2 : ℕ)) := by ring
        rw [hrew]
        have hstep := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCma_R1 (by positivity : 0 ≤ (15 : ℝ) / 16 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)))) (by positivity : 0 ≤ (a : ℝ) ^ (2 : ℕ) * R1 ^ (2 : ℕ))
        have hrhs : (15 : ℝ) / 16 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (3 * (D : ℝ)) / ((a : ℝ) ^ (2 : ℕ) * R1 ^ (2 : ℕ)) =
            4500 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (D : ℝ) / ((a : ℝ) ^ (2 : ℕ) * R0 ^ (2 : ℕ)) := by
          dsimp only [R1]; field_simp [ha_rpos.ne', hR0_pos.ne']; try ring
        have hnn : 0 ≤ (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (D : ℝ) / ((a : ℝ) ^ (2 : ℕ) * R0 ^ (2 : ℕ)) := by positivity
        linarith [show 4500 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (D : ℝ) / ((a : ℝ) ^ (2 : ℕ) * R0 ^ (2 : ℕ)) =
          4500 * ((l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (D : ℝ) / ((a : ℝ) ^ (2 : ℕ) * R0 ^ (2 : ℕ))) by ring,
          show 5000 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (D : ℝ) / ((a : ℝ) ^ (2 : ℕ) * R0 ^ (2 : ℕ)) =
          5000 * ((l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (D : ℝ) / ((a : ℝ) ^ (2 : ℕ) * R0 ^ (2 : ℕ))) by ring]
      have h3 : 5000 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (D : ℝ) / ((a : ℝ) ^ (2 : ℕ) * R0 ^ (2 : ℕ)) ≤ F := by
        have hF_lo : 3 * (l1 : ℝ) * (Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ)) / (a : ℝ) ^ (2 : ℕ) ≤ F := by
          dsimp only [F]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        have hrew2 : 5000 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (D : ℝ) / ((a : ℝ) ^ (2 : ℕ) * R0 ^ (2 : ℕ)) =
            (5000 * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) / (3 * Ω ^ (6 : ℕ) * U ^ (28 : ℕ))) *
              (3 * (l1 : ℝ) * (Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ)) / (a : ℝ) ^ (2 : ℕ)) := by
          rw [hD_eq, hR0_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', ha_rpos.ne', hU_pos.ne']; try ring
        rw [hrew2]
        have hfac : 5000 * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) / (3 * Ω ^ (6 : ℕ) * U ^ (28 : ℕ)) ≤ 1 := by
          have hl_sq : (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 25 * U ^ (10 : ℕ) := by
            have := mul_le_mul hl2_hi hl21_le hl21_pos.le (by positivity)
            linarith [show 5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ)) = 25 * U ^ (10 : ℕ) by ring]
          have hΩinv6 : 1 / Ω ^ (6 : ℕ) ≤ U ^ (6 : ℕ) := by
            have := pow_le_pow_left₀ (by positivity) hΩ_inv 6; rwa [div_pow, one_pow] at this
          rw [div_le_one (by positivity)]
          have h1' : 5000 * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (1 / Ω ^ (6 : ℕ)) ≤ 125000 * U ^ (16 : ℕ) := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left hl_sq (by norm_num : (0 : ℝ) ≤ 5000)) hΩinv6 (by positivity) (by positivity)
            linarith [show 5000 * (25 * U ^ (10 : ℕ)) * U ^ (6 : ℕ) = 125000 * U ^ (16 : ℕ) by ring,
              show 5000 * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (1 / Ω ^ (6 : ℕ)) = 5000 * ((l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) * (1 / Ω ^ (6 : ℕ)) by ring]
          have hU12 : 125000 ≤ 3 * U ^ (12 : ℕ) := by
            have : U ≤ U ^ (12 : ℕ) := by have := pow_le_pow_right₀ hU_ge1 (show 1 ≤ 12 by omega); rwa [pow_one] at this
            norm_num at hU_big ⊢; linarith
          have h2' : 125000 * U ^ (16 : ℕ) ≤ 3 * U ^ (28 : ℕ) := by
            have := mul_le_mul_of_nonneg_right hU12 (pow_pos hU_pos 16).le
            linarith [show 3 * U ^ (12 : ℕ) * U ^ (16 : ℕ) = 3 * U ^ (28 : ℕ) by ring]
          have h3' := mul_le_mul_of_nonneg_left (h1'.trans h2') (pow_pos hΩ_pos 6).le
          have hrew3 : Ω ^ (6 : ℕ) * (5000 * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (1 / Ω ^ (6 : ℕ))) =
              5000 * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) := by field_simp [hΩ_pos.ne']
          linarith [show Ω ^ (6 : ℕ) * (3 * U ^ (28 : ℕ)) = 3 * Ω ^ (6 : ℕ) * U ^ (28 : ℕ) by ring]
        exact ((mul_le_mul_of_nonneg_right hfac (by positivity)).trans (by rw [one_mul])).trans hF_lo
      exact h1.trans (h2.trans h3)
  have hmono : (∀ t ∈ Set.Icc R1 R2, F ≤ φ' t) ∨ (∀ t ∈ Set.Icc R1 R2, φ' t ≤ -F) := by
    rcases le_or_gt (0 : ℝ) (k : ℝ) with hk_nn | hk_neg
    · left; intro t ht
      have hα : α = 2 * F := by
        dsimp only [α, F]; rw [abs_of_nonneg hk_nn]; ring
      dsimp only [φ']; linarith [(hnl_le t ht).1]
    · right; intro t ht
      have hα : α = -2 * F := by
        dsimp only [α, F]; rw [abs_of_neg hk_neg]; ring
      dsimp only [φ']; linarith [(hnl_le t ht).2]
  have hvar : |φ R2 - φ R1| ≤ V := by
    have hR12 : R1 < R2 := by dsimp only [R1, R2]; linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hR12
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
    have hdiff : φ R2 - φ R1 = φ' ξ * (R2 - R1) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hR12.ne')]
    rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < R2 - R1)]
    have hξ_Icc : ξ ∈ Set.Icc R1 R2 := ⟨hξ.1.le, hξ.2.le⟩
    have hderiv_le : |φ' ξ| ≤ 3 * F := by
      dsimp only [φ']
      have hα_abs : |α| = 2 * F := by
        dsimp only [α, F]; rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (pow_pos ha_rpos 2)]; ring
      have htri := abs_add_le α ((5 : ℝ) / 4 * c3 * ξ ^ (-(9 : ℝ) / 4))
      rw [abs_of_nonneg (hnl_le ξ hξ_Icc).1] at htri
      linarith [(hnl_le ξ hξ_Icc).2]
    have hRdiff : R2 - R1 ≤ 2 * R0 := by dsimp only [R1, R2]; linarith
    have := mul_le_mul hderiv_le hRdiff (by linarith) (by positivity)
    linarith [show 3 * F * (2 * R0) = V by dsimp only [F, V]; ring]
  have hcrude := crude_frac_bound hF_pos hV_nn hδ_pos hδ_half hderiv hmono hvar hFib
  -- Bound (V + 3) * (1 + 2*δ/F) = V + 3 + 2*δ*V/F + 6*δ/F <= 3 * 10^14 * H * U^17 / Δ^2
  have hHΔ2_lo : (10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ) ≤ H / Δ ^ (2 : ℕ) := by
    rw [le_div_iff₀ (pow_pos hΔ_pos 2)]; linarith [hH_ge_Δ2]
  have hΩinv2 : 1 / Ω ^ (2 : ℕ) ≤ U ^ (2 : ℕ) := by
    have := pow_le_pow_left₀ (by positivity) hΩ_inv 2; rwa [div_pow, one_pow] at this
  have hTerm1 : 2 * δ * V / F ≤ 1.2 * (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) := by
    have hrew : 2 * δ * V / F = 12 * (10 : ℝ) ^ (13 : ℕ) * (H * U ^ (15 : ℕ) / Δ ^ (2 : ℕ)) * (1 / Ω ^ (2 : ℕ)) := by
      dsimp only [δ, V, F]; rw [hR0_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', ha_rpos.ne', hk_pos.ne']; try ring
    rw [hrew]
    have := mul_le_mul_of_nonneg_left hΩinv2 (by positivity : 0 ≤ 12 * (10 : ℝ) ^ (13 : ℕ) * (H * U ^ (15 : ℕ) / Δ ^ (2 : ℕ)))
    norm_num at this ⊢
    linarith [show 12 * (10 : ℝ) ^ (13 : ℕ) * (H * U ^ (15 : ℕ) / Δ ^ (2 : ℕ)) * U ^ (2 : ℕ) =
      1.2 * (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) by ring]
  have hTerm2 : V ≤ 1.2 * (10 : ℝ) ^ (7 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) := by
    dsimp only [V]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_ub (by norm_num : (0 : ℝ) ≤ 18)) hR0_pos.le
    have h2 := div_le_div_of_nonneg_right h1 (pow_pos ha_rpos 2).le
    have hrew : 18 * (610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ))) * R0 / (a : ℝ) ^ (2 : ℕ) =
        (18 * 610000) * (H * U ^ (5 : ℕ) / Δ ^ (2 : ℕ)) * (1 / Ω ^ (2 : ℕ)) := by
      rw [hR0_eq, ha_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew] at h2
    have hU7 : U ^ (7 : ℕ) ≤ U ^ (17 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have h3 := mul_le_mul_of_nonneg_left hΩinv2 (by positivity : 0 ≤ (18 * 610000 : ℝ) * (H * U ^ (5 : ℕ) / Δ ^ (2 : ℕ)))
    have h4 := mul_le_mul_of_nonneg_left hU7 (by positivity : 0 ≤ (18 * 610000 : ℝ) * (H / Δ ^ (2 : ℕ)))
    have hconst : (18 * 610000 : ℝ) ≤ 1.2 * (10 : ℝ) ^ (7 : ℕ) := by norm_num
    have h5 := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ))
    linarith [show (18 * 610000 : ℝ) * (H * U ^ (5 : ℕ) / Δ ^ (2 : ℕ)) * U ^ (2 : ℕ) = (18 * 610000) * (H / Δ ^ (2 : ℕ)) * U ^ (7 : ℕ) by ring,
      show (18 * 610000 : ℝ) * (H / Δ ^ (2 : ℕ)) * U ^ (17 : ℕ) = (18 * 610000) * (H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ)) by ring,
      show 1.2 * (10 : ℝ) ^ (7 : ℕ) * (H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ)) = 1.2 * (10 : ℝ) ^ (7 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) by ring]
  have hTerm3 : 6 * δ / F ≤ (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) := by
    have hk_sq_lo : (a : ℝ) ^ (2 : ℕ) / (5 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) ≤ (k : ℝ) ^ (2 : ℕ) := by
      have hrew : (2 : ℝ) / 3 / (3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) / (a : ℝ) ^ (2 : ℕ)) =
          2 * (a : ℝ) ^ (2 : ℕ) / (9 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) := by
        field_simp [hl1_rpos.ne', hl2_rpos.ne', hl21_pos.ne', ha_rpos.ne']; try ring
      rw [hrew, div_pow] at hk_s1
      have h1 := mul_le_mul_of_nonneg_right hk_s1 (pow_pos hl1_rpos 2).le
      rw [div_mul_cancel₀ _ (pow_pos hl1_rpos 2).ne'] at h1
      have hrew2 : 2 * (a : ℝ) ^ (2 : ℕ) / (9 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) * (l1 : ℝ) ^ (2 : ℕ) =
          (2 / 9) * ((a : ℝ) ^ (2 : ℕ) / ((l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)))) := by
        field_simp [hl1_rpos.ne', hl2_rpos.ne', hl21_pos.ne']; try ring
      rw [hrew2] at h1
      have hnn : 0 ≤ (a : ℝ) ^ (2 : ℕ) / ((l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) := by positivity
      linarith [show (a : ℝ) ^ (2 : ℕ) / (5 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) =
        (1 / 5) * ((a : ℝ) ^ (2 : ℕ) / ((l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)))) by
        field_simp [hl1_rpos.ne', hl2_rpos.ne', hl21_pos.ne']; try ring]
    have h6dF_sq : (6 * δ / F) ^ (2 : ℕ) ≤ ((10 : ℝ) ^ (15 : ℕ) * U ^ (27 : ℕ)) ^ (2 : ℕ) := by
      have hk_ne : (k : ℝ) ≠ 0 := abs_pos.mp hk_pos
      have hrew : (6 * δ / F) ^ (2 : ℕ) = 4 * δ ^ (2 : ℕ) * (a : ℝ) ^ (4 : ℕ) / (k : ℝ) ^ (2 : ℕ) := by
        dsimp only [F]; rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
        field_simp [ha_rpos.ne', hk_ne]; try ring
      rw [hrew]
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * δ ^ (2 : ℕ) * (a : ℝ) ^ (4 : ℕ)) (by positivity) hk_sq_lo
      have hrew2 : 4 * δ ^ (2 : ℕ) * (a : ℝ) ^ (4 : ℕ) / ((a : ℝ) ^ (2 : ℕ) / (5 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)))) =
          20 * (10 : ℝ) ^ (26 : ℕ) * ((l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) * U ^ (30 : ℕ) * (1 / Ω ^ (8 : ℕ)) := by
        dsimp only [δ]; rw [ha_eq, mul_pow, div_pow, mul_pow, mul_pow]
        field_simp [hΔ_pos.ne', hΩ_pos.ne', ha_rpos.ne', hl1_rpos.ne', hl2_rpos.ne', hl21_pos.ne']; try ring
      rw [hrew2] at h1
      have hl3 : (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 125 * U ^ (15 : ℕ) := by
        have ha1 := mul_le_mul hl1_le hl2_hi hl2_rpos.le (by positivity)
        have ha2 := mul_le_mul ha1 hl21_le hl21_pos.le (by positivity)
        linarith [show 5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ)) * (5 * U ^ (5 : ℕ)) = 125 * U ^ (15 : ℕ) by ring]
      have hΩinv8 : 1 / Ω ^ (8 : ℕ) ≤ U ^ (8 : ℕ) := by
        have := pow_le_pow_left₀ (by positivity) hΩ_inv 8; rwa [div_pow, one_pow] at this
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl3 (by positivity : 0 ≤ 20 * (10 : ℝ) ^ (26 : ℕ))) (pow_pos hU_pos 30).le) hΩinv8 (by positivity) (by positivity)
      have hU53 : U ^ (53 : ℕ) ≤ U ^ (54 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hconst : (20 * (10 : ℝ) ^ (26 : ℕ) * 125 : ℝ) ≤ (10 : ℝ) ^ (30 : ℕ) := by norm_num
      have h3 := mul_le_mul hconst hU53 (by positivity) (by positivity)
      linarith [show 20 * (10 : ℝ) ^ (26 : ℕ) * (125 * U ^ (15 : ℕ)) * U ^ (30 : ℕ) * U ^ (8 : ℕ) =
          (20 * (10 : ℝ) ^ (26 : ℕ) * 125) * U ^ (53 : ℕ) by ring,
        show ((10 : ℝ) ^ (15 : ℕ) * U ^ (27 : ℕ)) ^ (2 : ℕ) = (10 : ℝ) ^ (30 : ℕ) * U ^ (54 : ℕ) by ring]
    have h6dF_le : 6 * δ / F ≤ (10 : ℝ) ^ (15 : ℕ) * U ^ (27 : ℕ) := by
      by_contra hlt
      have := pow_lt_pow_left₀ (not_le.mp hlt) (by positivity) (by norm_num : 2 ≠ 0); linarith
    have hU27_le : (10 : ℝ) ^ (15 : ℕ) * U ^ (27 : ℕ) ≤ (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) := by
      have hU10 : U ^ (10 : ℕ) ≤ U ^ (150 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have h1 : 10 * U ^ (10 : ℕ) ≤ H / Δ ^ (2 : ℕ) := by
        have := mul_le_mul (show (10 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) by norm_num) hU10 (by positivity) (by positivity)
        linarith [hHΔ2_lo]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (10 : ℝ) ^ (14 : ℕ) * U ^ (17 : ℕ))
      linarith [show (10 : ℝ) ^ (14 : ℕ) * U ^ (17 : ℕ) * (10 * U ^ (10 : ℕ)) = (10 : ℝ) ^ (15 : ℕ) * U ^ (27 : ℕ) by ring,
        show (10 : ℝ) ^ (14 : ℕ) * U ^ (17 : ℕ) * (H / Δ ^ (2 : ℕ)) = (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) by ring]
    exact h6dF_le.trans hU27_le
  have hTerm4 : (3 : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) := by
    have h1 : (1 : ℝ) ≤ H / Δ ^ (2 : ℕ) := by
      have := one_le_pow₀ hU_ge1 (n := 150)
      linarith [hHΔ2_lo, show (1 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) by norm_num]
    have h2 : (1 : ℝ) ≤ U ^ (17 : ℕ) := one_le_pow₀ hU_ge1
    have h3 : (1 : ℝ) ≤ H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) := by
      rw [show H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) = (H / Δ ^ (2 : ℕ)) * U ^ (17 : ℕ) by ring]
      exact one_le_mul_of_one_le_of_one_le h1 h2
    have hstep := (by norm_num : (3 : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ)).trans (le_mul_of_one_le_right (by positivity) h3)
    linarith [show (10 : ℝ) ^ (13 : ℕ) * (H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ)) = (10 : ℝ) ^ (13 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) by ring]
  have hexpand : (V + 3) * (1 + 2 * δ / F) = V + 3 + 2 * δ * V / F + 6 * δ / F := by ring
  rw [hexpand] at hcrude
  have hnn : 0 ≤ H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) := by positivity
  linarith [show 1.2 * (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) = 1.2 * (10 : ℝ) ^ (14 : ℕ) * (H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ)) by ring,
    show 1.2 * (10 : ℝ) ^ (7 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) = 1.2 * (10 : ℝ) ^ (7 : ℕ) * (H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ)) by ring,
    show (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) = (10 : ℝ) ^ (14 : ℕ) * (H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ)) by ring,
    show (10 : ℝ) ^ (13 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) = (10 : ℝ) ^ (13 : ℕ) * (H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ)) by ring,
    show 3 * (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ) = 3 * (10 : ℝ) ^ (14 : ℕ) * (H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ)) by ring]

-- Square-difference count `N_s` for integers `k = l1 * v` at a fixed `s ∈ [1, 10^15 * U^33]`.
set_option maxHeartbeats 800000 in
private lemma Ns_card_bound {a l1 l2 s : ℕ} {H U Δ Ω : ℝ} {Ks : Finset ℤ}
    (ha_rpos : (0 : ℝ) < (a : ℝ))
    (hl1 : 1 ≤ l1) (hl1_rpos : (0 : ℝ) < (l1 : ℝ)) (hl2_rpos : (0 : ℝ) < (l2 : ℝ)) (hl12 : l1 < l2)
    (hs_ge1 : 1 ≤ s) (hs_ub : (s : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) * U ^ (33 : ℕ))
    (hH_pos : 0 < H) (hU_big : (10 : ℝ) ^ (15 : ℕ) ≤ U) (hΔ_pos : 0 < Δ) (hΩ_pos : 0 < Ω)
    (hΩ_hi : Ω ≤ U) (hΩ_inv : 1 / Ω ≤ U) (hl2_hi : (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ))
    (ha_eq : (a : ℝ) = Δ * Ω)
    (hΔ2H_U : Δ ^ (2 : ℕ) / H * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ 1)
    (hΔ_big : (10 : ℝ) ^ (38 : ℕ) * U ^ (300 : ℕ) ≤ Δ)
    (_hH_ge_Δ2 : Δ ^ (2 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) ≤ H)
    (hKs : ∀ k ∈ Ks,
      let A0 : ℝ := 3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) / (a : ℝ) ^ (2 : ℕ)
      (2 : ℝ) / 3 * (s : ℝ) / A0 ≤ ((k : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) ∧
      |A0 * ((k : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) - (s : ℝ)| ≤
        40000 * U ^ (20 : ℕ) / Δ +
        2 * (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) +
        ((10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ)) * (2 * (s : ℝ)) +
        ((10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ))) * (2 * (s : ℝ)) +
        (24 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0) +
        (10 : ℝ) ^ (7 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * Real.sqrt ((s : ℝ) / A0)) :
    (Ks.card : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) * (U ^ (40 : ℕ) + Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ)) := by
  classical
  have hU_ge1 : (1 : ℝ) ≤ U := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) by norm_num]
  have hU_pos : 0 < U := by linarith
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by
    linarith [one_le_pow₀ hU_ge1 (n := 300), show (1 : ℝ) ≤ (10 : ℝ) ^ (38 : ℕ) by norm_num]
  have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_ge1
  have hs_ge1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge1
  have hl1_ge1 : (1 : ℝ) ≤ (l1 : ℝ) := by exact_mod_cast hl1
  have hl21_ge1 : (1 : ℝ) ≤ (l2 : ℝ) - (l1 : ℝ) := by
    have : ((l1 + 1 : ℕ) : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl12
    push_cast at this; linarith
  have hl21_pos : (0 : ℝ) < (l2 : ℝ) - (l1 : ℝ) := by linarith
  have hl2_ge2 : (2 : ℝ) ≤ (l2 : ℝ) := by linarith
  have hl1_le : (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := (by exact_mod_cast hl12.le : (l1 : ℝ) ≤ (l2 : ℝ)).trans hl2_hi
  have hl21_le : (l2 : ℝ) - (l1 : ℝ) ≤ 5 * U ^ (5 : ℕ) := by linarith
  set A0 : ℝ := 3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) / (a : ℝ) ^ (2 : ℕ)
  have hA0_pos : 0 < A0 := by dsimp only [A0]; positivity
  set Es : ℝ :=
    40000 * U ^ (20 : ℕ) / Δ +
    2 * (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) +
    ((10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ)) * (2 * (s : ℝ)) +
    ((10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ))) * (2 * (s : ℝ)) +
    (24 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0) +
    (10 : ℝ) ^ (7 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * Real.sqrt ((s : ℝ) / A0)
  have hEs_nn : 0 ≤ Es := by dsimp only [Es]; positivity
  -- Step 1: Bound Ks.card <= 2 + 4 * l1 * Es / sqrt(A0 * s)
  have hKs_card_le : (Ks.card : ℝ) ≤ 2 + 4 * (l1 : ℝ) * Es / Real.sqrt (A0 * (s : ℝ)) := by
    set AbsSet : Finset ℕ := Ks.image Int.natAbs
    have hcard_le_2abs : Ks.card ≤ 2 * AbsSet.card := by
      have hsub : Ks ⊆ AbsSet.biUnion (fun n => {(n : ℤ), -(n : ℤ)}) := by
        intro k hk
        rw [Finset.mem_biUnion]
        refine ⟨k.natAbs, Finset.mem_image_of_mem Int.natAbs hk, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases Int.natAbs_eq k with hpos | hneg
        · left; exact hpos
        · right; exact hneg
      have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ∑ n ∈ AbsSet, ({(n : ℤ), -(n : ℤ)} : Finset ℤ).card ≤ ∑ _n ∈ AbsSet, 2 :=
        Finset.sum_le_sum fun n _ => Finset.card_le_two
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2
      exact h1.trans h2
    by_cases hAempty : AbsSet = ∅
    · have : Ks.card = 0 := by rw [hAempty, Finset.card_empty] at hcard_le_2abs; omega
      rw [this, Nat.cast_zero]; positivity
    have hAne : AbsSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    set nmin : ℕ := AbsSet.min' hAne
    set nmax : ℕ := AbsSet.max' hAne
    have hnmin_mem : nmin ∈ AbsSet := AbsSet.min'_mem hAne
    have hnmax_mem : nmax ∈ AbsSet := AbsSet.max'_mem hAne
    rcases Finset.mem_image.mp hnmin_mem with ⟨k1, hk1_mem, hk1_abs⟩
    rcases Finset.mem_image.mp hnmax_mem with ⟨k2, hk2_mem, hk2_abs⟩
    have hn_le : nmin ≤ nmax := Finset.min'_le AbsSet nmax hnmax_mem
    have hAbs_le : AbsSet.card ≤ nmax - nmin + 1 := by
      have hsub : AbsSet ⊆ Finset.Icc nmin nmax := fun n hn =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le AbsSet n hn, Finset.le_max' AbsSet n hn⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this; omega
    have hspec1 := hKs k1 hk1_mem
    have hspec2 := hKs k2 hk2_mem
    have hk1_sq : (k1 : ℝ) ^ (2 : ℕ) = (nmin : ℝ) ^ (2 : ℕ) := by
      rcases Int.natAbs_eq k1 with h | h <;> (rw [hk1_abs] at h; rw [h]; push_cast; ring)
    have hk2_sq : (k2 : ℝ) ^ (2 : ℕ) = (nmax : ℝ) ^ (2 : ℕ) := by
      rcases Int.natAbs_eq k2 with h | h <;> (rw [hk2_abs] at h; rw [h]; push_cast; ring)
    have hn_le_r : (nmin : ℝ) ≤ (nmax : ℝ) := by exact_mod_cast hn_le
    have hdiff_sq : ((nmax : ℝ) - (nmin : ℝ)) * ((nmax : ℝ) + (nmin : ℝ)) ≤ 2 * (l1 : ℝ) ^ (2 : ℕ) * Es / A0 := by
      have h1 : |A0 * ((k2 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) - A0 * ((k1 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ)| ≤ 2 * Es := by
        have hs1 : |A0 * ((k1 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) - (s : ℝ)| ≤ Es := hspec1.2
        have hs2 : |A0 * ((k2 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) - (s : ℝ)| ≤ Es := hspec2.2
        have hrew : A0 * ((k2 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) - A0 * ((k1 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) =
            (A0 * ((k2 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) - (s : ℝ)) - (A0 * ((k1 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) - (s : ℝ)) := by ring
        rw [hrew]; exact (abs_sub _ _).trans (by linarith)
      have hrew2 : A0 * ((k2 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) - A0 * ((k1 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) =
          (A0 / (l1 : ℝ) ^ (2 : ℕ)) * (((nmax : ℝ) - (nmin : ℝ)) * ((nmax : ℝ) + (nmin : ℝ))) := by
        rw [div_pow, div_pow, hk1_sq, hk2_sq]; ring
      rw [hrew2, abs_mul, abs_of_pos (by positivity : 0 < A0 / (l1 : ℝ) ^ (2 : ℕ)),
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hn_le_r) (by positivity))] at h1
      rw [le_div_iff₀ hA0_pos]
      have := mul_le_mul_of_nonneg_right h1 (pow_pos hl1_rpos 2).le
      linarith [show A0 / (l1 : ℝ) ^ (2 : ℕ) * (((nmax : ℝ) - (nmin : ℝ)) * ((nmax : ℝ) + (nmin : ℝ))) * (l1 : ℝ) ^ (2 : ℕ) =
        ((nmax : ℝ) - (nmin : ℝ)) * ((nmax : ℝ) + (nmin : ℝ)) * A0 by field_simp [hl1_rpos.ne']; try ring,
        show 2 * Es * (l1 : ℝ) ^ (2 : ℕ) = 2 * (l1 : ℝ) ^ (2 : ℕ) * Es by ring]
    have hsum_lo : (l1 : ℝ) * Real.sqrt ((s : ℝ) / A0) ≤ (nmax : ℝ) + (nmin : ℝ) := by
      have hlo1 : (l1 : ℝ) * Real.sqrt ((2 : ℝ) / 3 * (s : ℝ) / A0) ≤ (nmin : ℝ) := by
        have hsq : ((l1 : ℝ) * Real.sqrt ((2 : ℝ) / 3 * (s : ℝ) / A0)) ^ (2 : ℕ) ≤ (nmin : ℝ) ^ (2 : ℕ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← hk1_sq]
          have h1 := hspec1.1; rw [div_pow] at h1
          have := mul_le_mul_of_nonneg_left h1 (pow_pos hl1_rpos 2).le
          rwa [mul_div_cancel₀ _ (pow_pos hl1_rpos 2).ne'] at this
        by_contra hlt; have := pow_lt_pow_left₀ (not_le.mp hlt) (Nat.cast_nonneg nmin) (by norm_num : 2 ≠ 0); linarith
      have hlo2 : (l1 : ℝ) * Real.sqrt ((2 : ℝ) / 3 * (s : ℝ) / A0) ≤ (nmax : ℝ) :=
        hlo1.trans (by exact_mod_cast hn_le)
      have h2rt : 1 ≤ 2 * Real.sqrt ((2 : ℝ) / 3) := by
        have hsq : (1 : ℝ) ^ (2 : ℕ) ≤ (2 * Real.sqrt ((2 : ℝ) / 3)) ^ (2 : ℕ) := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        by_contra hlt; have := pow_lt_pow_left₀ (not_le.mp hlt) (by positivity) (by norm_num : 2 ≠ 0); linarith
      have hrew : (2 : ℝ) / 3 * (s : ℝ) / A0 = ((2 : ℝ) / 3) * ((s : ℝ) / A0) := by ring
      rw [hrew, Real.sqrt_mul (by norm_num)] at hlo1 hlo2
      have := mul_le_mul_of_nonneg_right h2rt (by positivity : 0 ≤ (l1 : ℝ) * Real.sqrt ((s : ℝ) / A0))
      linarith [show 2 * Real.sqrt ((2 : ℝ) / 3) * ((l1 : ℝ) * Real.sqrt ((s : ℝ) / A0)) =
        (l1 : ℝ) * (Real.sqrt ((2 : ℝ) / 3) * Real.sqrt ((s : ℝ) / A0)) +
        (l1 : ℝ) * (Real.sqrt ((2 : ℝ) / 3) * Real.sqrt ((s : ℝ) / A0)) by ring]
    have hdiff_le : ((nmax - nmin : ℕ) : ℝ) ≤ 2 * (l1 : ℝ) * Es / Real.sqrt (A0 * (s : ℝ)) := by
      rw [Nat.cast_sub hn_le]
      have h1 : ((nmax : ℝ) - (nmin : ℝ)) * ((l1 : ℝ) * Real.sqrt ((s : ℝ) / A0)) ≤ 2 * (l1 : ℝ) ^ (2 : ℕ) * Es / A0 :=
        (mul_le_mul_of_nonneg_left hsum_lo (sub_nonneg.mpr hn_le_r)).trans hdiff_sq
      have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (l1 : ℝ) * Real.sqrt ((s : ℝ) / A0))
      rw [mul_div_cancel_right₀ _ (by positivity)] at hdiv
      have hrhs : 2 * (l1 : ℝ) ^ (2 : ℕ) * Es / A0 / ((l1 : ℝ) * Real.sqrt ((s : ℝ) / A0)) =
          2 * (l1 : ℝ) * Es / Real.sqrt (A0 * (s : ℝ)) := by
        rw [Real.sqrt_div hs_rpos.le, Real.sqrt_mul hA0_pos.le]
        field_simp [hA0_pos.ne', hl1_rpos.ne', (Real.sqrt_pos.mpr hA0_pos).ne', (Real.sqrt_pos.mpr hs_rpos).ne']
        simp only [Real.sq_sqrt hA0_pos.le]; try ring
      linarith
    have hc1 : (Ks.card : ℝ) ≤ 2 * (AbsSet.card : ℝ) := by exact_mod_cast hcard_le_2abs
    have hc2 : (AbsSet.card : ℝ) ≤ ((nmax - nmin : ℕ) : ℝ) + 1 := by exact_mod_cast hAbs_le
    linarith [show 2 * (2 * (l1 : ℝ) * Es / Real.sqrt (A0 * (s : ℝ))) =
      4 * (l1 : ℝ) * Es / Real.sqrt (A0 * (s : ℝ)) by ring]
  -- Step 2: Bound each of the 6 terms of 4 * l1 * Es / sqrt(A0 * s)
  have hfac_ub : (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) ≤ Δ * Ω := by
    have hsq : ((l1 : ℝ) / Real.sqrt (A0 * (s : ℝ))) ^ (2 : ℕ) ≤ (Δ * Ω) ^ (2 : ℕ) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      dsimp only [A0]; rw [ha_eq, mul_pow]
      have hrew : (l1 : ℝ) ^ (2 : ℕ) / (3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) / (Δ ^ (2 : ℕ) * Ω ^ (2 : ℕ)) * (s : ℝ)) =
          (Δ ^ (2 : ℕ) * Ω ^ (2 : ℕ)) / (3 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (s : ℝ)) := by
        field_simp [hΔ_pos.ne', hΩ_pos.ne', hl1_rpos.ne', hl2_rpos.ne', hl21_pos.ne', hs_rpos.ne']; try ring
      rw [hrew]
      have hden : (1 : ℝ) ≤ 3 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * (s : ℝ) := by
        have h1 : (1 : ℝ) ≤ (l1 : ℝ) * (l2 : ℝ) := one_le_mul_of_one_le_of_one_le hl1_ge1 (by linarith)
        have h2 : (1 : ℝ) ≤ ((l2 : ℝ) - (l1 : ℝ)) * (s : ℝ) := one_le_mul_of_one_le_of_one_le hl21_ge1 hs_ge1_r
        have h3 := one_le_mul_of_one_le_of_one_le h1 h2
        linarith
      exact div_le_self (by positivity) hden
    by_contra hlt; have := pow_lt_pow_left₀ (not_le.mp hlt) (by positivity) (by norm_num : 2 ≠ 0); linarith
  have hinvA0_ub : 1 / Real.sqrt A0 ≤ Δ * Ω / (l1 : ℝ) := by
    have h1 : 1 / Real.sqrt A0 = (1 / (l1 : ℝ)) * ((l1 : ℝ) / Real.sqrt A0) := by field_simp [hl1_rpos.ne']
    have h2 : (l1 : ℝ) / Real.sqrt A0 ≤ (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * Real.sqrt (s : ℝ) := by
      rw [Real.sqrt_mul hA0_pos.le]; field_simp [(Real.sqrt_pos.mpr hA0_pos).ne', (Real.sqrt_pos.mpr hs_rpos).ne']; exact le_rfl
    have hsq : (1 / Real.sqrt A0) ^ (2 : ℕ) ≤ (Δ * Ω / (l1 : ℝ)) ^ (2 : ℕ) := by
      rw [div_pow, one_pow, Real.sq_sqrt hA0_pos.le, div_pow, mul_pow]
      dsimp only [A0]; rw [ha_eq, mul_pow]
      have hrew : 1 / (3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) / (Δ ^ (2 : ℕ) * Ω ^ (2 : ℕ))) =
          (Δ ^ (2 : ℕ) * Ω ^ (2 : ℕ) / (l1 : ℝ) ^ (2 : ℕ)) / (3 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) := by
        field_simp [hΔ_pos.ne', hΩ_pos.ne', hl1_rpos.ne', hl2_rpos.ne', hl21_pos.ne']; try ring
      rw [hrew]
      have hden : (1 : ℝ) ≤ 3 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (l1 : ℝ) * (l2 : ℝ) := one_le_mul_of_one_le_of_one_le hl1_ge1 (by linarith)
        have h2 : (1 : ℝ) ≤ (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) := one_le_mul_of_one_le_of_one_le h1 hl21_ge1
        linarith
      exact div_le_self (by positivity) hden
    by_contra hlt; have := pow_lt_pow_left₀ (not_le.mp hlt) (by positivity) (by norm_num : 2 ≠ 0); linarith
  have hrt_s_ub : Real.sqrt (s : ℝ) ≤ (10 : ℝ) ^ (8 : ℕ) * U ^ (17 : ℕ) := by
    have hsq : Real.sqrt (s : ℝ) ^ (2 : ℕ) ≤ ((10 : ℝ) ^ (8 : ℕ) * U ^ (17 : ℕ)) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt hs_rpos.le, mul_pow]
      have hU33 : U ^ (33 : ℕ) ≤ U ^ (34 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have hconst : ((10 : ℝ) ^ (15 : ℕ)) ≤ ((10 : ℝ) ^ (8 : ℕ)) ^ (2 : ℕ) := by norm_num
      have := mul_le_mul hconst hU33 (by positivity) (by positivity)
      linarith [show (U ^ (17 : ℕ)) ^ (2 : ℕ) = U ^ (34 : ℕ) by ring]
    by_contra hlt; have := pow_lt_pow_left₀ (not_le.mp hlt) (by positivity) (by norm_num : 2 ≠ 0); linarith
  -- Term 0a: 4 * l1 / sqrt(A0 * s) * (40000 * U^20 / Δ) <= 160000 * U^40
  have hN0a : 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * (40000 * U ^ (20 : ℕ) / Δ) ≤ (10 : ℝ) ^ (19 : ℕ) * U ^ (40 : ℕ) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_ub (by norm_num : (0 : ℝ) ≤ 4)) (by positivity : 0 ≤ 40000 * U ^ (20 : ℕ) / Δ)
    have hrew : 4 * (Δ * Ω) * (40000 * U ^ (20 : ℕ) / Δ) = 160000 * Ω * U ^ (20 : ℕ) := by field_simp [hΔ_pos.ne']; try ring
    rw [hrew] at h1
    have h2 : 160000 * Ω * U ^ (20 : ℕ) ≤ 160000 * U ^ (21 : ℕ) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ_hi (by norm_num : (0 : ℝ) ≤ 160000)) (pow_pos hU_pos 20).le
      linarith [show 160000 * U * U ^ (20 : ℕ) = 160000 * U ^ (21 : ℕ) by ring]
    have hU21 : U ^ (21 : ℕ) ≤ U ^ (40 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have h3 := mul_le_mul (show (160000 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) by norm_num) hU21 (by positivity) (by positivity)
    rw [show 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) = 4 * ((l1 : ℝ) / Real.sqrt (A0 * (s : ℝ))) by ring]
    exact h1.trans (h2.trans h3)
  -- Term 0b: <= (Δ^3 / H) * U^25
  have hN0b : 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * (2 * (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ)))) ≤
      (10 : ℝ) ^ (19 : ℕ) * (Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ)) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_ub (by norm_num : (0 : ℝ) ≤ 4))
      (by positivity : 0 ≤ 2 * (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))))
    have hrew : 4 * (Δ * Ω) * (2 * (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ)))) =
        (8 * (10 : ℝ) ^ (21 : ℕ) * (1 / Ω ^ (13 : ℕ)) * U ^ (20 : ℕ) * (Δ ^ (2 : ℕ) / H)) * (Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ)) := by
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew] at h1
    have hΩinv13 : 1 / Ω ^ (13 : ℕ) ≤ U ^ (13 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 13; rwa [div_pow, one_pow] at this
    have hU33 : U ^ (33 : ℕ) ≤ U ^ (150 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have hfac : 8 * (10 : ℝ) ^ (21 : ℕ) * (1 / Ω ^ (13 : ℕ)) * U ^ (20 : ℕ) * (Δ ^ (2 : ℕ) / H) ≤ (10 : ℝ) ^ (19 : ℕ) := by
      have ha1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩinv13 (by positivity : 0 ≤ 8 * (10 : ℝ) ^ (21 : ℕ))) (pow_pos hU_pos 20).le
      have ha2 : 8 * (10 : ℝ) ^ (21 : ℕ) * U ^ (33 : ℕ) ≤ (10 : ℝ) ^ (19 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) := by
        have := mul_le_mul (show 8 * (10 : ℝ) ^ (21 : ℕ) ≤ (10 : ℝ) ^ (19 : ℕ) * (10 : ℝ) ^ (20 : ℕ) by norm_num) hU33 (by positivity) (by positivity)
        linarith
      have ha12 : 8 * (10 : ℝ) ^ (21 : ℕ) * (1 / Ω ^ (13 : ℕ)) * U ^ (20 : ℕ) ≤ (10 : ℝ) ^ (19 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) := by
        have hrew3 : 8 * (10 : ℝ) ^ (21 : ℕ) * U ^ (13 : ℕ) * U ^ (20 : ℕ) = 8 * (10 : ℝ) ^ (21 : ℕ) * U ^ (33 : ℕ) := by ring
        rw [hrew3] at ha1; exact ha1.trans ha2
      have ha3 := mul_le_mul_of_nonneg_right ha12 (by positivity : 0 ≤ Δ ^ (2 : ℕ) / H)
      have ha4 := mul_le_mul_of_nonneg_left hΔ2H_U (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ))
      linarith [show (10 : ℝ) ^ (19 : ℕ) * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ)) * (Δ ^ (2 : ℕ) / H) =
        (10 : ℝ) ^ (19 : ℕ) * (Δ ^ (2 : ℕ) / H * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ))) by ring]
    have hfin := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ))
    rw [show 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) = 4 * ((l1 : ℝ) / Real.sqrt (A0 * (s : ℝ))) by ring]
    exact h1.trans hfin
  -- Term 1a: 4 * l1 / sqrt(A0*s) * (10^6 / (3*l1*Δ) * 2*s) <= 10^19 * U^40
  have hN1a : 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * (((10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ)) * (2 * (s : ℝ))) ≤
      (10 : ℝ) ^ (19 : ℕ) * U ^ (40 : ℕ) := by
    have hrew : 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * (((10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ)) * (2 * (s : ℝ))) =
        (8 * (10 : ℝ) ^ (6 : ℕ) / 3) * (1 / Real.sqrt A0) * (Real.sqrt (s : ℝ) / Δ) := by
      rw [Real.sqrt_mul hA0_pos.le]
      field_simp [hl1_rpos.ne', hΔ_pos.ne', (Real.sqrt_pos.mpr hA0_pos).ne', (Real.sqrt_pos.mpr hs_rpos).ne']
      simp only [Real.sq_sqrt hs_rpos.le]; try ring
    rw [hrew]
    have h1 : 1 / Real.sqrt A0 ≤ Δ * Ω := hinvA0_ub.trans (div_le_self (by positivity) hl1_ge1)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * (10 : ℝ) ^ (6 : ℕ) / 3))
      (div_le_div_of_nonneg_right hrt_s_ub hΔ_pos.le) (by positivity) (by positivity)
    have hrew2 : 8 * (10 : ℝ) ^ (6 : ℕ) / 3 * (Δ * Ω) * ((10 : ℝ) ^ (8 : ℕ) * U ^ (17 : ℕ) / Δ) =
        (8 * (10 : ℝ) ^ (14 : ℕ) / 3) * Ω * U ^ (17 : ℕ) := by field_simp [hΔ_pos.ne']; try ring
    rw [hrew2] at h2
    have hU18 : U ^ (18 : ℕ) ≤ U ^ (40 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have h3 : (8 * (10 : ℝ) ^ (14 : ℕ) / 3) * Ω * U ^ (17 : ℕ) ≤ (10 : ℝ) ^ (19 : ℕ) * U ^ (40 : ℕ) := by
      have ha1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ_hi (by positivity : 0 ≤ 8 * (10 : ℝ) ^ (14 : ℕ) / 3)) (pow_pos hU_pos 17).le
      have ha2 := mul_le_mul (show 8 * (10 : ℝ) ^ (14 : ℕ) / 3 ≤ (10 : ℝ) ^ (19 : ℕ) by norm_num) hU18 (by positivity) (by positivity)
      linarith [show 8 * (10 : ℝ) ^ (14 : ℕ) / 3 * U * U ^ (17 : ℕ) = 8 * (10 : ℝ) ^ (14 : ℕ) / 3 * U ^ (18 : ℕ) by ring]
    exact h2.trans h3
  -- Term 1b: <= 10^19 * U^40
  have hN1b : 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * (((10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ))) * (2 * (s : ℝ))) ≤
      (10 : ℝ) ^ (19 : ℕ) * U ^ (40 : ℕ) := by
    have hrew : 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * (((10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ))) * (2 * (s : ℝ))) =
        (8 * (10 : ℝ) ^ (12 : ℕ)) * ((l1 : ℝ) / Real.sqrt (A0 * (s : ℝ))) * ((s : ℝ) / (H * Ω ^ (3 : ℕ))) := by ring
    rw [hrew]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hfac_ub (by positivity : 0 ≤ 8 * (10 : ℝ) ^ (12 : ℕ)))
      (div_le_div_of_nonneg_right hs_ub (by positivity : 0 ≤ H * Ω ^ (3 : ℕ))) (by positivity) (by positivity)
    have hrew2 : 8 * (10 : ℝ) ^ (12 : ℕ) * (Δ * Ω) * ((10 : ℝ) ^ (15 : ℕ) * U ^ (33 : ℕ) / (H * Ω ^ (3 : ℕ))) =
        (8 * (10 : ℝ) ^ (27 : ℕ) * (1 / Ω ^ (2 : ℕ)) * (Δ / H)) * U ^ (33 : ℕ) := by
      field_simp [hH_pos.ne', hΩ_pos.ne']; try ring
    rw [hrew2] at h1
    have hΩinv2 : 1 / Ω ^ (2 : ℕ) ≤ U ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 2; rwa [div_pow, one_pow] at this
    have hΔH : Δ / H ≤ Δ ^ (2 : ℕ) / H := div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left hΔ_ge1 hΔ_pos.le; linarith [sq Δ]) hH_pos.le
    have hU2 : U ^ (2 : ℕ) ≤ U ^ (150 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have hfac : 8 * (10 : ℝ) ^ (27 : ℕ) * (1 / Ω ^ (2 : ℕ)) * (Δ / H) ≤ (10 : ℝ) ^ (19 : ℕ) := by
      have ha1 := mul_le_mul (show 8 * (10 : ℝ) ^ (27 : ℕ) ≤ (10 : ℝ) ^ (19 : ℕ) * (10 : ℝ) ^ (20 : ℕ) by norm_num) (hΩinv2.trans hU2) (by positivity) (by positivity)
      have ha2 := mul_le_mul ha1 hΔH (by positivity) (by positivity)
      have ha3 := mul_le_mul_of_nonneg_left hΔ2H_U (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ))
      linarith [show (10 : ℝ) ^ (19 : ℕ) * (10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ) * (Δ ^ (2 : ℕ) / H) =
        (10 : ℝ) ^ (19 : ℕ) * (Δ ^ (2 : ℕ) / H * ((10 : ℝ) ^ (20 : ℕ) * U ^ (150 : ℕ))) by ring]
    have hU33 : U ^ (33 : ℕ) ≤ U ^ (40 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    exact h1.trans (mul_le_mul hfac hU33 (by positivity) (by positivity))
  -- Term 2: 4 * l1 / sqrt(A0 * s) * (24*Ω/Δ^4 * l1^3 * l2 * (s/A0) * sqrt(s/A0)) <= 10^19 * U^40
  have hN2 : 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) *
      ((24 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0)) ≤
      (10 : ℝ) ^ (19 : ℕ) * U ^ (40 : ℕ) := by
    have hrew : 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) *
          ((24 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0)) =
        (32 / 3) * Ω ^ (5 : ℕ) * (s : ℝ) / ((l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ)) := by
      rw [Real.sqrt_mul hA0_pos.le, Real.sqrt_div hs_rpos.le]
      have hstep : 4 * (l1 : ℝ) / (Real.sqrt A0 * Real.sqrt (s : ℝ)) *
            ((24 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((s : ℝ) / A0) * (Real.sqrt (s : ℝ) / Real.sqrt A0)) =
          96 * Ω * (l1 : ℝ) ^ (4 : ℕ) * (l2 : ℝ) * (s : ℝ) / (Δ ^ (4 : ℕ) * A0 ^ (2 : ℕ)) := by
        field_simp [hΔ_pos.ne', hA0_pos.ne', (Real.sqrt_pos.mpr hA0_pos).ne', (Real.sqrt_pos.mpr hs_rpos).ne']
        simp only [Real.sq_sqrt hA0_pos.le]; try ring
      rw [hstep]
      dsimp only [A0]; rw [ha_eq, div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      field_simp [hΔ_pos.ne', hΩ_pos.ne', hl1_rpos.ne', hl2_rpos.ne', hl21_pos.ne']; try ring
    rw [hrew]
    have hden : (1 : ℝ) ≤ (l1 : ℝ) ^ (2 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl1_ge1) (by linarith)) (one_le_pow₀ hl21_ge1)
    have h1 := div_le_self (by positivity : 0 ≤ (32 : ℝ) / 3 * Ω ^ (5 : ℕ) * (s : ℝ)) hden
    have hΩ5 : Ω ^ (5 : ℕ) ≤ U ^ (5 : ℕ) := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 5
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hΩ5 (by positivity : 0 ≤ (32 : ℝ) / 3)) hs_ub hs_rpos.le (by positivity)
    have hU38 : U ^ (38 : ℕ) ≤ U ^ (40 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have hconst : (32 / 3 * (10 : ℝ) ^ (15 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
    have h3 := mul_le_mul hconst hU38 (by positivity) (by positivity)
    linarith [show 32 / 3 * U ^ (5 : ℕ) * ((10 : ℝ) ^ (15 : ℕ) * U ^ (33 : ℕ)) = (32 / 3 * (10 : ℝ) ^ (15 : ℕ)) * U ^ (38 : ℕ) by ring]
  -- Term 3: <= 10^19 * (Δ^3 / H * U^25)
  have hN3 : 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) *
      ((10 : ℝ) ^ (7 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * Real.sqrt ((s : ℝ) / A0)) ≤
      (10 : ℝ) ^ (19 : ℕ) * (Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ)) := by
    have hrew : 4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) *
          ((10 : ℝ) ^ (7 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * Real.sqrt ((s : ℝ) / A0)) =
        (4 * (10 : ℝ) ^ (7 : ℕ) / 3) * ((l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ))) * (1 / Ω ^ (6 : ℕ)) * (Δ ^ (3 : ℕ) / H) := by
      rw [Real.sqrt_mul hA0_pos.le, Real.sqrt_div hs_rpos.le]
      have hstep : 4 * (l1 : ℝ) / (Real.sqrt A0 * Real.sqrt (s : ℝ)) *
            ((10 : ℝ) ^ (7 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * (Real.sqrt (s : ℝ) / Real.sqrt A0)) =
          4 * (10 : ℝ) ^ (7 : ℕ) * (l1 : ℝ) ^ (4 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ) * A0) := by
        field_simp [hH_pos.ne', hΩ_pos.ne', hA0_pos.ne', (Real.sqrt_pos.mpr hA0_pos).ne', (Real.sqrt_pos.mpr hs_rpos).ne']
        simp only [Real.sq_sqrt hA0_pos.le]; try ring
      rw [hstep]
      dsimp only [A0]; rw [ha_eq, mul_pow]
      field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne', hl1_rpos.ne', hl2_rpos.ne', hl21_pos.ne']; try ring
    rw [hrew]
    have hl3 : (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) ≤ 125 * U ^ (15 : ℕ) := by
      have ha1 := mul_le_mul hl1_le hl2_hi hl2_rpos.le (by positivity)
      have ha2 := mul_le_mul ha1 hl21_le hl21_pos.le (by positivity)
      linarith [show 5 * U ^ (5 : ℕ) * (5 * U ^ (5 : ℕ)) * (5 * U ^ (5 : ℕ)) = 125 * U ^ (15 : ℕ) by ring]
    have hΩinv6 : 1 / Ω ^ (6 : ℕ) ≤ U ^ (6 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hΩ_inv 6; rwa [div_pow, one_pow] at this
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hl3 (by positivity : 0 ≤ 4 * (10 : ℝ) ^ (7 : ℕ) / 3)) hΩinv6 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Δ ^ (3 : ℕ) / H)
    have hU21 : U ^ (21 : ℕ) ≤ U ^ (25 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
    have hconst : (4 * (10 : ℝ) ^ (7 : ℕ) / 3 * 125 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul hconst hU21 (by positivity) (by positivity)) (by positivity : 0 ≤ Δ ^ (3 : ℕ) / H)
    linarith [show 4 * (10 : ℝ) ^ (7 : ℕ) / 3 * (125 * U ^ (15 : ℕ)) * U ^ (6 : ℕ) * (Δ ^ (3 : ℕ) / H) =
        (4 * (10 : ℝ) ^ (7 : ℕ) / 3 * 125) * U ^ (21 : ℕ) * (Δ ^ (3 : ℕ) / H) by ring,
      show (10 : ℝ) ^ (19 : ℕ) * U ^ (25 : ℕ) * (Δ ^ (3 : ℕ) / H) = (10 : ℝ) ^ (19 : ℕ) * (Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ)) by ring]
  have h2_le : (2 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) * U ^ (40 : ℕ) :=
    (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hU_ge1))
  have hEs_expand : 4 * (l1 : ℝ) * Es / Real.sqrt (A0 * (s : ℝ)) =
      4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * (40000 * U ^ (20 : ℕ) / Δ) +
      4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * (2 * (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ)))) +
      4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * (((10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ)) * (2 * (s : ℝ))) +
      4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * (((10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ))) * (2 * (s : ℝ))) +
      4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * ((24 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0)) +
      4 * (l1 : ℝ) / Real.sqrt (A0 * (s : ℝ)) * ((10 : ℝ) ^ (7 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * Real.sqrt ((s : ℝ) / A0)) := by
    dsimp only [Es]; ring
  rw [hEs_expand] at hKs_card_le
  have hnn1 : 0 ≤ U ^ (40 : ℕ) := by positivity
  have hnn2 : 0 ≤ Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ) := by positivity
  linarith [show (10 : ℝ) ^ (20 : ℕ) * (U ^ (40 : ℕ) + Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ)) =
    10 * ((10 : ℝ) ^ (19 : ℕ) * U ^ (40 : ℕ)) + 10 * ((10 : ℝ) ^ (19 : ℕ) * (Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ))) by ring]

/-- Asymptotic helper `(log m)^α / m^β → 0`. -/
private lemma tendsto_log_rpow_div_rpow_H2 (α β : ℝ) (hβ : 0 < β) :
    Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ α / (m : ℝ) ^ β) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ α / x ^ β) atTop (𝓝 0) := by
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

/-- Final 3-factor product inequality for H2. -/
private lemma h2_final_prod_bound {H U Δ : ℝ}
    (hH_pos : 0 < H) (hU_ge1 : (1 : ℝ) ≤ U) (hΔ_pos : 0 < Δ)
    (hsqrtΔ_big : (10 : ℝ) ^ (19 : ℕ) * U ^ (150 : ℕ) ≤ Real.sqrt Δ) :
    ((10 : ℝ) ^ (15 : ℕ) * U ^ (33 : ℕ)) *
      ((10 : ℝ) ^ (20 : ℕ) * (U ^ (40 : ℕ) + Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ))) *
      (3 * (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ)) ≤
    (10 : ℝ) ^ (50 : ℕ) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by
  have hprod_expand :
      ((10 : ℝ) ^ (15 : ℕ) * U ^ (33 : ℕ)) *
        ((10 : ℝ) ^ (20 : ℕ) * (U ^ (40 : ℕ) + Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ))) *
        (3 * (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ)) =
      3 * (10 : ℝ) ^ (49 : ℕ) * (H * U ^ (90 : ℕ) / Δ ^ (2 : ℕ)) +
      3 * (10 : ℝ) ^ (49 : ℕ) * (Δ * U ^ (75 : ℕ)) := by
    field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
  rw [hprod_expand]
  have hP1 : H * U ^ (90 : ℕ) / Δ ^ (2 : ℕ) ≤ (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ) := by
    have hrew : H * U ^ (90 : ℕ) / Δ ^ (2 : ℕ) =
        (U ^ (10 : ℕ) / Real.sqrt Δ) * ((H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ)) := by
      have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ_pos.le
      rw [show (U ^ (10 : ℕ) / Real.sqrt Δ) * ((H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ)) =
        (H * (U ^ (10 : ℕ) * U ^ (80 : ℕ))) / (Δ * (Real.sqrt Δ * Real.sqrt Δ)) by ring, hsq]
      ring
    rw [hrew]
    have hfac : U ^ (10 : ℕ) / Real.sqrt Δ ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hΔ_pos)]
      have hU10 : U ^ (10 : ℕ) ≤ U ^ (150 : ℕ) := pow_le_pow_right₀ hU_ge1 (by omega)
      have := mul_le_mul (show (1 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) by norm_num) hU10 (by positivity) (by positivity)
      linarith [hsqrtΔ_big]
    exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans (by rw [one_mul])
  have hP2 : Δ * U ^ (75 : ℕ) ≤ (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by
    have hrew : (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) = Δ * U ^ (120 : ℕ) := by
      field_simp [hH_pos.ne', hΔ_pos.ne']; try ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU_ge1 (by omega)) hΔ_pos.le
  have ha1 := mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 3 * (10 : ℝ) ^ (49 : ℕ))
  have ha2 := mul_le_mul_of_nonneg_left hP2 (by positivity : (0 : ℝ) ≤ 3 * (10 : ℝ) ^ (49 : ℕ))
  have hnn1 : 0 ≤ (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ) := by positivity
  have hnn2 : 0 ≤ (H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by positivity
  linarith [show (10 : ℝ) ^ (50 : ℕ) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) =
    10 * (10 : ℝ) ^ (49 : ℕ) * ((H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ)) +
    10 * (10 : ℝ) ^ (49 : ℕ) * ((H / Δ) * (Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ))) by ring]

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

open Filter Real Finset in
open scoped Topology in
theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  have ht_log : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_U : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp ht_log
  have ht_small1 : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ ((375 : ℝ) / 2) / (m : ℝ) ^ ((1 : ℝ) / 200)) atTop (𝓝 0) :=
    OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.tendsto_log_rpow_div_rpow_H2 ((375 : ℝ) / 2) ((1 : ℝ) / 200) (by norm_num)
  have ht_log_pow : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ ((145 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 145 / 2)).comp ht_log
  have hev : ∀ᶠ m : ℕ in atTop,
      100 ≤ m ∧
      (10 : ℝ) ^ (15 : ℕ) ≤ (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4) ∧
      (10 : ℝ) ^ (20 : ℕ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (150 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / 200) ∧
      (10 : ℝ) ^ (20 : ℕ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (150 : ℕ) ≤ (Real.log (m : ℝ)) ^ (260 : ℕ) := by
    filter_upwards
      [eventually_ge_atTop 100,
       ht_U.eventually_ge_atTop ((10 : ℝ) ^ (15 : ℕ)),
       ht_small1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / (10 : ℝ) ^ (20 : ℕ))),
       ht_log_pow.eventually_ge_atTop ((10 : ℝ) ^ (20 : ℕ)),
       ht_log.eventually_ge_atTop 2]
      with m hm100 hU15 hs1 hs2 hlog2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
    have hU150 : ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (150 : ℕ) = (Real.log (m : ℝ)) ^ ((375 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
    refine ⟨hm100, hU15, ?_, ?_⟩
    · rw [hU150]
      have hdiv : (Real.log (m : ℝ)) ^ ((375 : ℝ) / 2) / (m : ℝ) ^ ((1 : ℝ) / 200) < 1 / (10 : ℝ) ^ (20 : ℕ) := hs1
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos _)] at hdiv
      have := mul_lt_mul_of_pos_left hdiv (by positivity : (0 : ℝ) < (10 : ℝ) ^ (20 : ℕ))
      linarith [show (10 : ℝ) ^ (20 : ℕ) * (1 / (10 : ℝ) ^ (20 : ℕ) * (m : ℝ) ^ ((1 : ℝ) / 200)) = (m : ℝ) ^ ((1 : ℝ) / 200) by ring]
    · have h260 : (Real.log (m : ℝ)) ^ (260 : ℕ) = (Real.log (m : ℝ)) ^ ((375 : ℝ) / 2) * (Real.log (m : ℝ)) ^ ((145 : ℝ) / 2) := by
        rw [← Real.rpow_add hlog_pos, show (375 : ℝ) / 2 + 145 / 2 = ((260 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hU150, h260]
      have := mul_le_mul_of_nonneg_left hs2 (Real.rpow_nonneg hlog_pos.le ((375 : ℝ) / 2))
      linarith
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hev
  refine ⟨M0, (10 : ℝ) ^ (50 : ℕ), by positivity, ?_⟩
  intro m D a l1 l2 hm
  dsimp only
  intro hD_lo hD_hi ha_lo ha_hi hl1 hl12 hl2_hi S hS
  obtain ⟨hm100, hU_big, hsmall1, hsmall2⟩ := hM0 m hm
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)
  set Δ : ℝ := (D : ℝ) / H
  set Vcut : ℝ := Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_ge1 : (1 : ℝ) ≤ U := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) by norm_num]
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
  have hl1_rpos : (0 : ℝ) < (l1 : ℝ) := by exact_mod_cast hl1
  have hl2_rpos : (0 : ℝ) < (l2 : ℝ) := by exact_mod_cast (by omega : 0 < l2)
  set Ω : ℝ := (a : ℝ) / Δ
  have hΩ_pos : 0 < Ω := div_pos ha_rpos hΔ_pos
  set R0 : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)
  have hR0_pos : 0 < R0 := by dsimp only [R0]; positivity
  set Cma : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
  have hCma_pos : 0 < Cma := Real.rpow_pos_of_pos (by positivity) _
  set A0 : ℝ := 3 * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) / (a : ℝ) ^ (2 : ℕ)
  obtain ⟨_hΩ_lo, hΩ_hi, hΩ_inv, hΩ_inv12, hD_eq, ha_eq, hm_eq, hR0_eq, hΔ2H_U,
    hsqrtΔ_big, hΔ_big, hH_ge_Δ2, hR0_big, ha_le_D4, hΔ_small⟩ :=
    OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.h2_scale_bounds
      (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0)
      hm100 hD_pos ha_pos rfl rfl rfl rfl rfl hU_big hΔ_lo hΔ_hi ha_lo ha_hi hsmall1 hsmall2
  -- Step 1: Pointwise extraction of (s : ℕ, k : ℤ) for every r ∈ S
  have hpoint : ∀ r ∈ S,
      ∃ (s : ℕ) (k : ℤ),
        1 ≤ s ∧ (s : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) * U ^ (33 : ℕ) ∧
        R0 / 40 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R0 ∧
        (l1 : ℝ) * (Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ)) < |(k : ℝ)| ∧
        (2 : ℝ) / 3 * (s : ℝ) / A0 ≤ ((k : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) ∧
        |(k : ℝ)| ≤ 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) ∧
        |A0 * ((k : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) - (s : ℝ)| ≤
          40000 * U ^ (20 : ℕ) / Δ +
          2 * (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) +
          ((10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ)) * (2 * (s : ℝ)) +
          ((10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ))) * (2 * (s : ℝ)) +
          (24 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((s : ℝ) / A0) * Real.sqrt ((s : ℝ) / A0) +
          (10 : ℝ) ^ (7 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * Real.sqrt ((s : ℝ) / A0) ∧
        ∃ f : ℤ, |(6 * (k : ℝ) / (a : ℝ) ^ (2 : ℕ)) * (r : ℝ) -
          ((3 : ℝ) / 4 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * Cma / (a : ℝ) ^ (2 : ℕ)) * (r : ℝ) ^ (-(5 : ℝ) / 4) - (f : ℝ)| ≤
          (10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
    intro r hr
    rcases hS r hr with ⟨d0, d1, d2, hd0_gt, hd0_le, hd1_gt, hd1_le, hd2_gt, hd2_le, hhits, hc0, hc1, hc2, hv_gt⟩
    obtain ⟨hr_lo, hr_hi, hd0_ap, hd1_ap, hd2_ap⟩ :=
      OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.h2_r_ap_setup
        (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0)
        hm100 hD_pos ha_pos hl12 hd0_gt hd0_le hd1_gt hd1_le hd2_gt hd2_le
        hH_pos hU_ge1 hΔ_pos hΩ_pos hR0_pos rfl rfl rfl hΩ_hi hl2_hi hD_eq ha_eq hR0_eq
        hΔ_big hH_ge_Δ2 hR0_big ha_le_D4 hΔ_small hc0 hc1 hc2
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    set u0 : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4)
    have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos (by positivity) _
    have hu0_eq : u0 = Cma * (r : ℝ) ^ (-(1 : ℝ) / 4) := by
      dsimp only [u0, Cma]
      rw [Real.div_rpow (by positivity) hr_pos.le, show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by norm_num,
        Real.rpow_neg hr_pos.le, div_eq_mul_inv]
    set b0 : ℝ := ((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ)
    set b0_mod : ℝ := -(1 : ℝ) / 4 * u0 / (r : ℝ)
    set v : ℝ := (d2 : ℝ) - ((d0 : ℝ) + (l2 : ℝ) * (((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ)))
    set b1 : ℝ := (d1 : ℝ) - (d0 : ℝ)
    set b2 : ℝ := (d2 : ℝ) - (d0 : ℝ)
    set b3 : ℝ := (d2 : ℝ) - (d1 : ℝ)
    obtain ⟨hu0_pow4, hu0_lo, hu0_hi, hb0_err, _hb0m_lo, hb0_mod_abs, _hb0_lo, hb0_abs,
      hv_ub, hv_le_b0, hb1_eq, hb2_eq, hb3_eq, hb1_abs, hb2_abs, hb3_abs, hb_small_D⟩ :=
      OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.h2_u0_b0_v_setup
        (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0) (Cma := Cma) (u0 := u0) (b0 := b0)
        (b0_mod := b0_mod) (v := v) (b1 := b1) (b2 := b2) (b3 := b3)
        hm_pos hD_rpos ha_rpos hl1 hl1_rpos hl2_rpos hl12 hH_pos hU_ge1 hΔ_pos hΩ_pos hR0_pos
        hCma_pos hu0_pos hr_pos hΩ_inv hl2_hi hD_eq rfl hR0_eq rfl hΔ2H_U hΔ_big hr_lo hr_hi
        rfl rfl rfl rfl rfl rfl rfl hd0_ap hd1_ap hd2_ap
    obtain ⟨s, hs_ge1, hs_ub, hv2_lo, _hv2_hi, hAv_err⟩ :=
      OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.upsilon_main_approx
        (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0) (u0 := u0) (b0 := b0)
        (b0_mod := b0_mod) (v := v) (b1 := b1) (b2 := b2) (b3 := b3)
        hm_pos hD_pos hD_rpos ha_pos ha_rpos hl1 hl1_rpos hl2_rpos hl12 hd0_gt hd1_gt hd2_gt hd0_le
        hH_pos hU_big hΔ_pos hΩ_pos hR0_pos hu0_pos hr_pos rfl hΩ_hi hΩ_inv hΩ_inv12 hl2_hi
        hD_eq ha_eq hm_eq hΔ2H_U hΔ_big hH_ge_Δ2 ha_le_D4 hu0_pow4 hu0_lo hu0_hi rfl hb0_err
        hb0_mod_abs hb0_abs hv_ub hv_le_b0 hv_gt rfl rfl rfl hb1_eq hb2_eq hb3_eq
        hb1_abs hb2_abs hb3_abs hb_small_D hd0_ap hhits hc0 hc1 hc2
    obtain ⟨f, hf_close⟩ :=
      OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.qoppa_phi_approx
        (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0) (Cma := Cma) (u0 := u0) (b0 := b0)
        (b0_mod := b0_mod) (v := v) (b1 := b1) (b2 := b2)
        hm_pos hD_pos hD_rpos ha_rpos hl1_rpos hl2_rpos hl12 hd0_gt hd1_gt hd2_gt hd0_le
        hH_pos hU_ge1 hΔ_pos hΩ_pos hCma_pos hu0_pos hr_pos rfl hΩ_hi hΩ_inv hl2_hi
        hD_eq ha_eq hm_eq hΔ2H_U hΔ_big hH_ge_Δ2 ha_le_D4 hu0_eq hu0_pow4 hu0_lo hu0_hi rfl
        hb0_err hb0_mod_abs hb0_abs hv_ub hv_le_b0 rfl rfl hb1_eq hb2_eq hb1_abs hb2_abs
        hb_small_D hd0_ap hhits
    set kz : ℤ := (l1 : ℤ) * ((d2 : ℤ) - (d0 : ℤ)) - (l2 : ℤ) * ((d1 : ℤ) - (d0 : ℤ))
    have hkz_eq : (kz : ℝ) = (l1 : ℝ) * v := by
      dsimp only [kz, v]; push_cast; field_simp [hl1_rpos.ne']; try ring
    have hv_eq_kl1 : (kz : ℝ) / (l1 : ℝ) = v := by rw [hkz_eq]; field_simp [hl1_rpos.ne']
    have hk_vcut : (l1 : ℝ) * (Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ)) < |(kz : ℝ)| := by
      rw [hkz_eq, abs_mul, abs_of_pos hl1_rpos]
      exact mul_lt_mul_of_pos_left (by linarith [show 0 ≤ Real.sqrt Δ * U ^ (12 : ℕ) by positivity]) hl1_rpos
    have hk_ub : |(kz : ℝ)| ≤ 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) := by
      rw [hkz_eq, abs_mul, abs_of_pos hl1_rpos]
      have := mul_le_mul_of_nonneg_left hv_ub hl1_rpos.le
      have hrew : (l1 : ℝ) * (122000 * ((l2 : ℝ) / (l1 : ℝ)) * (Δ / Ω ^ (3 : ℕ))) =
          122000 * (l2 : ℝ) * (Δ / Ω ^ (3 : ℕ)) := by field_simp [hl1_rpos.ne']; try ring
      rw [hrew] at this
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2_hi (by norm_num : (0 : ℝ) ≤ 122000)) (by positivity : 0 ≤ Δ / Ω ^ (3 : ℕ))
      linarith [show 122000 * (5 * U ^ (5 : ℕ)) * (Δ / Ω ^ (3 : ℕ)) = 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) by ring]
    refine ⟨s, kz, hs_ge1, hs_ub, hr_lo, hr_hi, hk_vcut, ?_, hk_ub, ?_, f, ?_⟩
    · rw [hv_eq_kl1]; exact hv2_lo
    · rw [hv_eq_kl1]; exact hAv_err
    · rw [hkz_eq]; exact hf_close
  -- Step 2: Canonical map r ↦ (sval r, kval r) and 3-factor fiber count
  let sval : ℕ → ℕ := fun r => if hr : r ∈ S then Classical.choose (hpoint r hr) else 0
  let kval : ℕ → ℤ := fun r => if hr : r ∈ S then Classical.choose (Classical.choose_spec (hpoint r hr)) else 0
  have hspec : ∀ r ∈ S,
      1 ≤ sval r ∧ (sval r : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) * U ^ (33 : ℕ) ∧
      R0 / 40 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R0 ∧
      (l1 : ℝ) * (Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ)) < |(kval r : ℝ)| ∧
      (2 : ℝ) / 3 * (sval r : ℝ) / A0 ≤ ((kval r : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) ∧
      |(kval r : ℝ)| ≤ 610000 * U ^ (5 : ℕ) * (Δ / Ω ^ (3 : ℕ)) ∧
      |A0 * ((kval r : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) - (sval r : ℝ)| ≤
        40000 * U ^ (20 : ℕ) / Δ +
        2 * (10 : ℝ) ^ (21 : ℕ) * (Δ ^ (4 : ℕ) * U ^ (45 : ℕ) / (H ^ (2 : ℕ) * Ω ^ (14 : ℕ))) +
        ((10 : ℝ) ^ (6 : ℕ) / (3 * (l1 : ℝ) * Δ)) * (2 * (sval r : ℝ)) +
        ((10 : ℝ) ^ (12 : ℕ) / (H * Ω ^ (3 : ℕ))) * (2 * (sval r : ℝ)) +
        (24 * Ω / Δ ^ (4 : ℕ)) * (l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) * ((sval r : ℝ) / A0) * Real.sqrt ((sval r : ℝ) / A0) +
        (10 : ℝ) ^ (7 : ℕ) * ((l1 : ℝ) ^ (3 : ℕ) * (l2 : ℝ) ^ (2 : ℕ) * ((l2 : ℝ) - (l1 : ℝ)) ^ (2 : ℕ) * Δ / (H * Ω ^ (8 : ℕ))) * Real.sqrt ((sval r : ℝ) / A0) ∧
      ∃ f : ℤ, |(6 * (kval r : ℝ) / (a : ℝ) ^ (2 : ℕ)) * (r : ℝ) -
        ((3 : ℝ) / 4 * (l1 : ℝ) * (l2 : ℝ) * ((l2 : ℝ) - (l1 : ℝ)) * Cma / (a : ℝ) ^ (2 : ℕ)) * (r : ℝ) ^ (-(5 : ℝ) / 4) - (f : ℝ)| ≤
        (10 : ℝ) ^ (13 : ℕ) * U ^ (15 : ℕ) / (Δ * Ω ^ (5 : ℕ)) := by
    intro r hr
    have hs_eq : sval r = Classical.choose (hpoint r hr) := dif_pos hr
    have hk_eq : kval r = Classical.choose (Classical.choose_spec (hpoint r hr)) := dif_pos hr
    rw [hs_eq, hk_eq]
    exact Classical.choose_spec (Classical.choose_spec (hpoint r hr))
  let Pairs : Finset (ℕ × ℤ) := S.image (fun r => (sval r, kval r))
  let Svals : Finset ℕ := Pairs.image Prod.fst
  let Mmax : ℝ := 3 * (10 : ℝ) ^ (14 : ℕ) * H * U ^ (17 : ℕ) / Δ ^ (2 : ℕ)
  let Nmax : ℝ := (10 : ℝ) ^ (20 : ℕ) * (U ^ (40 : ℕ) + Δ ^ (3 : ℕ) / H * U ^ (25 : ℕ))
  let Smax : ℝ := (10 : ℝ) ^ (15 : ℕ) * U ^ (33 : ℕ)
  have hMmax_nn : 0 ≤ Mmax := by dsimp only [Mmax]; positivity
  have hNmax_nn : 0 ≤ Nmax := by dsimp only [Nmax]; positivity
  have hSmax_nn : 0 ≤ Smax := by dsimp only [Smax]; positivity
  have hA0_pos : 0 < A0 := by
    dsimp only [A0]
    have hl21_pos : (0 : ℝ) < (l2 : ℝ) - (l1 : ℝ) := by
      have : (l1 : ℝ) < (l2 : ℝ) := by exact_mod_cast hl12
      linarith
    positivity
  -- Factor 1: Each (s, k) fiber has card <= Mmax
  have hS_le_Pairs : (S.card : ℝ) ≤ (Pairs.card : ℝ) * Mmax := by
    have hsum : (S.card : ℝ) = ∑ sk ∈ Pairs, ((S.filter (fun r => (sval r, kval r) = sk)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image (fun r => (sval r, kval r)) S
    rw [hsum]
    calc
      ∑ sk ∈ Pairs, ((S.filter (fun r => (sval r, kval r) = sk)).card : ℝ)
          ≤ ∑ _sk ∈ Pairs, Mmax := by
            refine Finset.sum_le_sum fun sk hsk => ?_
            rcases Finset.mem_image.mp hsk with ⟨r0, hr0, rfl⟩
            have h0 := hspec r0 hr0
            have hs1_r : (1 : ℝ) ≤ (sval r0 : ℝ) := by exact_mod_cast h0.1
            have hk_s1 : (2 : ℝ) / 3 / A0 ≤ ((kval r0 : ℝ) / (l1 : ℝ)) ^ (2 : ℕ) := by
              have h1 : (2 : ℝ) / 3 / A0 ≤ (2 : ℝ) / 3 * (sval r0 : ℝ) / A0 :=
                div_le_div_of_nonneg_right (by linarith) hA0_pos.le
              exact h1.trans h0.2.2.2.2.2.1
            refine OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.phi_fiber_bound
              (H := H) (U := U) (Δ := Δ) (Ω := Ω) (R0 := R0) (Cma := Cma) (k := kval r0)
              hm_pos hD_rpos ha_rpos hl1 hl1_rpos hl2_rpos hl12 hH_pos hU_big hΔ_pos hΩ_pos hR0_pos hCma_pos
              hΩ_inv hl2_hi hD_eq ha_eq rfl hR0_eq rfl hΔ_big hH_ge_Δ2 h0.2.2.2.2.1 hk_s1 h0.2.2.2.2.2.2.1 ?_
            intro r hr
            have hrm := Finset.mem_filter.mp hr
            have hsp := hspec r hrm.1
            have hk_eq : kval r = kval r0 := congrArg Prod.snd hrm.2
            rw [← hk_eq]
            exact ⟨hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.2.2.2.2⟩
      _ = (Pairs.card : ℝ) * Mmax := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Factor 2: For each s ∈ Svals, fiber of Pairs has card <= Nmax
  have hPairs_le_Svals : (Pairs.card : ℝ) ≤ (Svals.card : ℝ) * Nmax := by
    have hsum : (Pairs.card : ℝ) = ∑ s ∈ Svals, ((Pairs.filter (fun sk => sk.1 = s)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image Prod.fst Pairs
    rw [hsum]
    calc
      ∑ s ∈ Svals, ((Pairs.filter (fun sk => sk.1 = s)).card : ℝ)
          ≤ ∑ _s ∈ Svals, Nmax := by
            refine Finset.sum_le_sum fun s hs => ?_
            rcases Finset.mem_image.mp hs with ⟨sk0, hsk0, rfl⟩
            rcases Finset.mem_image.mp hsk0 with ⟨r0, hr0, rfl⟩
            dsimp only
            have h0 := hspec r0 hr0
            let FibP : Finset (ℕ × ℤ) := Pairs.filter (fun sk => sk.1 = sval r0)
            let Ks : Finset ℤ := FibP.image Prod.snd
            have hcard_eq : FibP.card ≤ Ks.card := by
              have hinj : Set.InjOn Prod.snd (FibP : Set (ℕ × ℤ)) := by
                intro a ha b hb hab
                have ha' := (Finset.mem_filter.mp ha).2
                have hb' := (Finset.mem_filter.mp hb).2
                exact Prod.ext (ha'.trans hb'.symm) hab
              rw [← Finset.card_image_of_injOn hinj]
            have hKs_bound : (Ks.card : ℝ) ≤ Nmax := by
              refine OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.Ns_card_bound
                (H := H) (U := U) (Δ := Δ) (Ω := Ω) (s := sval r0) (Ks := Ks)
                ha_rpos hl1 hl1_rpos hl2_rpos hl12 h0.1 h0.2.1 hH_pos hU_big hΔ_pos hΩ_pos
                hΩ_hi hΩ_inv hl2_hi ha_eq hΔ2H_U hΔ_big hH_ge_Δ2 ?_
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨sk, hsk, rfl⟩
              have hsk_f := Finset.mem_filter.mp hsk
              rcases Finset.mem_image.mp hsk_f.1 with ⟨r, hr, rfl⟩
              dsimp only
              have hsp := hspec r hr
              have hs_eq : sval r = sval r0 := hsk_f.2
              rw [← hs_eq]
              exact ⟨hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1⟩
            exact (by exact_mod_cast hcard_eq : (FibP.card : ℝ) ≤ (Ks.card : ℝ)).trans hKs_bound
      _ = (Svals.card : ℝ) * Nmax := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Factor 3: Svals ⊆ Icc 1 ⌊Smax⌋₊, so Svals.card <= Smax
  have hSvals_le : (Svals.card : ℝ) ≤ Smax := by
    have hsub : Svals ⊆ Finset.Icc 1 ⌊Smax⌋₊ := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨sk, hsk, rfl⟩
      rcases Finset.mem_image.mp hsk with ⟨r, hr, rfl⟩
      dsimp only
      have hsp := hspec r hr
      exact Finset.mem_Icc.mpr ⟨hsp.1, Nat.le_floor hsp.2.1⟩
    have h1 : Svals.card ≤ ⌊Smax⌋₊ := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this; omega
    exact (by exact_mod_cast h1 : (Svals.card : ℝ) ≤ (⌊Smax⌋₊ : ℝ)).trans (Nat.floor_le hSmax_nn)
  -- Final assembly: Smax * Nmax * Mmax <= 10^50 * (H / Δ) * (U^80 / sqrt Δ + Δ^2 / H * U^120)
  have hS_prod : (S.card : ℝ) ≤ Smax * Nmax * Mmax := by
    have h1 := hS_le_Pairs.trans (mul_le_mul_of_nonneg_right hPairs_le_Svals hMmax_nn)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSvals_le hNmax_nn) hMmax_nn
    exact h1.trans h2
  exact hS_prod.trans
    (OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.h2_final_prod_bound hH_pos hU_ge1 hΔ_pos hsqrtΔ_big)
