import OMAReductions.R_wp_big_line_big_clique_conjecture_R2

-- Step H1 of the reduction R2 of the big-line-big-clique conjecture: clique size at most 3.
-- Credit: @bigdegenenergy

/-!
Argument (with `n = ℓ + 2`): pick `p ∈ S` and `q ∈ S \ {p}` nearest to `p`; then `p, q` see each
other. Let `f` be the linear form (cross product with `q - p`) vanishing on the line `pq`.
If `f` vanishes on all of `S`, then `S` is collinear and any `ℓ` of its points form a big line.
Otherwise take `r ∈ S` with `f r ≠ 0` and `|f r|` minimal; then `p, q, r` are pairwise visible.
-/

open Finset

theorem OMA.solution : OMA.R_wp_big_line_big_clique_conjecture_R2.H1 := by
  intro k ℓ hk hℓ hk3
  refine ⟨ℓ + 2, fun S hS => ?_⟩
  obtain ⟨p, hp⟩ : S.Nonempty := card_pos.mp (by omega)
  have hne : (S.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hp]; omega)
  obtain ⟨q, hqS', hqmin⟩ := (S.erase p).exists_min_image (fun x => ‖x - p‖) hne
  have hqp : q ≠ p := ne_of_mem_erase hqS'
  have hqS : q ∈ S := mem_of_mem_erase hqS'
  set f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x => (x 0 - p 0) * (q 1 - p 1) - (x 1 - p 1) * (q 0 - p 0) with hfdef
  by_cases hall : ∀ x ∈ S, f x = 0
  · left
    have hcol : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p, q - p, fun x hx => ?_⟩
      have hx0 := hall x hx
      simp only [hfdef] at hx0
      by_cases h0 : q 0 - p 0 = 0
      · have h1 : q 1 - p 1 ≠ 0 := by
          intro h1; apply hqp; ext i; fin_cases i
          · simp; linarith
          · simp; linarith
        refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
        ext i; fin_cases i
        · simp
          rw [h0] at hx0
          field_simp
          have : (x 0 - p 0) * (q 1 - p 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · rw [h0]; linarith
          · exact absurd h h1
        · simp
          field_simp
          ring
      · refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
        ext i; fin_cases i
        · simp
          field_simp
          ring
        · simp
          field_simp
          linarith
    obtain ⟨L, hL, hLc⟩ := exists_subset_card_eq (show ℓ ≤ S.card by omega)
    exact ⟨L, hL, hLc, hcol.subset (by exact_mod_cast hL)⟩
  · right
    push_neg at hall
    have hne2 : (S.filter (fun x => f x ≠ 0)).Nonempty := by
      obtain ⟨x, hx, hfx⟩ := hall
      exact ⟨x, mem_filter.mpr ⟨hx, hfx⟩⟩
    obtain ⟨r, hrS', hrmin⟩ := exists_min_image _ (fun x => |f x|) hne2
    rw [mem_filter] at hrS'
    obtain ⟨hrS, hfr⟩ := hrS'
    have hfp : f p = 0 := by simp only [hfdef]; ring
    have hfq : f q = 0 := by simp only [hfdef]; ring
    have hrp : r ≠ p := by rintro rfl; exact hfr hfp
    have hrq : r ≠ q := by rintro rfl; exact hfr hfq
    have vpq : ∀ z ∈ S, z ∉ openSegment ℝ p q := by
      rintro z hz ⟨a, b, ha, hb, hab, rfl⟩
      obtain rfl : a = 1 - b := by linarith
      have e : (1 - b) • p + b • q - p = b • (q - p) := by module
      have hzp : (1 - b) • p + b • q ≠ p := by
        intro h
        have h2 : b • (q - p) = 0 := by rw [← e, h, sub_self]
        rcases smul_eq_zero.mp h2 with h3 | h3
        · linarith
        · exact hqp (sub_eq_zero.mp h3)
      have := hqmin _ (mem_erase.mpr ⟨hzp, hz⟩)
      rw [e, norm_smul, Real.norm_of_nonneg hb.le] at this
      have : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp)
      nlinarith
    have vpr : ∀ z ∈ S, z ∉ openSegment ℝ p r := by
      rintro z hz ⟨a, b, ha, hb, hab, rfl⟩
      obtain rfl : a = 1 - b := by linarith
      have hf : f ((1 - b) • p + b • r) = b * f r := by
        simp only [hfdef, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have := hrmin _ (mem_filter.mpr ⟨hz, by rw [hf]; exact mul_ne_zero hb.ne' hfr⟩)
      rw [hf, abs_mul, abs_of_pos hb] at this
      have : 0 < |f r| := abs_pos.mpr hfr
      nlinarith
    have vqr : ∀ z ∈ S, z ∉ openSegment ℝ q r := by
      rintro z hz ⟨a, b, ha, hb, hab, rfl⟩
      obtain rfl : a = 1 - b := by linarith
      have hf : f ((1 - b) • q + b • r) = b * f r := by
        simp only [hfdef, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have := hrmin _ (mem_filter.mpr ⟨hz, by rw [hf]; exact mul_ne_zero hb.ne' hfr⟩)
      rw [hf, abs_mul, abs_of_pos hb] at this
      have : 0 < |f r| := abs_pos.mpr hfr
      nlinarith
    have hvis : ∀ x ∈ ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))),
        ∀ y ∈ ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))), x ≠ y →
        ∀ z ∈ S, z ∉ openSegment ℝ x y := by
      intro x hx y hy hxy z hz
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact vpq z hz
      · exact vpr z hz
      · rw [openSegment_symm]; exact vpq z hz
      · exact absurd rfl hxy
      · exact vqr z hz
      · rw [openSegment_symm]; exact vpr z hz
      · rw [openSegment_symm]; exact vqr z hz
      · exact absurd rfl hxy
    have hsub : ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    interval_cases k
    · refine ⟨{p}, by simpa using hp, card_singleton p, ?_⟩
      intro x hx y hy hxy
      simp only [mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · refine ⟨{p, q}, ?_, card_pair hqp.symm, ?_⟩
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro x hx y hy hxy
        apply hvis x ?_ y ?_ hxy
        · simp only [mem_insert, mem_singleton] at hx ⊢; tauto
        · simp only [mem_insert, mem_singleton] at hy ⊢; tauto
    · exact ⟨{p, q, r}, hsub, card_eq_three.mpr ⟨p, q, r, hqp.symm, hrp.symm, hrq.symm, rfl⟩, hvis⟩
