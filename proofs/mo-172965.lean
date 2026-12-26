import OMAStatements.S_mo_172965
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @pankajarm

open OMA.S_mo_172965
open Set Filter

namespace OMA.P_mo_172965

lemma bounded_times (S : Set ℝ) (B : ℝ)
    (h : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → t - s ≤ B) :
    ∃ l r, S ⊆ Icc l r := by
  by_cases hs : S.Nonempty
  · obtain ⟨a, ha⟩ := hs
    have hB := h a ha a ha le_rfl
    refine ⟨a - B, a + B, fun t ht ↦ ⟨?_, ?_⟩⟩
    · rcases le_total t a with hta | hat
      · linarith [h t ht a ha hta]
      · linarith
    · rcases le_total t a with hta | hat
      · linarith
      · linarith [h a ha t ht hat]
  · exact ⟨0, 0, fun t ht ↦ (hs ⟨t, ht⟩).elim⟩

end OMA.P_mo_172965

open OMA.P_mo_172965

theorem OMA.solution : type_of% @OMA.S_mo_172965.main := by
  classical
  intro M X I _ _ _ F p H C w hp hH hc hw hC hi hg hd ho
  let height (x : X) (t : ℝ) := H (p (F t x))
  have product_bound {v d : ℝ} (hv : 2 < v) (hd' : 0 ≤ d) :
      d + 1 ≤ v * Real.exp d :=
    (Real.add_one_le_exp d).trans (by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ v by linarith)
        (Real.exp_nonneg d))
  have product_height {v d : ℝ} (hv : 2 < v) (hd' : 0 ≤ d) :
      1 < v * Real.exp d := by
    have h := mul_le_mul_of_nonneg_left (Real.one_le_exp hd') (show 0 ≤ v by linarith)
    rw [mul_one] at h
    linarith
  have escape (x : X) (t : ℝ) (ht : 2 < height x t) :
      (∀ d ≥ 0, d + 1 ≤ height x (t + d)) ∨
      (∀ d ≥ 0, d + 1 ≤ height x (t - d)) := by
    rcases hg x t ht with ⟨i, a, h | h⟩ | ⟨i, c, R, τ, hR, hτ, harc⟩
    · left
      intro d hnonneg
      have hb := product_bound ht hnonneg
      have hv := h d hnonneg
      change p (F (t + d) x) = C i a (height x t * Real.exp d) at hv
      change d + 1 ≤ H (p (F (t + d) x))
      rw [hv, (hC i a _ (product_height ht hnonneg)).2]
      exact hb
    · right
      intro d hnonneg
      have hb := product_bound ht hnonneg
      have hv := h d hnonneg
      change p (F (t - d) x) = C i a (height x t * Real.exp d) at hv
      change d + 1 ≤ H (p (F (t - d) x))
      rw [hv, (hC i a _ (product_height ht hnonneg)).2]
      exact hb
    · exfalso
      have hR' : 2 < R := ht.trans_le hR
      have hsq : 1 + (w i / 2)^2 < R^2 := by
        have hw' := hw i
        nlinarith [mul_nonneg (show 0 ≤ 1 - w i by linarith [hw'.2])
          (show 0 ≤ 1 + w i by linarith [hw'.1]),
          mul_pos (show 0 < R - 2 by linarith) (show 0 < R + 2 by linarith)]
      have hneg : 1 + (-(w i / 2))^2 < R^2 := by simpa using hsq
      have hy : 1 < Real.sqrt (R^2 - (w i / 2)^2) := by
        rw [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff (by norm_num : (0 : ℝ) ≤ 1)]
        linarith
      have hperiod := (hC i (c + -(w i / 2)) _ hy).1
      rw [show c + -(w i / 2) + w i = c + w i / 2 by ring] at hperiod
      change ∀ u : ℝ, 1 + u^2 < R^2 →
        p (F (τ u) x) = C i (c + u) (Real.sqrt (R^2 - u^2)) at harc
      have heq := hi x (show p (F (τ (w i / 2)) x) = p (F (τ (-(w i / 2))) x) by
        rw [harc _ hsq, harc _ hneg, neg_sq]
        exact hperiod)
      have hwpos := (hw i).1
      linarith [hτ heq]
  have hlow (x : X) : H (p x) ≤ 2 := by
    by_contra! hx
    obtain ⟨z, hz⟩ := ho x
    let B := H (p x) + 1
    let U := H ⁻¹' Ioo 2 B
    let Sforward := {t | 2 < height z t ∧ height z t < B ∧
      ∀ d ≥ 0, d + 1 ≤ height z (t + d)}
    let Sbackward := {t | 2 < height z t ∧ height z t < B ∧
      ∀ d ≥ 0, d + 1 ≤ height z (t - d)}
    obtain ⟨l₁, r₁, h₁⟩ := bounded_times Sforward B (by
      intro s hs t ht hst
      have h := hs.2.2 (t - s) (sub_nonneg.mpr hst)
      rw [show s + (t - s) = t by ring] at h
      linarith [ht.2.1])
    obtain ⟨l₂, r₂, h₂⟩ := bounded_times Sbackward B (by
      intro s hs t ht hst
      have h := ht.2.2 (t - s) (sub_nonneg.mpr hst)
      rw [show t - (t - s) = s by ring] at h
      linarith [hs.2.1])
    let g := fun t : ℝ ↦ p (F t z)
    have hclosed : IsClosed (g '' Icc (min l₁ l₂) (max r₁ r₂)) :=
      (isCompact_Icc.image (hp.comp (continuous_id.flow F continuous_const))).isClosed
    have hsub : range g ∩ U ⊆ g '' Icc (min l₁ l₂) (max r₁ r₂) := by
      rintro _ ⟨⟨t, rfl⟩, ht⟩
      have ht' : 2 < height z t ∧ height z t < B := ht
      refine ⟨t, ?_, rfl⟩
      rcases escape z t ht'.1 with htForward | htBackward
      · have hm := h₁ (show t ∈ Sforward from ⟨ht'.1, ht'.2, htForward⟩)
        exact ⟨(min_le_left ..).trans hm.1, hm.2.trans (le_max_left ..)⟩
      · have hm := h₂ (show t ∈ Sbackward from ⟨ht'.1, ht'.2, htBackward⟩)
        exact ⟨(min_le_right ..).trans hm.1, hm.2.trans (le_max_right ..)⟩
    have hopen : IsOpen U := isOpen_Ioo.preimage hH
    have hmem : p x ∈ U := ⟨hx, by dsimp [B]; linarith⟩
    obtain ⟨t, _, ht⟩ := closure_minimal hsub hclosed
      (hopen.closure_inter ⟨hd z x, hmem⟩)
    exact hz ⟨t, ht⟩
  refine ⟨hlow, ?_⟩
  have hcore : {x | H (p x) ≤ 2} = (univ : Set X) := eq_univ_of_forall hlow
  haveI : CompactSpace X := ⟨hcore ▸ hc⟩
  intro x y b
  have tail (f : Filter ℝ) [NeBot f]
      (hf : ∀ t : ℝ, Tendsto (t + ·) f f) (u : Set ℝ) (hu : u ∈ f) :
      p y ∈ closure ((fun t ↦ p (F t x)) '' u) := by
    obtain ⟨z, hz⟩ := nonempty_omegaLimit f F ({x} : Set X) (singleton_nonempty x)
    apply closure_minimal _ isClosed_closure (hd z y)
    rintro _ ⟨t, rfl⟩
    have htz := Flow.isInvariant_omegaLimit f F ({x} : Set X) hf t hz
    have hcl := omegaLimit_subset_closure_image2 f F ({x} : Set X) hu htz
    rw [image2_singleton_right] at hcl
    exact map_mem_closure hp hcl (by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hs, rfl⟩)
  exact ⟨tail atTop (fun t ↦ tendsto_atTop_add_const_left _ t tendsto_id) _ (Ici_mem_atTop b),
    tail atBot (fun t ↦ tendsto_atBot_add_const_left _ t tendsto_id) _ (Iic_mem_atBot b)⟩
