import OMAStatements.S_mo_373973

open MeasureTheory

namespace OMA.P373973

lemma bound (f : ℝ → ℝ) (s : Set ℝ) (hf : ConcaveOn ℝ s f) (a b c : ℝ) (ha : a ∈ s) (hc : c ∈ s)
    (hab : a < b) (hbc : b ≤ c) (h0 : 0 ≤ f c) (h : f b < f a) :
    c ≤ b + f b * (b - a) / (f a - f b) := by
  have hd : 0 < f a - f b := by linarith
  have key : (c - b) * (f a - f b) ≤ f b * (b - a) := by
    rcases eq_or_lt_of_le hbc with rfl | hbc
    · simp; exact mul_nonneg h0 (by linarith)
    · have := hf.slope_anti_adjacent ha hc hab hbc
      rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hab.le)]
  have : c - b ≤ f b * (b - a) / (f a - f b) := (le_div_iff₀ hd).2 key
  linarith

lemma mono (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) (h0 : ∀ x, 0 ≤ x → 0 ≤ f x) :
    MonotoneOn f (Set.Ici 0) := by
  intro a ha b hb hab
  by_contra h
  push Not at h
  have ha' : (0:ℝ) ≤ a := ha
  have hlt : a < b := lt_of_le_of_ne hab (by rintro rfl; exact lt_irrefl _ h)
  set c := max b (b + f b * (b - a) / (f a - f b) + 1)
  have hbc : b ≤ c := le_max_left _ _
  have hc : (0:ℝ) ≤ c := le_trans hb hbc
  have := bound f _ hf a b c ha hc hlt hbc (h0 c hc) h
  have := le_max_right b (b + f b * (b - a) / (f a - f b) + 1)
  linarith

end OMA.P373973

open OMA.P373973 in
theorem OMA.solution : type_of% @OMA.S_mo_373973.main := by
  refine ⟨mono, ?_, ?_, ?_⟩
  · intro X _ μ f hf h0 hint a ha b hb hab
    refine integral_mono (hint a ha) (hint b hb) (fun p => ?_)
    exact pow_le_pow_left₀ (h0 p a ha) (mono (f p) (hf p) (h0 p) ha hb hab) 2
  · intro T hT
    refine ⟨fun x => T - x, ?_, ?_, ?_⟩
    · exact (concaveOn_const T (convex_Ico 0 T)).sub (convexOn_id (convex_Ico 0 T))
    · intro x hx; have := hx.2; linarith
    · intro x _ y _ h; simp only; linarith
  · intro f L a b hf h0 ha hab hbL h
    have hL : (0:ℝ) ≤ L := by linarith
    exact bound f _ hf a b L ⟨ha, by linarith⟩ ⟨hL, le_rfl⟩ hab hbL (h0 L ⟨hL, le_rfl⟩) h
