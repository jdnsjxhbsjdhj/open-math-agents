import OMAReductions.R_oeis_a058914_R1

-- Credit: @erubboli

namespace OMA.R_oeis_a058914_R1_H2_R2

open Set

/-- Negative displacement occurs arbitrarily close on the left. -/
def H1 : Prop := ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    (∀ x ∈ Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2) →
    (∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) →
    ∀ x ∈ Ioo (0 : ℝ) (1/2), f x = x → ∀ a : ℝ, 0 < a → a < x →
      ∃ r : ℚ, a < (r : ℝ) ∧ (r : ℝ) < x ∧ f r < r

/-- Positive displacement occurs arbitrarily close on the right. -/
def H2 : Prop := ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    (∀ x ∈ Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2) →
    (∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) →
    ∀ x ∈ Ioo (0 : ℝ) (1/2), f x = x → ∀ b : ℝ, x < b → b < 1/2 →
      ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < b ∧ (r : ℝ) < f r

/-- A positive sample after one zero and a negative sample just before the next
force an earlier zero. Taking a minimum avoids assuming the zeros are isolated. -/
lemma no_pair {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hl : ∀ x ∈ Ioo (0 : ℝ) (1/2), f x = x → ∀ a : ℝ, 0 < a → a < x →
      ∃ r : ℚ, a < (r : ℝ) ∧ (r : ℝ) < x ∧ f r < r)
    (hr : ∀ x ∈ Ioo (0 : ℝ) (1/2), f x = x → ∀ b : ℝ, x < b → b < 1/2 →
      ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < b ∧ (r : ℝ) < f r)
    {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) (fx : f x = x)
    (hy : y ∈ Ioo (0 : ℝ) (1/2)) (fy : f y = y) (hxy : x < y) : False := by
  obtain ⟨r, hxr, hry, hpos⟩ := hr x hx fx y hxy hy.2
  have hr0 := hx.1.trans hxr
  let g (t : ℝ) := f t - t
  have hg : ContinuousOn g (Icc (r : ℝ) y) :=
    (hc.mono (Icc_subset_Icc hr0.le (by linarith [hy.2]))).sub continuousOn_id
  let Z := Icc (r : ℝ) y ∩ g ⁻¹' {0}
  have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z, hz, least⟩ := hZ.exists_isLeast ⟨y, ⟨hry.le, le_rfl⟩, sub_eq_zero.mpr fy⟩
  have fz : f z = z := sub_eq_zero.mp (show g z = 0 from hz.2)
  have hrz : (r : ℝ) < z := lt_of_le_of_ne hz.1.1 (by rintro h; subst z; exact hpos.ne fz.symm)
  obtain ⟨s, hrs, hsz, hneg⟩ := hl z ⟨hr0.trans hrz, hz.1.2.trans_lt hy.2⟩ fz r hr0 hrz
  have hsy := hsz.le.trans hz.1.2
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hrs.le
    (hg.mono (Icc_subset_Icc le_rfl hsy)) (show (0 : ℝ) ∈ Icc (g s) (g r) from
      ⟨sub_nonpos.mpr hneg.le, sub_nonneg.mpr hpos.le⟩)
  exact (hw.2.trans_lt hsz).not_ge (least (show w ∈ Z from ⟨⟨hw.1, hw.2.trans hsy⟩, hw0⟩))

theorem main : H1 → H2 → OMA.R_oeis_a058914_R1.H2 := by
  intro left right f hc he hs
  have unique : ∃ u : ℝ, ∀ x ∈ Ioo (0 : ℝ) (1/2), f x = x → x = u := by
    by_cases h : ∃ x ∈ Ioo (0 : ℝ) (1/2), f x = x
    · obtain ⟨u, hu, fu⟩ := h
      refine ⟨u, fun x hx fx ↦ ?_⟩
      rcases lt_trichotomy x u with hxu | hxu | hxu
      · exact (no_pair hc (left f hc he hs) (right f hc he hs) hx fx hu fu hxu).elim
      · exact hxu
      · exact (no_pair hc (left f hc he hs) (right f hc he hs) hu fu hx fx hxu).elim
    · exact ⟨0, fun x hx fx ↦ (h ⟨x, hx, fx⟩).elim⟩
  obtain ⟨u, hu⟩ := unique
  have cover : {x ∈ Icc (0 : ℝ) 1 | f x = x} ⊆ ({0, 1/2, 1, u, 1-u} : Set ℝ) := by
    rintro x ⟨hx, fx⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    by_cases h0 : x = 0
    · exact Or.inl h0
    by_cases h1 : x = 1
    · exact Or.inr (Or.inr (Or.inl h1))
    rcases lt_trichotomy x (1/2) with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hu x ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), h⟩ fx))))
    · exact Or.inr (Or.inl h)
    · have hfix : f (1-x) = 1-x := by rw [hs x hx, fx]
      have hu' := hu (1-x) ⟨by linarith [lt_of_le_of_ne hx.2 h1], by linarith⟩ hfix
      exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
  apply (encard_le_encard cover).trans
  refine (encard_insert_le _ _).trans ?_
  refine (add_le_add_left (encard_insert_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (encard_insert_le _ _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (encard_insert_le _ _) _) _) _).trans ?_
  norm_num

end OMA.R_oeis_a058914_R1_H2_R2
