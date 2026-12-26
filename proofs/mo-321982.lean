import OMAStatements.S_mo_321982

-- Problem: Jones' lemma (MathOverflow 321982)
-- Upstream: formal-conjectures statements/mo-321982.lean (declaration OMA.S_mo_321982.main)
-- Credit: @yhay81
-- Every subset A of the closed discrete set D is closed, so normality separates A from D \ A by
-- disjoint open sets U_A, V_A. A ↦ U_A ∩ Q (Q a countable dense set) is injective, so
-- 2^#D ≤ 2^ℵ₀; if D were uncountable then 2^ℵ₁ ≤ 2^#D ≤ 2^ℵ₀.

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_321982.main := by
  intro X _ _ _ hcard D hD _
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense X
  have hcl : ∀ A : Set D, IsClosed ((↑) '' A : Set X) := fun A => (isClosed_discrete A).trans hD
  choose U V hU hV hAU hAV hUV using fun A => normal_separation (hcl A) (hcl Aᶜ) ((Set.disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right)
  let Φ : Set D → Set Q := fun A => {q | ↑q ∈ U A}
  have key : ∀ A B, Φ A ⊆ Φ B → A ⊆ B := fun A B h a ha => by_contra fun hb => by
    obtain ⟨q, hq1, hq2⟩ := hQd.inter_open_nonempty _ ((hU A).inter (hV B)) ⟨a, hAU A ⟨a, ha, rfl⟩, hAV B ⟨a, hb, rfl⟩⟩
    exact Set.disjoint_left.1 (hUV B) (h (a := ⟨q, hq2⟩) hq1.1) hq1.2
  have := mk_le_of_injective (f := Φ) fun A B h => (key A B h.le).antisymm (key B A h.ge)
  rw [mk_set, mk_set] at this
  exact le_aleph0_iff_set_countable.1 (not_lt.1 fun h => hcard.2 ((power_le_power_left two_ne_zero (aleph_one_le_iff.2 h)).trans
    (this.trans (power_le_power_left two_ne_zero (le_aleph0_iff_set_countable.2 hQc)))))
