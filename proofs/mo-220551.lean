import OMAStatements.S_mo_220551

/-!
Source: https://mathoverflow.net/questions/220551
Credit: @Kay0k1

At a repeat point the intersection of the measures does not change, and the poset sees only this
intersection.
-/

namespace OMA.S_mo_220551

open Cardinal

lemma meas_iff {S : Type} {U : Ordinal.{0} → Ultrafilter S} {lam η : Ordinal.{0}}
    (h : Repeat U lam η) (A : Set S) : Meas U η A ↔ Meas U lam A := by
  constructor
  · intro hA β hβ
    by_contra hn
    obtain ⟨γ, hγ, h1⟩ := h.2 Aᶜ β hβ (Ultrafilter.compl_mem_iff_notMem.2 hn)
    exact Ultrafilter.compl_mem_iff_notMem.1 h1 (hA γ hγ)
  · exact fun hA β hβ => hA β (hβ.trans h.1)

lemma tail {S : Type} {U : Ordinal.{0} → Ultrafilter S} {lam : Ordinal.{0}}
    (h : #(Set S) < lam.cof) : ∃ γ < lam, ∀ δ, γ ≤ δ → δ < lam → Repeat U lam δ := by
  classical
  have h0 : 0 < lam := by
    rw [pos_iff_ne_zero]
    rintro rfl
    simp at h
  let f : Set S → Ordinal.{0} := fun A =>
    if hA : ∃ β < lam, A ∈ U β then hA.choose else 0
  have hf : ∀ A, f A < lam := fun A => by
    by_cases hA : ∃ β < lam, A ∈ U β
    · simp only [f, hA, dif_pos]; exact hA.choose_spec.1
    · simp only [f, hA, dif_neg, not_false_eq_true]; exact h0
  have hs : (⨆ A, f A) < lam := Ordinal.iSup_lt_of_lt_cof h hf
  have hl : Order.IsSuccLimit lam := by
    have h2 : ℵ₀ ≤ lam.cof := by
      by_contra hlt
      push Not at hlt
      rcases Ordinal.zero_or_succ_or_isSuccLimit lam with rfl | ⟨a, rfl⟩ | h3
      · simp at h
      · have h4 : (1 : Cardinal) ≤ #(Set S) := Cardinal.one_le_iff_ne_zero.2 (Cardinal.mk_ne_zero _)
        rw [Ordinal.cof_succ] at h
        exact absurd h (not_lt.2 h4)
      · exact absurd (Ordinal.aleph0_le_cof.2 h3) (not_le.2 hlt)
    exact Ordinal.aleph0_le_cof.1 h2
  refine ⟨Order.succ (⨆ A, f A), hl.succ_lt hs, fun δ h1 h2 => ⟨h2, fun A β hβ hA => ?_⟩⟩
  have hex : ∃ β < lam, A ∈ U β := ⟨β, hβ, hA⟩
  refine ⟨f A, lt_of_le_of_lt (Ordinal.le_iSup f A) (Order.succ_le_iff.1 h1), ?_⟩
  simp only [f, hex, dif_pos]
  exact hex.choose_spec.2

lemma le_refl' {R : System} {U : Ordinal.{0} → Ultrafilter R.S} {lam : Ordinal.{0}}
    (p : Cond R U lam) (T : Set R.S) (hT : T ⊆ p.top) (h : Meas U lam T) :
    Le ⟨p.lower, T, p.sorted, p.meas, h⟩ p :=
  ⟨fun b hb => ⟨b.2, subset_rfl, hb⟩, hT, fun a ha h => absurd rfl (h a ha)⟩

end OMA.S_mo_220551

open OMA.S_mo_220551 in
theorem OMA.solution : type_of% @OMA.S_mo_220551.main := by
  intro R κ lam U hU
  refine ⟨?_, ?_, tail, ?_, ?_, ?_⟩
  · intro γ δ h hγδ hδ
    refine ⟨hδ, fun A β hβ hA => ?_⟩
    obtain ⟨γ', h1, h2⟩ := h.2 A β hβ hA
    exact ⟨γ', h1.trans_le hγδ, h2⟩
  · intro η hη γ hγ
    constructor
    · intro h
      refine ⟨hγ.trans hη.1, fun A β hβ hA => ?_⟩
      obtain ⟨β', h1, h2⟩ := hη.2 A β hβ hA
      exact h.2 A β' h1 h2
    · exact fun h => ⟨hγ, fun A β hβ hA => h.2 A β (hβ.trans hη.1) hA⟩
  · intro η hη
    refine ⟨⟨fun p => ⟨p.lower, p.top, p.sorted, p.meas, (meas_iff hη _).1 p.meas_top⟩,
      fun p => ⟨p.lower, p.top, p.sorted, p.meas, (meas_iff hη _).2 p.meas_top⟩,
      fun p => rfl, fun p => rfl⟩, fun p => ⟨rfl, rfl⟩, fun p q => Iff.rfl⟩
  · intro A hA p
    have hT : Meas U lam (p.top ∩ A) := fun β hβ => Filter.inter_mem (p.meas_top β hβ) (hA β hβ)
    refine ⟨⟨p.lower, p.top ∩ A, p.sorted, p.meas, hT⟩, le_refl' p _ Set.inter_subset_left hT, rfl, ?_⟩
    intro r hr a ha hab
    rcases hr.2.2 a ha (fun b hb h => (hab b hb).ne (by rw [h])) with ⟨b, hb, h1, -⟩ | h
    · exact absurd h1 (not_lt.2 (hab b hb).le)
    · exact h.2.1.2
  · intro A hA p ξ hξ
    unfold Meas at hA
    push Not at hA
    obtain ⟨β, hβ, hAβ⟩ := hA
    have h1 : Aᶜ ∈ U β := Ultrafilter.compl_mem_iff_notMem.2 hAβ
    have h2 : {s | Meas (R.ms s) (R.len s) p.top} ∈ U β :=
      hU.coh β hβ _ fun β' hβ' => p.meas_top β' (hβ'.trans hβ)
    have h3 : {s | ∀ b ∈ p.lower, R.ord b.1 < R.ord s} ∈ U β := by
      have : ∀ l : List (R.S × Set R.S), {s | ∀ b ∈ l, R.ord b.1 < R.ord s} ∈ U β := by
        intro l
        induction l with
        | nil => exact Filter.mem_of_superset Filter.univ_mem fun s _ b hb => by cases hb
        | cons b l ih =>
          refine Filter.mem_of_superset (Filter.inter_mem (hU.large β hβ _ (hU.bdd b.1)) ih) ?_
          rintro s ⟨hs1, hs2⟩ c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hs1
          · exact hs2 c hc
      exact this _
    obtain ⟨s, ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩ := (U β).neBot.nonempty_of_mem
      (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem h1 h2) h3)
        (hU.large β hβ ξ hξ)) (p.meas_top β hβ))
    refine ⟨⟨p.lower ++ [(s, p.top)], p.top, ?_, ?_, p.meas_top⟩, ⟨?_, subset_rfl, ?_⟩,
      (s, p.top), by simp, hs4, hs1⟩
    · rw [List.pairwise_append]
      refine ⟨p.sorted, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      exact hs3 a ha
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact p.meas a ha
      · rw [List.mem_singleton] at ha
        subst ha
        exact hs2
    · exact fun b hb => ⟨b.2, subset_rfl, List.mem_append_left _ hb⟩
    · intro a ha hn
      rcases List.mem_append.1 ha with ha | ha
      · exact absurd rfl (hn a ha)
      · rw [List.mem_singleton] at ha
        subst ha
        exact Or.inr ⟨fun c hc => not_lt.2 (hs3 c hc).le, hs5, subset_rfl⟩
