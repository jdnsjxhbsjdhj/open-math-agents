import OMAStatements.S_mo_417323
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_417323 Function Cardinal Set

lemma inter3 {κ : Ordinal.{0}} {P U : Set (Set Ordinal.{0})} (w : Witness κ P U)
    {X Y Z : Set Ordinal.{0}} (hX : X ∈ U) (hY : Y ∈ U) (hZ : Z ∈ U) :
    ∃ x, x ∈ X ∧ x ∈ Y ∧ x ∈ Z := by
  obtain ⟨x, hx⟩ := w.complete (fun n => if n = 0 then X else if n = 1 then Y else Z) (by
    intro n
    split_ifs <;> assumption)
  rw [mem_iInter] at hx
  exact ⟨x, by simpa using hx 0, by simpa using hx 1, by simpa using hx 2⟩

lemma club_mem {κ : Ordinal.{0}} {P U : Set (Set Ordinal.{0})} (w : Witness κ P U)
    (h0 : 0 < κ) {C : Set Ordinal.{0}} (hC : Club κ C) (hP : C ∈ P) : C ∈ U := by
  let φ : Fm := .neg (.all 2 (.neg (.and (.mem 2 0) (.and (.lt 0 2) (.lt 2 1)))))
  have hs : ∀ ξ x : Ordinal.{0},
      Sat κ (fun _ => C) φ (update (update (fun _ => 0) 0 ξ) 1 x) ↔
        ∃ γ < κ, γ ∈ C ∧ ξ < γ ∧ γ < x := by
    intro ξ x
    simp [φ, Sat, update]
  have hn := w.normal φ (fun _ => C) (fun _ => 0) 0 1 (by decide) (fun _ => hP) (fun _ => h0) (by
    intro ξ hξ
    obtain ⟨γ, hγ, hlt⟩ := hC.2.1 ξ hξ
    refine w.up _ (w.tail γ (hC.1 hγ)) _ ?_ ?_
    · exact w.definable φ (fun _ => C) (update (fun _ => 0) 0 ξ) 1 (fun _ => hP) (by
        intro n
        by_cases hn : n = 0
        · subst hn; simpa using hξ
        · simpa [update, hn] using h0)
    · intro x hx
      exact ⟨hx.2, (hs ξ x).2 ⟨γ, hC.1 hγ, hγ, hlt, hx.1⟩⟩)
  rcases w.ultra C hP with h | h
  · exact h
  · obtain ⟨x, hx1, hx2, hx3⟩ := inter3 w hn (w.tail 0 h0) h
    refine absurd (hC.2.2 x hx1.1 hx2.1.ne' ?_) hx3.2
    intro ξ hξ
    obtain ⟨γ, -, h1, h2⟩ := (hs ξ x).1 (hx1.2 ξ hξ)
    exact ⟨γ, h1, h2⟩

lemma rank_stat {α β κ : Ordinal.{0}} (h : Rank α κ) (hβ : β < α) :
    Stationary κ (Rank β) := by
  rw [Rank] at h
  intro C hC
  obtain ⟨P, U, w, hP, X, hX, hr⟩ := h.2 β hβ C hC.1
  have hU := club_mem w (lt_of_le_of_lt zero_le h.1.1) hC hP
  obtain ⟨x, h1, h2, -⟩ := inter3 w hU hX hX
  exact ⟨x, h1, hr x h2⟩

lemma rank_mahlo (α : Ordinal.{0}) : ∀ κ, Rank α κ → MahloRamsey α κ := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro κ h
    have h' := h
    rw [Rank] at h'
    rw [MahloRamsey]
    refine ⟨h'.1, fun β hβ C hC => ?_⟩
    obtain ⟨ξ, h1, h2⟩ := rank_stat h hβ C hC
    exact ⟨ξ, h1, ih β hβ ξ h2⟩

lemma rank_ex {α κ : Ordinal.{0}} (h : Rank (α + 1) κ) : ∃ ξ < κ, MahloRamsey α ξ := by
  rw [Rank] at h
  obtain ⟨P, U, w, -, X, hX, hr⟩ := h.2 α (Order.lt_add_one_iff.2 le_rfl) ∅ (empty_subset _)
  obtain ⟨x, h1, -, -⟩ := inter3 w hX hX hX
  exact ⟨x, w.sub X (w.ultra_sub hX) h1, rank_mahlo α x (hr x h1)⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_417323.main := by
  refine ⟨OMA_Helpers.rank_mahlo, fun α κ h => ⟨OMA_Helpers.rank_stat h
    (Order.lt_add_one_iff.2 le_rfl), OMA_Helpers.rank_ex h⟩, fun α κ _ hn h => ?_⟩
  obtain ⟨ξ, h1, h2⟩ := OMA_Helpers.rank_ex h
  exact hn ξ h1 h2
