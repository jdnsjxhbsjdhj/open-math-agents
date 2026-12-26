import OMAStatements.S_mo_336612
import Mathlib

open OMA.S_mo_336612

namespace OMA_Helpers

theorem lim_club {κ : Cardinal.{0}} (hr : κ.IsRegular) (hu : Cardinal.aleph0 < κ)
    {C : Set Ordinal.{0}} (hC : IsClubIn κ.ord C) :
    IsClubIn κ.ord {α | α ∈ C ∧ Order.IsSuccLimit α} := by
  refine ⟨fun β hβ => ?_, fun α ha hl h => ⟨hC.2 α ha hl fun b hb => ?_, hl⟩⟩
  · choose! g hg using hC.1
    let f : ℕ → Ordinal.{0} := fun n => g^[n] (g β)
    have hs : ∀ n, f (n + 1) = g (f n) := fun n => Function.iterate_succ_apply' g n _
    have hf : ∀ n, f n < κ.ord := by
      intro n
      induction n with
      | zero => exact (hg β hβ).2.2
      | succ n ih => rw [hs]; exact (hg _ ih).2.2
    have hfC : ∀ n, f n ∈ C := by
      intro n
      cases n with
      | zero => exact (hg β hβ).1
      | succ n => rw [hs]; exact (hg _ (hf n)).1
    have hlt : ∀ n, f n < f (n + 1) := fun n => by rw [hs]; exact (hg _ (hf n)).2.1
    have hb : BddAbove (Set.range f) := ⟨κ.ord, by rintro _ ⟨n, rfl⟩; exact (hf n).le⟩
    have hfs : ∀ n, f n < ⨆ n, f n := fun n => (hlt n).trans_le (le_ciSup hb (n + 1))
    have hsup : (⨆ n, f n) < κ.ord := by
      apply Ordinal.iSup_lt_ord_lift _ hf
      simpa [hr.cof_eq] using hu
    have hap : ∀ b < ⨆ n, f n, ∃ n, b < f n := fun b hb' => exists_lt_of_lt_ciSup hb'
    have hlim : Order.IsSuccLimit (⨆ n, f n) := by
      refine ⟨fun hm => ?_, fun b hb' => ?_⟩
      · exact absurd (hfs 0) hm.not_lt
      · obtain ⟨n, hn⟩ := hap b hb'.lt
        exact hb'.2 hn (hfs n)
    refine ⟨⨆ n, f n, ⟨hC.2 _ hsup hlim fun b hb' => ?_, hlim⟩, (hg β hβ).2.1.trans (hfs 0), hsup⟩
    obtain ⟨n, hn⟩ := hap b hb'
    exact ⟨f n, hfC n, hn, hfs n⟩
  · obtain ⟨γ, h1, h2⟩ := h b hb
    exact ⟨γ, h1.1, h2⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_336612.main := by
  classical
  intro κ hr hu ⟨D, hD⟩ A hA
  let e : Ordinal.{0} → Ordinal.{0} → Bool := fun α γ => decide (γ ∈ D α)
  refine ⟨fun α => if EvEq (A α) α (e α) true then false else true, fun d => ?_⟩
  have key : IsStationaryIn κ.ord {α | α < κ.ord ∧ Order.IsSuccLimit α ∧
      ¬ EvEq (A α) α d (if EvEq (A α) α (e α) true then false else true)} := by
    intro C hC
    obtain ⟨α, ⟨hα, hX⟩, hαC, hl⟩ := hD {γ | d γ = true} _ (OMA_Helpers.lim_club hr hu hC)
    obtain ⟨hsub, hub⟩ := hA α hα hl
    have hde : ∀ γ ∈ A α, d γ = e α γ := by
      intro γ hγ
      have h1 : γ < α := hsub hγ
      have h2 : γ ∈ D α ↔ d γ = true := by rw [← hX]; simp [h1]
      simp only [e, h2]
      simp
    refine ⟨α, ⟨hα, hl, ?_⟩, hαC⟩
    split_ifs with h
    · rintro ⟨b, hb, h1⟩
      obtain ⟨b', hb', h2⟩ := h
      obtain ⟨γ, hγ, hm⟩ := hub (max b b') (max_lt hb hb')
      have h3 := h1 γ hγ ((le_max_left _ _).trans hm)
      have h4 := h2 γ hγ ((le_max_right _ _).trans hm)
      rw [hde γ hγ, h4] at h3
      cases h3
    · rintro ⟨b, hb, h1⟩
      exact h ⟨b, hb, fun γ hγ hle => (hde γ hγ).symm.trans (h1 γ hγ hle)⟩
  refine ⟨key, ?_⟩
  rintro ⟨C, hC, h⟩
  obtain ⟨α, ⟨h1, h2, h3⟩, h4⟩ := key C hC
  exact h3 (h α h4 h1 h2)
