import OMAStatements.S_mo_356720
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_356720

variable {Div : Type} [AddCommGroup Div] (S : RiemannRochSystem Div)

lemma shift {E X D : Div} : S.linEq (E - D) X ↔ S.linEq E (X + D) := by
  constructor
  · intro h
    have := S.linEq_add h (S.linEq_refl D)
    rwa [sub_add_cancel] at this
  · intro h
    have := S.linEq_add h (S.linEq_refl (-D))
    rwa [← sub_eq_add_neg, add_neg_cancel_right] at this

lemma pos {D : Div} (h : S.deg D = (S.g : ℤ)) : 1 ≤ S.h0 D := by
  have := S.riemann_roch D
  omega

lemma uniq {X D : Div} (hd : S.deg (X + D) = (S.g : ℤ)) (h : S.h0 (X + D) = 1) :
    ∃! E : Div, S.eff E ∧ S.deg E = (S.g : ℤ) ∧ S.linEq (E - D) X := by
  obtain ⟨E, hE, hl⟩ := (S.exists_eff_iff _).1 h.ge
  refine ⟨E, ⟨hE, (S.linEq_deg hl).trans hd, (shift S).2 hl⟩, ?_⟩
  rintro F ⟨hF, -, hFl⟩
  exact S.unique_eff_of_h0_one _ h hF ((shift S).1 hFl) hE hl

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_356720.main := by
  intro Div _ S D₀ h₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD
    have hd : S.deg (D + D₀) = (S.g : ℤ) := by rw [map_add]; omega
    have hp := pos S hd
    obtain ⟨E, hE, hl⟩ := (S.exists_eff_iff _).1 hp
    exact ⟨hp, E, hE, (S.linEq_deg hl).trans hd, (shift S).2 hl⟩
  · intro E₁ E₂ h₁ h₂ h
    constructor
    · intro hl
      have h3 := (shift S).1 hl
      rw [sub_add_cancel] at h3
      exact S.unique_eff_of_h0_one _ h h₁ (S.linEq_refl _) h₂ (S.linEq_symm h3)
    · rintro rfl
      exact S.linEq_refl _
  · intro E₁ E₂ _ d₁ _ d₂
    have hd : S.deg (E₁ + E₂ - D₀) = (S.g : ℤ) := by rw [map_sub, map_add]; omega
    refine ⟨pos S hd, fun h => ?_⟩
    have e : E₁ + E₂ - D₀ = ((E₁ - D₀) + (E₂ - D₀)) + D₀ := by abel
    rw [e] at hd h
    exact uniq S hd h
  · intro E _ d
    have hd : S.deg (D₀ + D₀ - E) = (S.g : ℤ) := by rw [map_sub, map_add]; omega
    refine ⟨pos S hd, fun h => ?_⟩
    have e : D₀ + D₀ - E = -(E - D₀) + D₀ := by abel
    rw [e] at hd h
    exact uniq S hd h
  · intro D₁ d₁ E _ d h
    have hd : S.deg (E + D₁ - D₀) = (S.g : ℤ) := by rw [map_sub, map_add]; omega
    have e : E + D₁ - D₀ = (E - D₀) + D₁ := by abel
    rw [e] at hd h
    exact uniq S hd h
  · intro D₁ _ E E' hE _ h hl
    refine ⟨S.linEq_symm hl, fun F hF hFl => ?_⟩
    have h3 := (shift S).1 (S.linEq_trans hFl hl)
    rw [sub_add_cancel] at h3
    exact S.unique_eff_of_h0_one _ h hF h3 hE (S.linEq_refl _)
  · intro D hD
    have hk : S.h0 (S.K - D) = 0 := S.h0_neg_deg (by rw [map_sub, S.deg_K]; omega)
    have := S.riemann_roch D
    rw [hk] at this
    exact ⟨hk, by simpa using this⟩
