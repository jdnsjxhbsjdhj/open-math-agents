import OMAStatements.S_mo_361038
import Mathlib

-- Problem: mo-361038
-- Upstream: https://mathoverflow.net/questions/361038
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_361038 Set

theorem mono {E : Type*} {φ : Set E → Set E} (h : IsSurjectiveCech φ) (X Y) (s : X ⊆ Y) : φ X ⊆ φ Y := by
  have t : φ (X ∪ Y) = φ X ∪ φ Y := h.2.1 X Y
  grind [union_eq_self_of_subset_left s]

theorem fixed {E : Type*} {φ : Set E → Set E} (h : IsSurjectiveCech φ) (F) (L : List E) (l : ∀ a ∈ F, a ∈ L) : φ F = F := by
  obtain ⟨X, x⟩ : ∃ X, φ X = F := h.2.2 F
  have s : X ⊆ φ X := h.1 X
  by_cases e : X = F
  · grind
  have := fixed h X L (by grind)
  grind
termination_by F.ncard
decreasing_by exact ncard_lt_ncard (by grind) (L.finite_toSet.subset l)

theorem OMA.solution : type_of% @OMA.S_mo_361038.main := by
  refine ⟨fun _ E φ h => ⟨⟨h.1, fixed h _ [] (by tauto), h.2.1⟩, mono h, fun F ⟨L, l⟩ => fixed h F L fun a => (l a).1, fun ⟨L, l⟩ ⟨X, n⟩ => n (fixed h X L fun a _ => l a)⟩, fun _ E φ h ⟨X, n⟩ => ⟨fun i => ?_, fun i => ?_⟩, fun _ (φ : Set ℕ → Set ℕ) h ⟨(X : Set ℕ), n⟩ => ?_, fun d _ φ h X n => ?_, fun _ => ⟨fun X _ => ∃ a, X a, ⟨fun X a h => ⟨a, h⟩, by simp [emptySet]; rfl, fun _ _ => by simp [unionSet, exists_or]; rfl⟩, ⟨(· = 0), fun h => ?_⟩, by simp⟩⟩
  · obtain ⟨Y, rfl⟩ := h.2.2 X
    exact n (i Y)
  · have ⟨a, p, q⟩ := not_subset.1 fun t => n (Subset.antisymm t (h.1 X))
    have := h.2.1 X (· = a)
    rw [fixed h (· = a) [a] (by simp; tauto)] at this
    exact q (i (this.trans (union_eq_self_of_subset_right fun _ e => e ▸ p)) ▸ .inr rfl)
  · have ⟨a, p, q⟩ := not_subset.1 fun t => n (Subset.antisymm t (h.1 X))
    have c Y : IsCofinite Y → a ∉ φ (X \ Y) := fun ⟨L, l⟩ t => q (fixed h (X \ Y) L (fun b q => (l b).1 q.2) ▸ t).1
    refine ⟨fun Y => a ∉ φ (X \ Y), ⟨fun t => t (mono h _ _ (by exact fun i x => ⟨x, id⟩) p), c _ ⟨[], by simp [univSet]⟩, fun Y Z s p q => p (mono h _ _ (diff_subset_diff_right s) q), fun Y Z p q t => ?_⟩, c, ?_⟩
    · rw [show X \ interSet Y Z = unionSet (X \ Y) (X \ Z) from diff_inter, h.2.1] at t
      exact t.elim p q
    · obtain ⟨Z, rfl⟩ := h.2.2 X
      exact ⟨Zᶜ, fun t => q (mono h _ Z (fun b z => not_not.1 z.2) t), fun ⟨L, l⟩ => n (congrArg φ (fixed h Z L fun b z => (l b).1 (not_not.2 z)))⟩
  · obtain ⟨f, rfl, s⟩ := d _ (fun Y Z => φ Z = Y) h.2.2 X
    have t n : φ (f n) ≠ f n := by
      induction n with grind
    exact ⟨f, rfl, s, fun n => ⟨s n ▸ h.1 _, by grind⟩, fun n ⟨L, l⟩ => t n (fixed h _ L fun a => (l a).1)⟩
  · simpa using congrFun h 1
