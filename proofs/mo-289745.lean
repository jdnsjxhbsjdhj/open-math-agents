import OMAStatements.S_mo_289745
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_289745

theorem const_base {Base : (ℕ → Prop) → Prop} (h : BaseClosed Base) {Q : ℕ → Prop}
    (hQ : Base Q) (p : Prop) : Base (fun _ => p) := by
  obtain ⟨hn, ha, ho, -⟩ := h
  by_cases hp : p
  · have h1 := ho _ _ hQ (hn _ hQ)
    have e : (fun x => Q x ∨ ¬ Q x) = (fun _ => p) := by
      funext x; exact propext ⟨fun _ => hp, fun _ => em _⟩
    rwa [e] at h1
  · have h1 := ha _ _ hQ (hn _ hQ)
    have e : (fun x => Q x ∧ ¬ Q x) = (fun _ => p) := by
      funext x; exact propext ⟨fun h => absurd h.1 h.2, fun h => absurd h hp⟩
    rwa [e] at h1

theorem pi02 {Base : (ℕ → Prop) → Prop} (h : BaseClosed Base) {Q : ℕ → Prop}
    (hQ : Base Q) (P : ℕ → Prop) : IsPi02 Base P :=
  ⟨fun x _ _ => P x, fun x _ => const_base h hQ (P x), fun x => by simp⟩

theorem sigma02 {Base : (ℕ → Prop) → Prop} (h : BaseClosed Base) {Q : ℕ → Prop}
    (hQ : Base Q) (P : ℕ → Prop) : IsSigma02 Base P :=
  ⟨fun x _ _ => P x, fun x _ => const_base h hQ (P x), fun x => by simp⟩

theorem pi03 {Base : (ℕ → Prop) → Prop} (h : BaseClosed Base) {Q : ℕ → Prop}
    (hQ : Base Q) (P : ℕ → Prop) : IsPi03 Base P :=
  ⟨fun x _ _ _ => P x, fun x _ _ => const_base h hQ (P x), fun x => by simp⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_289745.main := by
  refine ⟨fun B h => ⟨?_, ?_⟩, fun B h => ⟨?_, ?_⟩, fun B h => ?_, fun B h P => ⟨?_, ?_⟩, ?_⟩
  · rintro P ⟨R, hR, -⟩
    exact pi03 h (hR 0 0) _
  · rintro P ⟨R, hR, -⟩
    exact pi03 h (hR 0 0) _
  · rintro P Q ⟨R, hR, -⟩ -
    exact pi02 h (hR 0 0) _
  · rintro P Q ⟨R, hR, -⟩ -
    exact pi03 h (hR 0 0 0) _
  · rintro P Q ⟨R, hR, -⟩ -
    exact pi03 h (hR 0 0 0) _
  · rintro ⟨R, hR, -⟩
    exact sigma02 h (hR 0 0) _
  · rintro ⟨R, hR, -⟩
    exact pi02 h (hR 0 0) _
  · intro C U hU hC
    obtain ⟨e, he⟩ := hU _ hC
    exact iff_not_self (he e).symm
