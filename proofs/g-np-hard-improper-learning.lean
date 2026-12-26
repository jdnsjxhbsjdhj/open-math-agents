import OMAStatements.S_g_np_hard_improper_learning

-- @kent234535's partial statement. The bounds here concern finite samples
-- and the reduction relation is unrestricted.
open OMA.S_g_np_hard_improper_learning

namespace SampleBounds

theorem partition {X : Type} (h c : Concept X) (xs : List X) :
    errorCount h c xs + agreeCount h c xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases e : h a = c a <;> simp only [errorCount, agreeCount, e, if_true,
      if_false, List.length_cons] <;> omega

theorem correct {X : Type} (h c : Concept X) (xs : List X) :
    ConsistentOn h c xs → errorCount h c xs = 0 := by
  induction xs with
  | nil => intro _; rfl
  | cons a xs ih =>
    intro hall
    have head := hall a (by simp)
    have tail : ConsistentOn h c xs := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp [errorCount, head, ih tail]

theorem pair {X : Type} [DecidableEq X] (xs : List X) (a : X) (ha : a ∉ xs) :
    ∃ f g : Concept X, (∀ x ∈ xs, f x = g x) ∧ f a ≠ g a := by
  refine ⟨fun _ => false, fun x => decide (x = a), ?_, by simp⟩
  intro x hx
  have ne : x ≠ a := fun e => ha (e ▸ hx)
  simp [ne]

end SampleBounds

theorem OMA.solution : type_of% @OMA.S_g_np_hard_improper_learning.main := by
  refine ⟨?_, ?_, SampleBounds.partition, SampleBounds.correct, SampleBounds.pair, ?_, ?_, ?_⟩
  · rintro X C A B h ⟨L, hL, hfit⟩
    exact ⟨L, fun s => h _ (hL s), hfit⟩
  · rintro X A B H h ⟨L, hL, hfit⟩
    exact ⟨L, hL, fun c hc => hfit c (h _ hc)⟩
  · exact fun _ => ⟨id, fun _ => Iff.rfl⟩
  · rintro α β γ A B C ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨fun x => g (f x), fun x => (hf x).trans (hg (f x))⟩
  · intro X inst xs a L ha
    obtain ⟨f, g, agree, diff⟩ := SampleBounds.pair xs a ha
    have same : xs.map (fun x => (x, f x)) = xs.map (fun x => (x, g x)) := by
      apply List.map_congr_left
      intro x hx
      rw [agree x hx]
    by_cases h : L (xs.map fun x => (x, f x)) a = f a
    · refine ⟨g, ?_⟩
      rw [← same, h]
      exact diff
    · exact ⟨f, h⟩
