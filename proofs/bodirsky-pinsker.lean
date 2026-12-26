import OMAStatements.S_bodirsky_pinsker
import Mathlib.Data.Fin.Tuple.Basic

-- Algebraic CSP core in @kent234535's statement. Projection is included
-- separately below, as described in the statement's documentation.
open OMA.S_bodirsky_pinsker

namespace CSPCore

theorem transport {σ : Signature} {A B C : RelStruct σ}
    {g : B.carrier → C.carrier} (hg : IsHom B C g) : inCSP B A → inCSP C A := by
  rintro ⟨f, hf⟩
  exact ⟨fun a => g (f a), fun s t h => hg s _ (hf s t h)⟩

theorem project {D : Type} {k m : Nat} {p : (Fin k → D) → D}
    {R : (Fin (m+1) → D) → Prop} (hp : Preserves k (m+1) p R) :
    Preserves k m p (fun t => ∃ x, R (Fin.snoc t x)) := by
  intro rows h
  let w : Fin k → D := fun i => Classical.choose (h i)
  have full := hp (fun i => Fin.snoc (rows i) (w i)) (fun i => Classical.choose_spec (h i))
  refine ⟨p w, ?_⟩
  have comm : Fin.snoc (α := fun _ : Fin (m+1) => D)
        (fun j => p (fun i => rows i j)) (p w) =
      (fun j => p (fun i => Fin.snoc (α := fun _ : Fin (m+1) => D) (rows i) (w i) j)) := by
    funext j
    cases j using Fin.lastCases with
    | last => simp
    | cast i => simp
  rw [comm]
  exact full

theorem unary {Sym : Type} (A B : UnaryStruct Sym) :
    (∃ f, IsUnaryHom A B f) ↔
    ∀ a : A.carrier, ∃ d : B.carrier, ∀ s : Sym, A.rel s a → B.rel s d := by
  constructor
  · rintro ⟨f, hf⟩ a
    exact ⟨f a, fun s => hf s a⟩
  · intro h
    exact ⟨fun a => Classical.choose (h a), fun s a => Classical.choose_spec (h a) s⟩

end CSPCore

theorem OMA.solution : type_of% @OMA.S_bodirsky_pinsker.main := by
  refine ⟨?_, ?_, ?_, ?_, CSPCore.unary⟩
  · rintro σ B C A ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    exact ⟨CSPCore.transport hf, CSPCore.transport hg⟩
  · intro D k m p R S hR hS rows h
    exact ⟨hR rows (fun i => (h i).1), hS rows (fun i => (h i).2)⟩
  · intro D k m p i j rows h
    exact congrArg p (funext h)
  · intro σ B A c h
    exact ⟨fun _ => c, fun s _ _ => h s⟩
