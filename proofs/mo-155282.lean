import OMAStatements.S_mo_155282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_155282.main := by
  refine ⟨fun _ _ _ a _ _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun n =>
    ⟨⟨fun p => ⟨(@Fin.induction _ _ p.1 fun i x => a x (p.2 i), p.2), by simp⟩,
      fun x => (x.1.1 0, x.1.2), fun _ => rfl, fun ⟨⟨f, c⟩, e⟩ =>
        Subtype.ext (Prod.ext (funext (Fin.induction rfl fun i h => (congrArg (a · (c i)) h).trans (e i))) rfl)⟩⟩,
    fun _ f => ⟨fun _ => ⟨Quot.lift f fun x y h => by induction h <;> aesop, fun _ => rfl,
      fun _ h => funext (Quot.ind h)⟩, fun ⟨g, h, _⟩ p => by
        rw [← h, ← h]
        exact congrArg g (Quot.sound (.rel _ _ ⟨_, rfl⟩)).symm⟩, ?_⟩,
    fun _ _ _ _ _ _ ρ α _ _ _ P => ⟨⟨CategoryTheory.NatIso.ofComponents (fun _ => α ..),
      CategoryTheory.NatIso.ofComponents ρ, by simp [reassoc_of% P], ‹_›⟩, ⟨.refl _⟩, ⟨.refl _⟩,
      ⟨.refl _⟩⟩⟩ <;> simp [*]
