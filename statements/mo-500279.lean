import Mathlib

namespace OMA.S_mo_500279

open Topology

/-- Open embeddings, with the compact open topology. -/
abbrev Emb (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Type :=
  {g : C(X, Y) // IsOpenEmbedding g}

/-- The disjoint union of m copies of the disk D. -/
abbrev Disks (m : ℕ) (D : Type) : Type := Σ _ : Fin m, D

/-- A space of embeddings between disjoint unions of disks is the disjoint union, over the maps
f of component sets, of the products over the target disks of the multi embedding spaces. -/
theorem main :
    ∀ (D : Type) [TopologicalSpace D] [ConnectedSpace D],
      ∃ e : ∀ m k : ℕ, Emb (Disks m D) (Disks k D) ≃
          Σ f : Fin m → Fin k, ∀ j : Fin k, Emb (Σ _ : {i // f i = j}, D) D,
        (∀ m k (g : Emb (Disks m D) (Disks k D)) (i : Fin m) (x : D),
          g.1 ⟨i, x⟩ = ⟨(e m k g).1 i, ((e m k g).2 ((e m k g).1 i)).1 ⟨⟨i, rfl⟩, x⟩⟩) ∧
        (∀ m k (f : Fin m → Fin k), IsOpen {g : Emb (Disks m D) (Disks k D) | (e m k g).1 = f}) ∧
        (∀ m k n (g : Emb (Disks m D) (Disks k D)) (g' : Emb (Disks k D) (Disks n D))
          (h : Emb (Disks m D) (Disks n D)), (∀ z, h.1 z = g'.1 (g.1 z)) →
          (e m n h).1 = (e k n g').1 ∘ (e m k g).1) := by
  sorry

end OMA.S_mo_500279
