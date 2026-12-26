import Mathlib

namespace OMA.S_mo_402194

/- Rigidity in the finite p-group case. Only the two tests P = G,H are needed, even forgetting the outer action. A nonzero basis vector survives each module equivalence, giving mutual embeddings and hence a group isomorphism. The basis is the quotient of embeddings by target conjugation. No stable homotopy comparison for general finite groups. -/
abbrev Emb (P G : Type) [Group P] [Group G] :=
  {f : P →* G // Function.Injective f}

def Classes (P G : Type) [Group P] [Group G] :=
  Quot (fun f g : Emb P G => ∃ a : G, ∀ x, g.val x = a * f.val x * a⁻¹)

def Test (k P G H : Type) [Field k] [Group P] [Group G] [Group H] :=
  Nonempty ((Classes P G →₀ k) ≃ₗ[k] (Classes P H →₀ k))

theorem main : ∀ (k G H : Type) [Field k] [Group G] [Group H] [Finite G] [Finite H],
    Test k G G H → Test k H G H → Nonempty (G ≃* H) := by sorry

end OMA.S_mo_402194
