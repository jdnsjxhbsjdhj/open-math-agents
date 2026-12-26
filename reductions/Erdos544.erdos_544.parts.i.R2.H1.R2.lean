import OMAReductions.R_Erdos544_erdos_544_parts_i_R2

namespace OMA.R_Erdos544_erdos_544_parts_i_R2_H1_R2
open SimpleGraph Filter

/-- A pool of independent vertices with a small second factorial moment of
neighbourhood loads. A block may overestimate the neighbours in the pool.
Only vertices seeing at least two candidates contribute to the sum. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ᶠ k : ℕ in atTop, ∃ (n t : ℕ) (G : SimpleGraph (Fin n))
    (P : Finset (Fin n)) (B : Fin n → Finset (Fin n)),
    G.CliqueFree 3 ∧ Gᶜ.CliqueFree k ∧
    (∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj a b) ∧
    (∀ x a : Fin n, a ∈ P → G.Adj x a → a ∈ B x) ∧
    t * (P.card + ∑ x, (B x).card * ((B x).card - 1)) < P.card ^ 2 ∧
    classicalRamsey 3 k + d ≤ n + t + 3

/-- Finite packing bound for a block family. Join pairs covered by a block.
The sum bounds twice the edge count, so the Turán independence bound
gives more than t points meeting each block at most once. -/
def H2 : Prop :=
  ∀ (n t : ℕ) (P : Finset (Fin n)) (B : Fin n → Finset (Fin n)),
    t * (P.card + ∑ x, (B x).card * ((B x).card - 1)) < P.card ^ 2 →
    ∃ S : Finset (Fin n), S ⊆ P ∧ t < S.card ∧
      ∀ x : Fin n, ∀ a ∈ S, ∀ b ∈ S, a ∈ B x → b ∈ B x → a = b

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_i_R2.H1 := by
  classical
  intro pools pack d
  filter_upwards [pools d] with k hk
  obtain ⟨n,t,G,P,B,tri,small,ind,cover,budget,room⟩ := hk
  obtain ⟨S,sub,large,sep⟩ := pack n t P B budget
  let A := {x : Fin n // x ∈ S}
  let O := {x : Fin n // x ∉ S}
  let o := Fintype.card O
  let r := Fintype.card A
  let f : Fin r ≃ A := (Fintype.equivFin A).symm
  let e : Fin o ⊕ Fin r ≃ Fin n :=
    ((Equiv.sumCongr (Fintype.equivFin O).symm f).trans
      (Equiv.sumComm O A)).trans (Equiv.sumCompl (fun x => x ∈ S))
  have mem (a : Fin r) : e (.inr a) ∈ P := sub (f a).property
  let H := G.comap e.toEmbedding
  let emb : H ↪g G := SimpleGraph.Embedding.comap e.toEmbedding G
  refine ⟨o,r,H,tri.comap emb.isContained,
    small.comap (SimpleGraph.Embedding.complEquiv emb).isContained, ?_, ?_, ?_⟩
  · exact fun a b => ind _ (mem a) _ (mem b)
  · intro x a b ha hb
    apply Sum.inr.inj (α := Fin o)
    apply e.injective
    exact sep (e (.inl x)) _ (f a).property _ (f b).property
      (cover _ _ (mem a) ha) (cover _ _ (mem b) hb)
  · have hn : o + r = n := by simpa using Fintype.card_congr e
    have hr : r = S.card := Fintype.card_coe S
    omega

end OMA.R_Erdos544_erdos_544_parts_i_R2_H1_R2
