-- Credit: @GusEllerm
import OMAReductions.R_mo_486735_R1_H2_R1
import Mathlib

namespace OMA.P_mo_486735_R1_H2_R1_H1

open Set OMA.S_mo_486735

private def layer {V : Type} (G : SimpleGraph V) (o : V) : ℕ → Set V
  | 0 => {o}
  | n + 1 => layer G o n ∪ ⋃ v ∈ layer G o n, G.neighborSet v

private lemma layer_finite {V : Type} (G : SimpleGraph V)
    (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) :
    ∀ n, (layer G o n).Finite
  | 0 => Set.finite_singleton o
  | n + 1 =>
    let ih := layer_finite G hfin o n
    ih.union (ih.biUnion fun v _ => hfin v)

private lemma mem_layer_of_ray {V : Type} (G : SimpleGraph V) (o : V)
    (r : ℕ → V) (hr0 : r 0 = o) (hdist : ∀ i j, G.dist (r i) (r j) = Nat.dist i j) :
    ∀ n, r n ∈ layer G o n
  | 0 => by simp [layer, hr0]
  | n + 1 => by
    have ih := mem_layer_of_ray G o r hr0 hdist n
    have hd1 : G.dist (r n) (r (n + 1)) = 1 := by
      rw [hdist n (n + 1)]
      simp [Nat.dist]
    have hadj : G.Adj (r n) (r (n + 1)) := SimpleGraph.dist_eq_one_iff_adj.mp hd1
    exact Or.inr (Set.mem_biUnion ih hadj)

theorem h1_proof : OMA.R_mo_486735_R1_H2_R1.H1 := by
  intro V G hfin o
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  let S : Set (ℕ → V) := {r | r 0 = o ∧ ∀ i j, G.dist (r i) (r j) = Nat.dist i j}
  have hK : IsCompact (Set.univ.pi (layer G o)) :=
    isCompact_univ_pi fun n => (layer_finite G hfin o n).isCompact
  have hsub : S ⊆ Set.univ.pi (layer G o) := fun r hr n _ =>
    mem_layer_of_ray G o r hr.1 hr.2 n
  have hclosed : IsClosed S := by
    have hSeq : S = ((fun r : ℕ → V => r 0) ⁻¹' {o}) ∩
        ⋂ i : ℕ, ⋂ j : ℕ,
          (fun r : ℕ → V => (r i, r j)) ⁻¹' {p : V × V | G.dist p.1 p.2 = Nat.dist i j} := by
      ext r
      simp [S]
    rw [hSeq]
    refine ((isClosed_discrete ({o} : Set V)).preimage (continuous_apply 0)).inter ?_
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact (isClosed_discrete _).preimage ((continuous_apply i).prodMk (continuous_apply j))
  have hS : IsCompact S := hK.of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hS

end OMA.P_mo_486735_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_486735_R1_H2_R1.H1 :=
  OMA.P_mo_486735_R1_H2_R1_H1.h1_proof
