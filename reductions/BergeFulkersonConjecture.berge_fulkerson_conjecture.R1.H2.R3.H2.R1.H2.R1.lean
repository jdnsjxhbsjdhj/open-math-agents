import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1_H2_R1

open SimpleGraph BergeFulkersonConjecture

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 6 ≤ n → Even n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless →
    (¬ ∃ c : Sym2 (Fin n) → Fin 3,
      ∀ v : Fin n, Set.InjOn c (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    (¬ ∃ φ : Sym2 (Fin n) → Sym2 PetersenVertex, ∀ v : Fin n, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 6 ≤ n → Even n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless →
    (¬ ∃ c : Sym2 (Fin n) → Fin 3,
      ∀ v : Fin n, Set.InjOn c (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    (¬ ∃ φ : Sym2 (Fin n) → Sym2 PetersenVertex, ∀ v : Fin n, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1_H2_R1
