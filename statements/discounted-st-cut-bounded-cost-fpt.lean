import Mathlib

/-!
# Fixed-parameter tractability of discounted minimum s-t cut parameterized by free edges and maximum edge cost

Source: https://arxiv.org/abs/2511.10804
Credit: @asieke

Formalizes the W[1]-hardness of the k-expensive-discounted minimum s-t cut decision problem
(Drange, Fomin, Golovach, and Sagunov, arXiv:2511.10804 / AAAI 2026) for the combined parameter
(k, M), via an explicit fixed-parameter tractable (FPT) Turing-machine reduction from the
canonical W[1]-complete k₀-Clique problem on general finite simple undirected graphs.
-/

namespace OMA.S_discounted_st_cut_bounded_cost_fpt

/-- Explicit input `(V, E, k₀)` to the `k₀`-Clique decision problem on vertex set `Fin numVerts`,
given by its vertex count `numVerts`, undirected edge list `edgeList`, and target clique size
`k₀`. -/
structure CliqueInput where
  numVerts : ℕ
  edgeList : List (ℕ × ℕ)
  k₀ : ℕ

/-- An explicit graph input is a valid simple undirected graph on `Fin numVerts` when every
listed edge joins two distinct vertices `< numVerts` and no undirected edge appears twice. -/
def CliqueInput.Valid (I : CliqueInput) : Prop :=
  (∀ e ∈ I.edgeList, e.1 < I.numVerts ∧ e.2 < I.numVerts ∧ e.1 ≠ e.2) ∧
    (I.edgeList.map (fun e => s(e.1, e.2))).Nodup

/-- The `SimpleGraph (Fin I.numVerts)` represented by `I`. -/
def CliqueInput.toSimpleGraph (I : CliqueInput) : SimpleGraph (Fin I.numVerts) :=
  SimpleGraph.fromRel (fun u v : Fin I.numVerts => ((u : ℕ), (v : ℕ)) ∈ I.edgeList)

/-- `I` is a YES-instance of `k₀`-Clique iff its simple graph contains an `I.k₀`-clique. -/
def CliqueInput.HasClique (I : CliqueInput) : Prop :=
  ∃ S : Finset (Fin I.numVerts), I.toSimpleGraph.IsNClique I.k₀ S

/-- Explicit input `(G, s, t, c, k, β)` to the `k`-expensive-discounted `s`-`t`-cut decision
problem on vertex set `Fin numVerts`, with terminals `s, t`, weighted undirected edge list
`edges` of `((u, v), c(e))` entries, discount count `k`, and budget `budget`. -/
structure CutInput where
  numVerts : ℕ
  s : ℕ
  t : ℕ
  edges : List ((ℕ × ℕ) × ℕ)
  k : ℕ
  budget : ℕ

/-- Maximum edge cost `M = max ({0} ∪ {c(e) : e ∈ E})`. -/
def CutInput.maxCost (J : CutInput) : ℕ :=
  (J.edges.map Prod.snd).foldr max 0

/-- Validity of an explicit discounted `s`-`t`-cut instance matching all domain constraints:
`|V| ≥ 2`, distinct terminals `s, t ∈ V`, simple undirected edge set `E ⊆ V.choose 2`,
`0 ≤ k ≤ |E|`, and `0 ≤ β ≤ |E| * M`. -/
def CutInput.Valid (J : CutInput) : Prop :=
  2 ≤ J.numVerts ∧
    J.s < J.numVerts ∧
    J.t < J.numVerts ∧
    J.s ≠ J.t ∧
    (∀ e ∈ J.edges, e.1.1 < J.numVerts ∧ e.1.2 < J.numVerts ∧ e.1.1 ≠ e.1.2) ∧
    (J.edges.map (fun e => s(e.1.1, e.1.2))).Nodup ∧
    J.k ≤ J.edges.length ∧
    J.budget ≤ J.edges.length * J.maxCost

/-- An `s`-`t`-cut of `Fin n` is an ordered vertex bipartition `(A, B)` (`A ∪ B = V` and
`A ∩ B = ∅`) with `s ∈ A` and `t ∈ B`. -/
def IsSTCut (n s t : ℕ) (A B : Finset (Fin n)) : Prop :=
  A ∪ B = Finset.univ ∧
    Disjoint A B ∧
    (∃ hs : s < n, (⟨s, hs⟩ : Fin n) ∈ A) ∧
    (∃ ht : t < n, (⟨t, ht⟩ : Fin n) ∈ B)

/-- Boolean test for whether an undirected edge `{u, v}` has one endpoint in `A` and the other
endpoint in `B`. -/
def edgeCrossesBool (n : ℕ) (A B : Finset (Fin n)) (uv : ℕ × ℕ) : Bool :=
  if hu : uv.1 < n then
    if hv : uv.2 < n then
      (decide ((⟨uv.1, hu⟩ : Fin n) ∈ A) && decide ((⟨uv.2, hv⟩ : Fin n) ∈ B)) ||
        (decide ((⟨uv.1, hu⟩ : Fin n) ∈ B) && decide ((⟨uv.2, hv⟩ : Fin n) ∈ A))
    else false
  else false

/-- Crossing edge set `E(A, B)` of `(A, B)`, indexed by positions in `J.edges`. -/
def CutInput.crossingEdges (J : CutInput) (A B : Finset (Fin J.numVerts)) :
    Finset (Fin J.edges.length) :=
  Finset.univ.filter (fun i : Fin J.edges.length =>
    edgeCrossesBool J.numVerts A B (J.edges.get i).1 = true)

/-- The `k`-expensive-discounted cut cost
`Cost_k^exp(A, B) = ∑_{e ∈ E(A, B)} c(e) - max_{R ⊆ E(A, B), |R| ≤ k} ∑_{e ∈ R} c(e)`. -/
def CutInput.costExp (J : CutInput) (A B : Finset (Fin J.numVerts)) : ℕ :=
  let E_AB := J.crossingEdges A B
  (∑ i ∈ E_AB, (J.edges.get i).2) -
    (E_AB.powerset.filter (fun R => R.card ≤ J.k)).sup (fun R => ∑ i ∈ R, (J.edges.get i).2)

/-- `J` is a YES-instance iff it admits an `s`-`t`-cut `(A, B)` with `Cost_k^exp(A, B) ≤ β`. -/
def CutInput.HasDiscountedSTCut (J : CutInput) : Prop :=
  ∃ A B : Finset (Fin J.numVerts),
    IsSTCut J.numVerts J.s J.t A B ∧ J.costExp A B ≤ J.budget

/-- Unary encoding of a natural number over `Computability.Γ'`. -/
def encUnary (n : ℕ) : List Computability.Γ' :=
  List.replicate n (Computability.Γ'.bit true)

/-- Self-delimiting encoding `[bra] ++ u ++ [comma] ++ v ++ [ket]` of an undirected edge. -/
def encodeCliqueEdge (uv : ℕ × ℕ) : List Computability.Γ' :=
  [Computability.Γ'.bra] ++ encUnary uv.1 ++ [Computability.Γ'.comma] ++
    encUnary uv.2 ++ [Computability.Γ'.ket]

/-- Explicit tape/stack encoding of a `CliqueInput` over `Computability.Γ'`. -/
def encodeClique (I : CliqueInput) : List Computability.Γ' :=
  encUnary I.numVerts ++ [Computability.Γ'.comma] ++
    encUnary I.k₀ ++ [Computability.Γ'.comma] ++
    I.edgeList.flatMap encodeCliqueEdge

/-- Self-delimiting encoding `[bra] ++ u ++ [comma] ++ v ++ [comma] ++ c ++ [ket]` of a weighted
undirected edge. -/
def encodeCutEdge (e : (ℕ × ℕ) × ℕ) : List Computability.Γ' :=
  [Computability.Γ'.bra] ++ encUnary e.1.1 ++ [Computability.Γ'.comma] ++
    encUnary e.1.2 ++ [Computability.Γ'.comma] ++
    encUnary e.2 ++ [Computability.Γ'.ket]

/-- Explicit tape/stack encoding of a `CutInput` over `Computability.Γ'`. -/
def encodeCut (J : CutInput) : List Computability.Γ' :=
  encUnary J.numVerts ++ [Computability.Γ'.comma] ++
    encUnary J.s ++ [Computability.Γ'.comma] ++
    encUnary J.t ++ [Computability.Γ'.comma] ++
    encUnary J.k ++ [Computability.Γ'.comma] ++
    encUnary J.budget ++ [Computability.Γ'.comma] ++
    J.edges.flatMap encodeCutEdge

/-- W[1]-hardness of `k`-expensive-discounted minimum `s`-`t`-cut for the combined parameter
`(k, M)`: there exists a deterministic finite-alphabet Turing-machine FPT parameterized reduction
from `k₀`-Clique to discounted `s`-`t`-cut running in time `h(k₀) * (|V| + |E| + 1)^d` such that
both output parameters `k` and `M` are bounded solely by computable functions of `k₀`. -/
theorem main :
    ∃ (g_k g_M h : ℕ → ℕ) (d : ℕ) (Φ : CliqueInput → CutInput)
      (aux : Turing.TM2ComputableAux Computability.Γ' Computability.Γ'),
      Computable g_k ∧
      Computable g_M ∧
      Computable h ∧
      1 ≤ d ∧
      (∀ i : aux.tm.K, Finite (aux.tm.Γ i)) ∧
      ∀ I : CliqueInput, I.Valid →
        (Φ I).Valid ∧
        (Φ I).k ≤ g_k I.k₀ ∧
        (Φ I).maxCost ≤ g_M I.k₀ ∧
        (I.HasClique ↔ (Φ I).HasDiscountedSTCut) ∧
        Nonempty (Turing.TM2OutputsInTime aux.tm
          (List.map aux.inputAlphabet.invFun (encodeClique I))
          (Option.some (List.map aux.outputAlphabet.invFun (encodeCut (Φ I))))
          (h I.k₀ * (I.numVerts + I.edgeList.length + 1) ^ d)) := by
  sorry

end OMA.S_discounted_st_cut_bounded_cost_fpt
