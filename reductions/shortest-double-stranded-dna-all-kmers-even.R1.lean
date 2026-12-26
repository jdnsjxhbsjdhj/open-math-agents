import OMAStatements.S_shortest_double_stranded_dna_all_kmers_even

/-!
Credit: @mrjohnson27
Split the circular-covering problem into the two directions of the
reverse-complement palindromic matching characterization, and the
arithmetic problem of a uniform restricted closed formula for the
optimal matching cost. The palindromic words are fixed points of RC.
The distance from the head of one fixed arc to the tail of another
in the (k-1)-order de Bruijn graph is k-1 minus their largest proper
suffix-prefix overlap. Each matching edge is counted twice in the sum.
For even k there are 4^(k/2) palindromic words, hence the factor
4^k + k*4^(k/2) before subtracting the twice-counted overlap.
The two directions can use balanced multigraphs and signed quotient
Euler trails; the arithmetic step can exploit the greedy overlap
exchange criterion. No direction or formula is assumed to be solved.
-/

namespace OMA.R_shortest_double_stranded_dna_all_kmers_even_R1
open OMA.S_shortest_double_stranded_dna_all_kmers_even
open scoped BigOperators
noncomputable section
open Classical

/-- Lower direction: a circular cover gives a perfect pairing of RC-fixed
k-mers with cost no greater than the cover length. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k →
    let S := (Finset.univ : Finset (Word k)).filter (fun w => revComp w = w)
    let ov : Word k → Word k → ℕ := fun p q =>
      (Finset.range k).sup fun t => if h : t < k then
        if (∀ i : Fin t,
          p ⟨k-t+i.val, by omega⟩ = q ⟨i.val, by omega⟩) then t else 0
        else 0
    let valid : (Word k → Word k) → Prop := fun g =>
      ∀ p ∈ S, g p ∈ S ∧ g (g p) = p ∧ g p ≠ p
    let len : (Word k → Word k) → ℕ := fun g =>
      (4^k + k * 4^(k/2) - ∑ p ∈ S, ov p (g p))/2
    ∀ n : ℕ, (∃ w : Word n, RCComplete k w) →
      ∃ g : Word k → Word k, valid g ∧ len g ≤ n

/-- Upper direction: each perfect pairing yields a circular cover at its
prescribed length. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k →
    let S := (Finset.univ : Finset (Word k)).filter (fun w => revComp w = w)
    let ov : Word k → Word k → ℕ := fun p q =>
      (Finset.range k).sup fun t => if h : t < k then
        if (∀ i : Fin t,
          p ⟨k-t+i.val, by omega⟩ = q ⟨i.val, by omega⟩) then t else 0
        else 0
    let valid : (Word k → Word k) → Prop := fun g =>
      ∀ p ∈ S, g p ∈ S ∧ g (g p) = p ∧ g p ≠ p
    let len : (Word k → Word k) → ℕ := fun g =>
      (4^k + k * 4^(k/2) - ∑ p ∈ S, ov p (g p))/2
    ∀ g : Word k → Word k, valid g →
      ∃ w : Word (len g), RCComplete k w

/-- Pure arithmetic: the optimal pairing cost has one formula in the
target's grammar for all even lengths. This refers only to matchings,
not circular words or their minimum. -/
def H3 : Prop :=
  ∃ f : Formula 1, ∀ k : ℕ, 2 ≤ k → Even k →
    let S := (Finset.univ : Finset (Word k)).filter (fun w => revComp w = w)
    let ov : Word k → Word k → ℕ := fun p q =>
      (Finset.range k).sup fun t => if h : t < k then
        if (∀ i : Fin t,
          p ⟨k-t+i.val, by omega⟩ = q ⟨i.val, by omega⟩) then t else 0
        else 0
    let valid : (Word k → Word k) → Prop := fun g =>
      ∀ p ∈ S, g p ∈ S ∧ g (g p) = p ∧ g p ≠ p
    let len : (Word k → Word k) → ℕ := fun g =>
      (4^k + k * 4^(k/2) - ∑ p ∈ S, ov p (g p))/2
    ∃ g : Word k → Word k, valid g ∧
      (∀ g' : Word k → Word k, valid g' → len g ≤ len g') ∧
      f.eval (fun _ => k) = (len g : ℝ)

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_shortest_double_stranded_dna_all_kmers_even.main := by
  intro h1 h2 h3
  obtain ⟨f,hf⟩ := h3
  refine ⟨f,?_⟩
  intro k hk he
  obtain ⟨g,hg,hopt,hformula⟩ := hf k hk he
  obtain ⟨w,hw⟩ := h2 k hk he g hg
  refine ⟨_, ⟨?_, ⟨w,hw⟩, ?_⟩, hformula⟩
  · let x : Word k := fun _ => 0
    rcases hw x with h|h <;> obtain ⟨i,_⟩ := h <;> exact Nat.zero_lt_of_lt i.isLt
  · intro n hn
    obtain ⟨g',hg',hle⟩ := h1 k hk he n hn
    exact le_trans (hopt g' hg') hle

end
end OMA.R_shortest_double_stranded_dna_all_kmers_even_R1
