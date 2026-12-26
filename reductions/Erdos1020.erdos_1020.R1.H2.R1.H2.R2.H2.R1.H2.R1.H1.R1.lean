import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Credit: @kumagi
/-!
Separate the exact small-k branch into its two distinct numerical cases.
The corresponding shifted pair classifications have respectively 128 and
1024 recursive types, and benefit from separate kernel verification. All
nontrivial hypotheses of the parent, including the first crossover, upward
closure, and strict pair mass, are retained. Both cases have complete local
Lean proofs; an integrated standalone check was not completed within the
resource bound, so this reduction separates the two finite obligations.
-/
open Finset UV FinsetFamily
namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-- Exact small crossover case k = 3, with all remaining parent constraints. -/
def H1 : Prop :=
  ∀ N t : ℕ, 3*3 ≤ t → t ≤ 3*3 + (3-1)/2 →
    (3*3-1).choose 3 ≤ t.choose 3 - (t-(3-1)).choose 3 →
    (∀ m, 3*3 ≤ m → m < t → m.choose 3 - (m-(3-1)).choose 3 < (3*3-1).choose 3) →
    ∀ (B : Finset (Fin N)) (G : Finset (Finset (Fin N))),
    B.card = 3*3-1 →
    (∀ e ∈ G, e ⊆ B ∧ 2 ≤ e.card ∧ e.card ≤ 3) →
    (∀ e ∈ G, ∀ i j : Fin N, i ∈ B → i < j → j ∈ e → i ∉ e →
      insert i (e.erase j) ∈ G) →
    (∀ e ∈ G, e.card < 3 → ∀ i ∈ B, i ∉ e → insert i e ∈ G) →
    ¬ G.HasHypergraphMatching 3 →
    (t.choose 3-(t-(3-1)).choose 3)+(3*3-4).choose 2 <
      (t-B.card)*(G.filter fun e=>e.card=2).card+(3*3-1).choose 3 →
    (∑ edge ∈ G, (t-B.card).choose (3-edge.card)) ≤ (t.choose 3 - (t-(3-1)).choose 3)

/-- Exact small crossover case k = 4, with all remaining parent constraints. -/
def H2 : Prop :=
  ∀ N t : ℕ, 3*4 ≤ t → t ≤ 3*4 + (4-1)/2 →
    (3*4-1).choose 3 ≤ t.choose 3 - (t-(4-1)).choose 3 →
    (∀ m, 3*4 ≤ m → m < t → m.choose 3 - (m-(4-1)).choose 3 < (3*4-1).choose 3) →
    ∀ (B : Finset (Fin N)) (G : Finset (Finset (Fin N))),
    B.card = 3*4-1 →
    (∀ e ∈ G, e ⊆ B ∧ 2 ≤ e.card ∧ e.card ≤ 3) →
    (∀ e ∈ G, ∀ i j : Fin N, i ∈ B → i < j → j ∈ e → i ∉ e →
      insert i (e.erase j) ∈ G) →
    (∀ e ∈ G, e.card < 3 → ∀ i ∈ B, i ∉ e → insert i e ∈ G) →
    ¬ G.HasHypergraphMatching 4 →
    (t.choose 3-(t-(4-1)).choose 3)+(3*4-4).choose 2 <
      (t-B.card)*(G.filter fun e=>e.card=2).card+(3*4-1).choose 3 →
    (∑ edge ∈ G, (t-B.card).choose (3-edge.card)) ≤ (t.choose 3 - (t-(4-1)).choose 3)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 N k t hk htlo htup hcross hfirst B G hB hsize hshift hup hno hkle hmass
  have h : k=3 ∨ k=4 := by omega
  rcases h with rfl|rfl
  · exact h1 N t htlo htup hcross hfirst B G hB hsize hshift hup hno hmass
  · exact h2 N t htlo htup hcross hfirst B G hB hsize hshift hup hno hmass

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
