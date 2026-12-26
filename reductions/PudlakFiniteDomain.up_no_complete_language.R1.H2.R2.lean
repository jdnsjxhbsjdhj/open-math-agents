import OMAReductions.R_PudlakFiniteDomain_up_no_complete_language_R1

/-!
# Finite/Cofinite vs. Bi-Infinite Candidate Split for `PudlakFiniteDomain.up_no_complete_language.R1.H2`

Splits the principal-ideal characterization of `UP` having no polynomial-time many-one complete
language cleanly by the cardinality of the accepting and rejecting sets of a candidate `L ∈ UP`:
- `H1`: `L ∈ UP` is finite or cofinite (`{x | L x = true}.Finite ∨ {x | L x = false}.Finite`);
- `H2`: `L ∈ UP` is bi-infinite (`{x | L x = true}.Infinite ∧ {x | L x = false}.Infinite`).
-/

namespace OMA.R_PudlakFiniteDomain_up_no_complete_language_R1_H2_R2

/-- No finite or cofinite language `L ∈ UP` generates `UP` as its polynomial-time many-one
downward cone. -/
def H1 : Prop :=
  ¬∃ L ∈ PudlakFiniteDomain.UP,
    ({x : List Bool | L x = true}.Finite ∨ {x : List Bool | L x = false}.Finite) ∧
    PudlakFiniteDomain.UP = { A | PudlakFiniteDomain.ManyOneReducible A L }

/-- No bi-infinite language `L ∈ UP` generates `UP` as its polynomial-time many-one
downward cone. -/
def H2 : Prop :=
  ¬∃ L ∈ PudlakFiniteDomain.UP,
    ({x : List Bool | L x = true}.Infinite ∧ {x : List Bool | L x = false}.Infinite) ∧
    PudlakFiniteDomain.UP = { A | PudlakFiniteDomain.ManyOneReducible A L }

theorem main : H1 → H2 → OMA.R_PudlakFiniteDomain_up_no_complete_language_R1.H2 := by
  rintro h1 h2 ⟨L, hL_UP, hcone⟩
  rcases Set.finite_or_infinite {x : List Bool | L x = true} with ht_fin | ht_inf
  · exact h1 ⟨L, hL_UP, Or.inl ht_fin, hcone⟩
  · rcases Set.finite_or_infinite {x : List Bool | L x = false} with hf_fin | hf_inf
    · exact h1 ⟨L, hL_UP, Or.inr hf_fin, hcone⟩
    · exact h2 ⟨L, hL_UP, ⟨ht_inf, hf_inf⟩, hcone⟩

end OMA.R_PudlakFiniteDomain_up_no_complete_language_R1_H2_R2
