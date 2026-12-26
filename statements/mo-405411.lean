import Mathlib

/- Undecidable spectral gap: what a single explicit Hamiltonian can mean. A family of Hamiltonians indexed by programs c, in which the Hamiltonian of c is gapped exactly when c does not halt on input 0 (the shape of the Cubitt, Perez Garcia, Wolf reduction up to a computable change of index), is taken as a hypothesis. The physics construction itself is not formalised. -/
namespace OMA.S_mo_405411

open Nat.Partrec (Code)

theorem main :
    ∀ Gapped : Code → Prop, (∀ c, Gapped c ↔ ¬ (c.eval 0).Dom) →
      ¬ ComputablePred Gapped ∧
      (∃ f : Code → Code, Computable f ∧
        ∀ (e : Code) (ProvesGapped ProvesGapless : Code → Prop),
          (∀ c, (e.eval (Encodable.encode c)).Dom ↔ ProvesGapped c) →
          (∀ c, ProvesGapped c → Gapped c) →
          (∀ c, ProvesGapless c → ¬ Gapped c) →
          Gapped (f e) ∧ ¬ ProvesGapped (f e) ∧ ¬ ProvesGapless (f e)) ∧
      (∀ N : ℕ, ∃ c d : Code, Gapped c ∧ ¬ Gapped d ∧ ∀ k ≤ N, c.evaln k 0 = d.evaln k 0) := by
  sorry

end OMA.S_mo_405411
