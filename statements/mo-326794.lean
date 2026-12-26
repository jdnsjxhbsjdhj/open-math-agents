import Mathlib

/- Special fiber obstruction for ordinary split torsion. Over a field of characteristic p the geometric points of the product of mu_p and a constant group of order p cannot carry an injective full level p frame. This rules out a literal basis on points in this model, without a modular interpretation or a claim about Drinfeld structures. -/
namespace OMA.S_mo_326794


theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    ¬ ∃ f : Fin p × Fin p → {x : K // x ^ p = 1} × Fin p, Function.Injective f := by
  sorry

end OMA.S_mo_326794
