import Mathlib

/-!
# Fine Selmer / Shafarevich–Tate Exact Sequence and Equality Criterion

Source: https://mathoverflow.net/questions/314735 (question body on the fine
Shafarevich–Tate group `Ш^0` and Wuthrich's Theorem 3.5 comparing the
`p`-primary parts of `Ш` and `Ш^0`).

Given a short exact sequence of additive commutative groups
`0 → MW →[ι] Sel →[π] Sha → 0` (`ι` injective, `π` surjective,
`ι.range = π.ker`) and a localization homomorphism `loc : Sel →+ L` (at primes
above `p`), define the fine Selmer group `Sel0 := loc.ker` and fine
Shafarevich–Tate group `Sha0 := Sel0.map π`. This statement formalizes:
1. **Exactness of the fine sequence:** if `ι.range ≤ Sel0`, then the
   restriction of `π` induces an isomorphism `(Sel0 ⧸ (ι.range.subgroupOf Sel0)) ≃+ Sha0`.
2. **Equality criterion (`Sha0 = Sha`, algebraic core of Theorem 3.5):**
   `Sha0 = ⊤ ↔ ι.range ⊔ Sel0 = ⊤ ↔ ∀ s : Sel, ∃ m : MW, loc (ι m) = loc s`.

What is not formalized: Galois cohomology of abelian varieties, Selmer groups
of elliptic curves, or Wuthrich's rank-`1` theorem showing `loc (E(ℚ))` hits
`loc (Sel_p(E/ℚ))`.

Credit: @yhay81
-/

namespace OMA.S_mo_314735

theorem main : ∀ (MW Sel Sha L : Type) [AddCommGroup MW] [AddCommGroup Sel] [AddCommGroup Sha] [AddCommGroup L] (ι : MW →+ Sel) (π : Sel →+ Sha) (loc : Sel →+ L), Function.Surjective π → ι.range = π.ker → (ι.range ≤ loc.ker → Nonempty ((loc.ker ⧸ ι.range.addSubgroupOf loc.ker) ≃+ loc.ker.map π)) ∧ (loc.ker.map π = ⊤ ↔ ι.range ⊔ loc.ker = ⊤) ∧ (ι.range ⊔ loc.ker = ⊤ ↔ ∀ s : Sel, ∃ m : MW, loc (ι m) = loc s) := by sorry

end OMA.S_mo_314735
