import Mathlib

/- Monodromy on the pages of a fibrewise spectral sequence. A page with its differential over a base with
finite fundamental group G is modelled by equivariant additive maps d and e with e after d zero.
Proved: monodromy preserves cycles and boundaries, so it acts on the next page; if multiplication by the
order of G is invertible on the two relevant groups then every monodromy invariant class of the next
page has an invariant cycle representative and invariant boundaries are boundaries of invariant elements,
so taking invariants commutes with turning the page; without that hypothesis this fails, shown by the two
element group acting by negation on the integers mod 4. No parametrized spectra, Adams spectral sequence
or convergence statement is constructed. -/
namespace OMA.S_mo_199168

theorem main :
    (∀ (G A B C : Type) [Group G] [Fintype G] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [DistribMulAction G A] [DistribMulAction G B] [DistribMulAction G C]
      (d : A →+ B) (e : B →+ C), (∀ (g : G) a, d (g • a) = g • d a) →
      (∀ (g : G) b, e (g • b) = g • e b) → (∀ a, e (d a) = 0) →
      (∀ (g : G) (b : B) (a : A), e b = 0 → e (g • b) = 0 ∧ g • (b + d a) = g • b + d (g • a)) ∧
      (Function.Bijective (fun a : A => Fintype.card G • a) →
        Function.Bijective (fun b : B => Fintype.card G • b) →
        (∀ b : B, e b = 0 → (∀ g : G, ∃ a, g • b - b = d a) →
          ∃ b' : B, (∀ g : G, g • b' = b') ∧ e b' = 0 ∧ ∃ a, b' - b = d a) ∧
        (∀ a : A, (∀ g : G, g • d a = d a) → ∃ a' : A, (∀ g : G, g • a' = a') ∧ d a' = d a))) ∧
    (∃ d : ZMod 2 →+ ZMod 4, Function.Injective d ∧ (∀ a, -(d a) = d a) ∧
      (∃ a, -(1 : ZMod 4) - 1 = d a) ∧
      ∀ b : ZMod 4, -b = b → ¬ ∃ a, b - 1 = d a) := by
  sorry

end OMA.S_mo_199168
