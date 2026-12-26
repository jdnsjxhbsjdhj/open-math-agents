import Mathlib

/- Local model of the compatibility of Serre duality with the de Rham differential, in any dimension n over any field. Coefficients are Laurent monomial expansions with exponents in Z to the n, the duality pairing is the residue pairing which reads the coefficient of the product at exponent minus one in every variable, and i forms are families indexed by sets of coordinates. The differential is not linear over functions, so functoriality of duality does not apply; instead the pairing makes d adjoint to d with the sign given by the degree, and the pairing is nondegenerate on coefficients. Dagger space completions and the global trace map are not treated. -/
namespace OMA.S_mo_488196

abbrev Fun (k : Type) [Field k] (n : ℕ) := (Fin n → ℤ) →₀ k

noncomputable def pd (k : Type) [Field k] (n : ℕ) (j : Fin n) : Fun k n →ₗ[k] Fun k n :=
  Finsupp.lsum k fun m : Fin n → ℤ => ((m j : ℤ) : k) • Finsupp.lsingle (m - Pi.single j 1)

noncomputable def res (k : Type) [Field k] (n : ℕ) : Fun k n →ₗ[k] Fun k n →ₗ[k] k :=
  Finsupp.lsum k fun m : Fin n → ℤ =>
    LinearMap.toSpanSingleton k (Fun k n →ₗ[k] k) (Finsupp.lapply ((fun _ => -1) - m))

noncomputable def d (k : Type) [Field k] (n : ℕ) (α : Finset (Fin n) → Fun k n) :
    Finset (Fin n) → Fun k n :=
  fun S => ∑ j ∈ S, (-1 : k) ^ ((S.erase j).filter (· < j)).card • pd k n j (α (S.erase j))

noncomputable def pair (k : Type) [Field k] (n : ℕ) (α β : Finset (Fin n) → Fun k n) : k :=
  ∑ S : Finset (Fin n),
    (∏ s ∈ S, (-1 : k) ^ (Sᶜ.filter (· < s)).card) * res k n (α S) (β Sᶜ)

theorem main : ∀ (k : Type) [Field k] (n : ℕ),
    (∀ (j : Fin n) (f g : Fun k n), res k n (pd k n j f) g = -res k n f (pd k n j g)) ∧
    (∀ f : Fun k n, (∀ g, res k n f g = 0) → f = 0) ∧
    (∀ (i : ℕ) (α β : Finset (Fin n) → Fun k n), (∀ S, S.card ≠ i → α S = 0) →
      pair k n (d k n α) β = (-1 : k) ^ (i + 1) * pair k n α (d k n β)) := by
  sorry

end OMA.S_mo_488196
