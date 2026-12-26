import Mathlib

/-!
# Determinacy of infinity-Borel sets: the perfect set property and the first failing level

Source: https://mathoverflow.net/questions/163524
Credit: @Kay0k1

A set of reals is infinity-Borel if it is built from open sets by complements and well-ordered unions.
The post asks how strong the principle (*) is: every infinity-Borel set is determined. In ZFC all sets
are infinity-Borel, so in Lean the principle has to be studied through pointclasses.

Part 1 is for an arbitrary pointclass G closed under continuous preimages, all of whose members are
determined. Then every member of G is countable or contains a perfect set, and a set of reals all of whose
subsets are in G is countable. In a model of ZF with (*) take for G the infinity-Borel sets: a set of
reals which can be well-ordered is a well-ordered union of points, and so are its subsets, so it is
countable. So (*) already refutes an injection of the first uncountable cardinal into the reals, as AD does.

Part 2 is about ZFC. `InfBorel I` are the sets built from open sets by complements and unions
indexed by the well-order I. These classes are closed under continuous preimages, for countable I they
consist of Borel sets, and for each uncountable I there is a set in `InfBorel I` which is not determined. So
in ZFC the principle fails as soon as one uncountable length of unions is allowed.

Scope: whether (*) implies AD over ZF is not decided. The application to models of ZF is an explanation, not a
formal statement. Borel determinacy is not proved.
-/

namespace OMA.S_mo_163524

/-- The game on the naturals with payoff A for the first player is determined. A strategy maps the
finite sequence of all previous moves to the next move. -/
def Determined (A : Set (ℕ → ℕ)) : Prop :=
  (∃ σ : List ℕ → ℕ, ∀ x : ℕ → ℕ,
    (∀ n, x (2 * n) = σ ((List.range (2 * n)).map x)) → x ∈ A) ∨
  (∃ τ : List ℕ → ℕ, ∀ x : ℕ → ℕ,
    (∀ n, x (2 * n + 1) = τ ((List.range (2 * n + 1)).map x)) → x ∉ A)

/-- The set contains a copy of the Cantor space. -/
def HasPerfectSubset (A : Set (ℕ → ℕ)) : Prop :=
  ∃ f : (ℕ → Bool) → (ℕ → ℕ), Continuous f ∧ Function.Injective f ∧ ∀ z, f z ∈ A

/-- Infinity-Borel sets with unions indexed by I. -/
inductive InfBorel (I : Type) : Set (ℕ → ℕ) → Prop
  | opn {U : Set (ℕ → ℕ)} : IsOpen U → InfBorel I U
  | compl {A : Set (ℕ → ℕ)} : InfBorel I A → InfBorel I Aᶜ
  | union {A : I → Set (ℕ → ℕ)} : (∀ i, InfBorel I (A i)) → InfBorel I (⋃ i, A i)

theorem main :
    (∀ G : Set (Set (ℕ → ℕ)),
      (∀ A ∈ G, ∀ f : (ℕ → ℕ) → (ℕ → ℕ), Continuous f → f ⁻¹' A ∈ G) →
      (∀ A ∈ G, Determined A) →
        (∀ A ∈ G, A.Countable ∨ HasPerfectSubset A) ∧
        ∀ S : Set (ℕ → ℕ), (∀ A ⊆ S, A ∈ G) → S.Countable) ∧
    (∀ I : Type, ∀ A, InfBorel I A → ∀ f : (ℕ → ℕ) → (ℕ → ℕ), Continuous f →
      InfBorel I (f ⁻¹' A)) ∧
    (∀ I : Type, Countable I → ∀ A, InfBorel I A → @MeasurableSet _ (borel (ℕ → ℕ)) A) ∧
    ∀ (I : Type) [LinearOrder I] [WellFoundedLT I], Uncountable I →
      ∃ A, InfBorel I A ∧ ¬ Determined A := by
  sorry

end OMA.S_mo_163524
