import Mathlib

/- When does a map of total spaces induce a map of Leray (skeletal filtration) spectral sequences. With singular cochains and F^p the cochains vanishing on simplices lying over the p-th subset of the base, pullback along phi preserves the whole filtration exactly when phi sends the part of X1 over the p-th subset into the part of X2 over the p-th subset, for every p. This needs no fibration hypothesis. It holds for a commutative square whose base map is cellular, and it makes pullback commute with the coboundary and preserve all cycle and boundary conditions defining every page. -/
namespace OMA.S_mo_309111

open Set

abbrev Simp (n : ℕ) (X : Type) [TopologicalSpace X] := C(stdSimplex ℝ (Fin (n + 1)), X)

noncomputable def face (n : ℕ) (i : Fin (n + 2)) : C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X]

noncomputable def coboundary (n : ℕ) (c : Simp n X → R) : Simp (n + 1) X → R :=
  fun s => ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) * c (s.comp (face n i))

/- The filtration step: cochains vanishing on simplices whose image lies over the set A of the base. -/
def Filt (f : X → Y) (A : Set Y) (n : ℕ) : Set (Simp n X → R) :=
  {c | ∀ s : Simp n X, (∀ t, f (s t) ∈ A) → c s = 0}

def pull {X' : Type} [TopologicalSpace X'] (φ : C(X, X')) (n : ℕ) (c : Simp n X' → R) :
    Simp n X → R :=
  fun s => c (φ.comp s)

theorem main :
    ∀ (R X1 X2 Y1 Y2 : Type) [CommRing R] [Nontrivial R] [TopologicalSpace X1] [TopologicalSpace X2]
      (f1 : X1 → Y1) (f2 : X2 → Y2) (A1 : ℕ → Set Y1) (A2 : ℕ → Set Y2) (φ : C(X1, X2)),
      ((∀ p n, ∀ c ∈ Filt (R := R) f2 (A2 p) n, pull φ n c ∈ Filt f1 (A1 p) n) ↔
        ∀ p x, f1 x ∈ A1 p → f2 (φ x) ∈ A2 p) ∧
      (∀ n (c : Simp n X2 → R), coboundary n (pull φ n c) = pull φ (n + 1) (coboundary n c)) ∧
      (∀ p n, ∀ c ∈ Filt (R := R) f2 (A2 p) n, coboundary n c ∈ Filt f2 (A2 p) (n + 1)) ∧
      ((∀ p x, f1 x ∈ A1 p → f2 (φ x) ∈ A2 p) →
        ∀ p q n (b : Simp n X2 → R), b ∈ Filt f2 (A2 q) n →
          coboundary n b ∈ Filt f2 (A2 p) (n + 1) →
          pull φ n b ∈ Filt f1 (A1 q) n ∧
          coboundary n (pull φ n b) ∈ Filt f1 (A1 p) (n + 1)) ∧
      (∀ ψ : Y1 → Y2, (∀ x, f2 (φ x) = ψ (f1 x)) → (∀ p, Set.MapsTo ψ (A1 p) (A2 p)) →
        ∀ p x, f1 x ∈ A1 p → f2 (φ x) ∈ A2 p) := by
  sorry

end OMA.S_mo_309111
