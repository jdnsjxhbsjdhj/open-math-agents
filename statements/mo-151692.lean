import Mathlib

/- Linkage of equal rigid circles in three space. A circle of radius one is given by its centre and an orthonormal frame, the first two frame vectors spanning its plane. For two disjoint circles the second circle gives a closed loop in the punctured complex plane, and its winding number is the linking number. It is unchanged along every continuous motion through disjoint rigid circles, for every pair inside any collection, and it takes the values one and zero on two explicit pairs. So two equal circles already have at least two linkage classes that no motion joins. The statement gives this lower bound and the invariant; it does not count all classes for n circles. -/

namespace OMA.S_mo_151692

open Real

abbrev E3 := EuclideanSpace ℝ (Fin 3)

structure Circ where
  c : E3
  b : OrthonormalBasis (Fin 3) ℝ E3

noncomputable def Circ.pt (A : Circ) (θ : ℝ) : E3 :=
  A.c + (Real.cos θ • A.b 0 + Real.sin θ • A.b 1)

def Disj (A B : Circ) : Prop := ∀ θ φ : ℝ, A.pt θ ≠ B.pt φ

noncomputable def loop (A B : Circ) (θ : ℝ) : ℂ :=
  ((‖B.pt θ - A.c‖ ^ 2 - 1 : ℝ) : ℂ) + (inner ℝ (A.b 2) (B.pt θ - A.c) : ℝ) * Complex.I

def Winds (A B : Circ) (k : ℤ) : Prop :=
  ∃ L : ℝ → ℂ, Continuous L ∧ (∀ θ, Complex.exp (L θ) = loop A B θ) ∧
    L (2 * π) - L 0 = (k : ℂ) * (2 * π * Complex.I)

def Moves (A : ℝ → Circ) : Prop :=
  Continuous (fun s => (A s).c) ∧ ∀ i, Continuous (fun s => (A s).b i)

theorem main :
    (∀ A B : Circ, Disj A B → ∃! k : ℤ, Winds A B k) ∧
    (∀ (n : ℕ) (C : Fin n → ℝ → Circ), (∀ i, Moves (C i)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j, i ≠ j → Disj (C i s) (C j s)) →
      ∀ i j, i ≠ j → ∀ k : ℤ, Winds (C i 0) (C j 0) k ↔ Winds (C i 1) (C j 1) k) ∧
    (∃ A B B' : Circ, Disj A B ∧ Disj A B' ∧ Winds A B 1 ∧ Winds A B' 0 ∧
      ¬ ∃ P Q : ℝ → Circ, Moves P ∧ Moves Q ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Disj (P s) (Q s)) ∧
        P 0 = A ∧ Q 0 = B ∧ P 1 = A ∧ Q 1 = B') := by
  sorry

end OMA.S_mo_151692
