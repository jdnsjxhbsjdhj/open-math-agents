import Mathlib

/-!
# Affine covers explain: vcd minus top tautological degree equals the dimension

Source: https://mathoverflow.net/questions/139013

For the four moduli spaces U of curves in the question (smooth, rational tails, compact type, stable)
the virtual cohomological dimension minus the top degree of the tautological ring is the complex
dimension d. The question asks for a plausible reason.

The reason formalized here: suppose U is covered by a + 1 opens of a class closed under intersection
(affine opens). A constant sheaf has no cohomology above degree d on the class (Artin vanishing) and the
coherent sheaves Omega ^ c have none above degree 0 (Serre vanishing). The first part proves, for actual
sheaf cohomology on a topological space, that a union of a + 1 members then has none above d + a and
none above a respectively. So both the cohomological dimension and the top degree of any class seen in
H^c(Omega^c) are bounded by the same number a, up to the shift d; if both bounds are attained the
difference is exactly d. The last part checks the numerical table of the question.
-/

open CategoryTheory TopologicalSpace

namespace OMA.S_mo_139013

/-- Sheaves of abelian groups on a topological space. -/
abbrev AbSheaf (T : Type) [TopologicalSpace T] :=
  Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}

/-- All sheaf cohomology groups of F over U in degrees above b vanish. -/
def VanishAbove {T : Type} [TopologicalSpace T]
    (F : AbSheaf T) (U : Opens T) (b : ℕ) : Prop :=
  ∀ n, b < n → Subsingleton (F.H' n U)

/-- The degrees in which a sheaf has nonzero cohomology over U. -/
def degrees {T : Type} [TopologicalSpace T]
    (F : AbSheaf T) (U : Opens T) : Set ℕ := {n | Nontrivial (F.H' n U)}

/-- The degrees c in which H^c(U, Omega c) is nonzero. -/
def hodgeDegrees {T : Type} [TopologicalSpace T]
    (Omega : ℕ → AbSheaf T) (U : Opens T) : Set ℕ := {c | Nontrivial ((Omega c).H' c U)}

/-- The four moduli spaces of the question. -/
inductive Space | smooth | rationalTails | compactType | stable

/-- Kronecker delta. -/
def delta (i j : ℤ) : ℤ := if i = j then 1 else 0

/-- Top degree of the tautological ring (Looijenga, Graber-Vakil, Faber-Pandharipande). -/
def topDegree (g n : ℤ) : Space → ℤ
  | .smooth => g - 1 + delta 0 g - delta 0 n
  | .rationalTails => g - 2 + n - delta 0 g
  | .compactType => 2 * g - 3 + n
  | .stable => 3 * g - 3 + n

/-- Virtual cohomological dimension (Harer), or Mondello's upper bound for the two middle cases. -/
def vcd (g n : ℤ) : Space → ℤ
  | .smooth => 4 * g - 4 + n + delta 0 g - delta 0 n
  | .rationalTails => 4 * g - 5 + 2 * n - delta 0 g
  | .compactType => 5 * g - 6 + 2 * n
  | .stable => 6 * g - 6 + 2 * n

theorem main :
    -- vanishing on a union of a + 1 members of an intersection stable class
    (∀ (T : Type) [TopologicalSpace T] (A : Set (Opens T)) (F : AbSheaf T)
      (d : ℕ), (∀ U ∈ A, ∀ V ∈ A, U ⊓ V ∈ A) → (∀ U ∈ A, VanishAbove F U d) →
      ∀ (a : ℕ) (V : Fin (a + 1) → Opens T), (∀ i, V i ∈ A) → VanishAbove F (⨆ i, V i) (d + a)) ∧
    -- hence both invariants are bounded by a, up to the shift d, and sharpness gives the equation
    (∀ (T : Type) [TopologicalSpace T] (A : Set (Opens T)) (L : AbSheaf T)
      (Omega : ℕ → AbSheaf T) (d : ℕ), (∀ U ∈ A, ∀ V ∈ A, U ⊓ V ∈ A) →
      (∀ U ∈ A, VanishAbove L U d) → (∀ U ∈ A, ∀ c, VanishAbove (Omega c) U 0) →
      ∀ (a : ℕ) (V : Fin (a + 1) → Opens T), (∀ i, V i ∈ A) →
        (∀ n ∈ degrees L (⨆ i, V i), n ≤ d + a) ∧ (∀ c ∈ hodgeDegrees Omega (⨆ i, V i), c ≤ a) ∧
        (d + a ∈ degrees L (⨆ i, V i) → a ∈ hodgeDegrees Omega (⨆ i, V i) →
          ∀ v t : ℕ, IsGreatest (degrees L (⨆ i, V i)) v →
            IsGreatest (hodgeDegrees Omega (⨆ i, V i)) t → v = t + d)) ∧
    -- the table of the question
    (∀ (g n : ℤ) (s : Space), vcd g n s - topDegree g n s = 3 * g - 3 + n) := by
  sorry

end OMA.S_mo_139013
