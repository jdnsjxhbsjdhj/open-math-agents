import Mathlib

namespace OMA.S_mo_328575

abbrev G := Matrix.specialUnitaryGroup (Fin 2) ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/- Product of commutators of the surface relation. -/
def rel {g : ℕ} (A B : Fin g → G) : G := (List.ofFn fun i => A i * B i * (A i)⁻¹ * (B i)⁻¹).prod

/- Irreducibility of the surface generators, and of all generators of the Seifert manifold:
   only scalar matrices commute with them. -/
def Irr {g : ℕ} (A B : Fin g → G) : Prop :=
  ∀ M : Mat, (∀ i, Commute M (A i : Mat) ∧ Commute M (B i : Mat)) → ∃ c : ℂ, M = c • 1

def IrrS {g : ℕ} (A B : Fin g → G) (H : G) : Prop :=
  ∀ M : Mat, (∀ i, Commute M (A i : Mat) ∧ Commute M (B i : Mat)) → Commute M (H : Mat) →
    ∃ c : ℂ, M = c • 1

/- SU(2) representations of the fundamental group of the circle bundle M(g,p):
   the fibre h is central and the product of commutators equals h ^ p. -/
def Rep {g : ℕ} (p : ℤ) (A B : Fin g → G) (H : G) : Prop :=
  (∀ i, Commute H (A i) ∧ Commute H (B i)) ∧ rel A B = H ^ p

theorem main :
    (∀ (g : ℕ) (p : ℤ) (A B : Fin g → G) (H : G),
        Rep p A B H ∧ IrrS A B H ↔
          ((H : Mat) = 1 ∨ (H : Mat) = -1) ∧ rel A B = H ^ p ∧ Irr A B) ∧
    (∀ (g : ℕ) (p k : ℤ) (A B : Fin g → G) (H : G),
        Rep p A B H ∧ IrrS A B H ↔ Rep (p + 2 * k) A B H ∧ IrrS A B H) ∧
    (∀ (p : ℤ), Even p → ¬ ∃ (A B : Fin 1 → G) (H : G), Rep p A B H ∧ IrrS A B H) ∧
    (∀ (p : ℤ), Odd p → ∃ (A B : Fin 1 → G) (H : G),
        Rep p A B H ∧ IrrS A B H ∧ (H : Mat) = -1) := by
  sorry

end OMA.S_mo_328575
