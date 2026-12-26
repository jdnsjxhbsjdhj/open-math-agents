import OMAReductions.R_mo_257045_R2

/-!
Split H2 at ν = 300.
-/

namespace OMA.R_mo_257045_R2_H2_R1

def H1 : Prop :=
  ∀ ν g n : ℕ, ν ≤ 300 → 3 ≤ ν → 5 ≤ g → ∀ G : SimpleGraph (Fin n),
    OMA.S_mo_257045.IsCage ν g n G → G.IsHamiltonian ∨ Nonempty (G ≃g OMA.S_mo_257045.petersen)

def H2 : Prop :=
  ∀ ν g n : ℕ, 300 < ν → 3 ≤ ν → 5 ≤ g → ∀ G : SimpleGraph (Fin n),
    OMA.S_mo_257045.IsCage ν g n G → G.IsHamiltonian ∨ Nonempty (G ≃g OMA.S_mo_257045.petersen)

theorem main : H1 → H2 → OMA.R_mo_257045_R2.H2 := by
  intro h1 h2 ν g n
  by_cases h : ν ≤ 300
  · exact h1 ν g n h
  · exact h2 ν g n (Nat.lt_of_not_ge h)

end OMA.R_mo_257045_R2_H2_R1
