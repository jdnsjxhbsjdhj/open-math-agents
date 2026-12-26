import Mathlib

/-!
# A cuspidal character of degree q(q-1)^2/2 of Sp4 over the field with two elements

Source: https://mathoverflow.net/questions/358152

The post asks whether the unipotent cuspidal representation theta_10 of Sp4(F_q), of degree
q(q-1)^2/2, exists in characteristic 2. For q = 2 this degree is 1. Here Sp4(F_2) is the Mathlib
symplectic group of 4 by 4 matrices over ZMod 2 (block form with respect to the form J), and the
unipotent radicals of its two maximal parabolic subgroups are written out in coordinates: the
Siegel radical (stabilizer of a Lagrangian plane) and the Klingen radical (stabilizer of an
isotropic line).

main: both radicals lie in the symplectic group, and there is a character chi of Sp4(F_2) with
values in the units of the integers, i.e. a complex representation of degree 1, with no nonzero
vector fixed by the Siegel radical and none fixed by the Klingen radical. Since every proper
parabolic subgroup is contained in a conjugate of a maximal one, chi is cuspidal.
-/

namespace OMA.S_mo_358152

/-- Unipotent radical of the Siegel parabolic: block matrices 1 S / 0 1 with S symmetric. -/
def siegelRadical : Set (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) :=
  {A | ∃ S : Matrix (Fin 2) (Fin 2) (ZMod 2), S.transpose = S ∧ A = Matrix.fromBlocks 1 S 0 1}

/-- Unipotent radical of the Klingen parabolic (stabilizer of the first basis line). -/
def klingenRadical : Set (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) :=
  {A | ∃ a b c : ZMod 2,
    A = Matrix.fromBlocks !![1, a; 0, 1] !![c, b; b, 0] 0 !![1, 0; a, 1]}

theorem main :
    (∀ A ∈ siegelRadical, A ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2)) ∧
    (∀ A ∈ klingenRadical, A ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2)) ∧
    ∃ χ : Matrix.symplecticGroup (Fin 2) (ZMod 2) →* ℤˣ,
      (∀ z : ℂ, (∀ g : Matrix.symplecticGroup (Fin 2) (ZMod 2), g.1 ∈ siegelRadical →
        (((χ g : ℤˣ) : ℤ) : ℂ) * z = z) → z = 0) ∧
      (∀ z : ℂ, (∀ g : Matrix.symplecticGroup (Fin 2) (ZMod 2), g.1 ∈ klingenRadical →
        (((χ g : ℤˣ) : ℤ) : ℂ) * z = z) → z = 0) := by
  sorry

end OMA.S_mo_358152
