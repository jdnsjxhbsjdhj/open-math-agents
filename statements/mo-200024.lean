import Mathlib

/-!
Source: https://mathoverflow.net/questions/200024
Credit: @Kay0k1

Direct geometric Borel-Weil theorem for SU(2) on CP^1 = SU(2)/U(1) without
complexification or Lie algebra machinery: for every degree d in N, the
space V_d of global holomorphic sections of O(d) (modeled explicitly as
homogeneous polynomials of degree d in two complex variables z_0, z_1)
carries a representation of SU(2) by (g . f)(z) = f(g^T z), has exact
diagonal torus weights 2k - d (k = 0, ..., d) with multiplicity 1, and is
irreducible as a C-representation of SU(2) (every nonzero SU(2)-invariant
subspace equals V_d).
-/

namespace OMA.S_mo_200024

abbrev HomogPoly (d : ℕ) : Submodule ℂ ((Fin 2 → ℂ) → ℂ) :=
  Submodule.span ℂ (Set.range (fun k : Fin (d + 1) =>
    fun z : Fin 2 → ℂ => z 0 ^ (d - k.val) * z 1 ^ k.val))

def mono (d : ℕ) (k : Fin (d + 1)) : (Fin 2 → ℂ) → ℂ :=
  fun z => z 0 ^ (d - k.val) * z 1 ^ k.val

def su2Act (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) (f : (Fin 2 → ℂ) → ℂ) :
    (Fin 2 → ℂ) → ℂ :=
  fun z => f (fun i => ∑ j : Fin 2, g.1 j i * z j)

theorem main :
  ∀ d : ℕ,
    (∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ f : (Fin 2 → ℂ) → ℂ,
      f ∈ HomogPoly d → su2Act g f ∈ HomogPoly d) ∧
    (∀ θ : ℝ, ∀ k : Fin (d + 1),
      let D : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
        ⟨Matrix.diagonal ![Complex.exp (Complex.I * θ), Complex.exp (-(Complex.I * θ))],
          by
            constructor
            · rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff]
              ext i j
              fin_cases i <;> fin_cases j <;>
                simp [Matrix.mul_apply, Matrix.diagonal] <;>
                rw [← Complex.exp_conj, ← Complex.exp_add] <;>
                simp [Complex.conj_I, Complex.conj_ofReal]
            · simp [Matrix.det_diagonal, ← Complex.exp_add]⟩
      su2Act D (mono d k) =
        (Complex.exp (Complex.I * ((((d : ℤ) - 2 * (k.val : ℤ) : ℤ) : ℂ) * θ))) • mono d k) ∧
    (∀ W : Submodule ℂ ((Fin 2 → ℂ) → ℂ),
      W ≤ HomogPoly d →
      (∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ f ∈ W, su2Act g f ∈ W) →
      W ≠ ⊥ → W = HomogPoly d) := by
  sorry

end OMA.S_mo_200024
