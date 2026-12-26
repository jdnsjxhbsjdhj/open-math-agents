import Mathlib

/- Orbits on the semi infinite flag manifold for SL2 over an arbitrary valued field (for instance Laurent
series). The semi infinite flag manifold is G(K) modulo the lower unipotent group N(K) and the integral torus.
The Iwahori group acts on the left. Every element of G(K) lies in a double coset of exactly one affine Weyl
group element: a choice of the finite Weyl element (a Boolean) and a translation, recorded by the valuation
of the entry t. Integral torus factors are contained in the Iwahori group after moving them past the
representative. -/
namespace OMA.S_mo_82424

open Matrix

variable {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

def Iwahori (v : Valuation K Γ) (i : Matrix (Fin 2) (Fin 2) K) : Prop :=
  i.det = 1 ∧ v (i 0 0) ≤ 1 ∧ v (i 0 1) ≤ 1 ∧ v (i 1 0) < 1 ∧ v (i 1 1) ≤ 1

def LowerUnipotent (n : Matrix (Fin 2) (Fin 2) K) : Prop :=
  n 0 0 = 1 ∧ n 0 1 = 0 ∧ n 1 1 = 1

def weylRep (s : Bool) (t : K) : Matrix (Fin 2) (Fin 2) K :=
  if s then !![0, t; -t⁻¹, 0] else !![t⁻¹, 0; 0, t]

theorem main : ∀ (K : Type) [Field K] (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ),
    (∀ g : Matrix (Fin 2) (Fin 2) K, g.det = 1 →
      ∃ (s : Bool) (t : K) (i n : Matrix (Fin 2) (Fin 2) K),
        t ≠ 0 ∧ Iwahori v i ∧ LowerUnipotent n ∧ g = i * weylRep s t * n) ∧
    (∀ (s s' : Bool) (t t' : K) (i i' n n' : Matrix (Fin 2) (Fin 2) K), t ≠ 0 → t' ≠ 0 →
      Iwahori v i → Iwahori v i' → LowerUnipotent n → LowerUnipotent n' →
      i * weylRep s t * n = i' * weylRep s' t' * n' → s = s' ∧ v t = v t') := by
  sorry

end OMA.S_mo_82424
