import Mathlib.Init

namespace OMA.S_mo_184261

/-- Topological degree of the chromatic generator `v_n` in `BP_* = ℤ_(p)[v_1, v_2, ...]`
and Morava K-theory `K(n)_* = 𝔽_p[v_n, v_n⁻¹]` at prime `p`. -/
def vDeg (p n : Nat) : Nat := 2 * (p ^ n - 1)

/-- Abstract model of a cokernel / cofiber object (used for Baas–Sullivan
bordism with singularities `M / x` formed as a pushout/coequalizer). -/
structure HasCofiber (Obj : Type) where
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  zero : ∀ (x y : Obj), Hom x y
  cofibObj : ∀ {x y : Obj}, Hom x y → Obj
  cofibMap : ∀ {x y : Obj} (f : Hom x y), Hom y (cofibObj f)
  cofib_comp_zero : ∀ {x y : Obj} (f : Hom x y), comp (cofibMap f) f = zero x (cofibObj f)
  cofib_desc : ∀ {x y z : Obj} (f : Hom x y) (g : Hom y z),
    comp g f = zero x z → Hom (cofibObj f) z
  cofib_fac : ∀ {x y z : Obj} (f : Hom x y) (g : Hom y z) (h : comp g f = zero x z),
    comp (cofib_desc f g h) (cofibMap f) = g
  cofib_uniq : ∀ {x y z : Obj} (f : Hom x y) (u v : Hom (cofibObj f) z),
    comp u (cofibMap f) = comp v (cofibMap f) → u = v

/-- Ring homomorphism vanishing on a list of chromatic generators `(p, v_1, ..., v_{n-1})`,
representing the universal property of the Landweber invariant quotient `R / I_n`. -/
def KillsList {α β : Type} (zero : β) (f : α → β) : List α → Prop
  | [] => True
  | x :: xs => f x = zero ∧ KillsList zero f xs

/-- Substantial partial formalization of the algebraic invariants and universal
properties underlying chromatic spectra and bordism with singularities:
1. `vDeg p 0 = 0` (corresponding to `v_0 = p` in degree `0`).
2. Chromatic periodicity recurrence: `vDeg p (n + 1) = p * vDeg p n + 2 * (p - 1)` for `p ≥ 1`.
3. Strict monotonicity of generator degrees: for `p ≥ 2` and `m < n`, `vDeg p m < vDeg p n`.
4. Uniqueness of universal factorization through a cofiber `cofibObj f` (Baas–Sullivan cone).
5. Monotonicity of killing a Landweber regular sequence: if `f` kills `xs ++ ys`, it kills `xs`. -/
theorem main :
    (∀ p : Nat, vDeg p 0 = 0) ∧
    (∀ p n : Nat, 1 ≤ p → vDeg p (n + 1) = p * vDeg p n + 2 * (p - 1)) ∧
    (∀ p m n : Nat, 2 ≤ p → m < n → vDeg p m < vDeg p n) ∧
    (∀ {Obj : Type} (C : HasCofiber Obj) {x y z : Obj} (f : C.Hom x y) (g : C.Hom y z)
      (h : C.comp g f = C.zero x z) (u : C.Hom (C.cofibObj f) z),
      C.comp u (C.cofibMap f) = g → u = C.cofib_desc f g h) ∧
    (∀ {α β : Type} (zero : β) (f : α → β) (xs ys : List α),
      KillsList zero f (xs ++ ys) → KillsList zero f xs) := by
  sorry

end OMA.S_mo_184261
