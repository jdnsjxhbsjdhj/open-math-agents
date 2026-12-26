import Mathlib

/-!
# What a geometric realization says about representations: the case of sl2

Source: https://mathoverflow.net/questions/458213
Credit: @Kay0k1

The post asks what geometric realizations of irreducible representations of a Lie algebra, such as
the Bott-Borel-Weil construction, allow one to say about the representations. This file treats the
smallest case, the Lie algebra sl2 acting on sections of line bundles on the projective line.

Setting. A section of the line bundle O(n) is a pair of polynomials (p, q), one on each of the two
standard charts, with p(z) = z^n q(1/z) for all nonzero z. The Lie algebra acts by first order
differential operators on both charts. A representation of sl2 is given by operators E, F, H with
the standard commutation relations.

The theorem states:
1. For n < 0 there are no nonzero sections.
2. For n ≥ 0 the space of sections has dimension n + 1 and is an irreducible representation.
3. Every finite dimensional irreducible representation of sl2 is isomorphic to the space of
   sections of O(n) for exactly one natural number n.
4. The torus acts on the sections compatibly with H, and its character is a sum of two
   contributions, one for each of its fixed points on the projective line.

So for sl2 the geometry produces all irreducible representations and computes their characters
from local data at fixed points.

Scope: sl2 only. Other Lie algebras, higher cohomology and categories of sheaves are not treated.
-/

namespace OMA.S_mo_458213

open Polynomial

noncomputable section

/-- A representation of `sl2` on `V`. -/
structure Sl2Rep (V : Type) [AddCommGroup V] [Module ℂ V] where
  E : Module.End ℂ V
  F : Module.End ℂ V
  H : Module.End ℂ V
  lie_E_F : ∀ v, E (F v) - F (E v) = H v
  lie_H_E : ∀ v, H (E v) - E (H v) = (2 : ℂ) • E v
  lie_H_F : ∀ v, H (F v) - F (H v) = -((2 : ℂ) • F v)

/-- The representation is irreducible. -/
def Sl2Rep.IsIrred {V : Type} [AddCommGroup V] [Module ℂ V] (R : Sl2Rep V) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule ℂ V, (∀ u ∈ U, R.E u ∈ U ∧ R.F u ∈ U ∧ R.H u ∈ U) →
    U = ⊥ ∨ U = ⊤

/-- Isomorphism of representations. -/
def Sl2Rep.Iso {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (R : Sl2Rep V) (S : Sl2Rep W) : Prop :=
  ∃ e : V ≃ₗ[ℂ] W, ∀ v, e (R.E v) = S.E (e v) ∧ e (R.F v) = S.F (e v) ∧ e (R.H v) = S.H (e v)

/-- Global sections of `O(n)` on the projective line. -/
def Sections (n : ℤ) : Submodule ℂ (ℂ[X] × ℂ[X]) where
  carrier := {s | ∀ z : ℂ, z ≠ 0 → s.1.eval z = z ^ n * s.2.eval z⁻¹}
  add_mem' := by
    intro a b ha hb z hz
    show (a.1 + b.1).eval z = z ^ n * (a.2 + b.2).eval z⁻¹
    rw [eval_add, eval_add, ha z hz, hb z hz, mul_add]
  zero_mem' := by
    intro z _
    show (0 : ℂ[X]).eval z = z ^ n * (0 : ℂ[X]).eval z⁻¹
    rw [eval_zero, eval_zero, mul_zero]
  smul_mem' := by
    intro c a ha z hz
    show (c • a.1).eval z = z ^ n * (c • a.2).eval z⁻¹
    rw [eval_smul, eval_smul, ha z hz, smul_eq_mul, smul_eq_mul]
    ring

/-- The operator `E` in the two charts. -/
def opE (n : ℤ) : Module.End ℂ (ℂ[X] × ℂ[X]) where
  toFun s := (C (n : ℂ) * X * s.1 - X ^ 2 * derivative s.1, derivative s.2)
  map_add' a b := Prod.ext
    (by show C (n : ℂ) * X * (a.1 + b.1) - X ^ 2 * derivative (a.1 + b.1) =
          (C (n : ℂ) * X * a.1 - X ^ 2 * derivative a.1) +
            (C (n : ℂ) * X * b.1 - X ^ 2 * derivative b.1)
        rw [derivative_add]; ring)
    (derivative_add (f := a.2) (g := b.2))
  map_smul' c a := Prod.ext
    (by show C (n : ℂ) * X * (c • a.1) - X ^ 2 * derivative (c • a.1) =
          c • (C (n : ℂ) * X * a.1 - X ^ 2 * derivative a.1)
        rw [derivative_smul]; simp only [smul_eq_C_mul]; ring)
    (derivative_smul c a.2)

/-- The operator `F` in the two charts. -/
def opF (n : ℤ) : Module.End ℂ (ℂ[X] × ℂ[X]) where
  toFun s := (derivative s.1, C (n : ℂ) * X * s.2 - X ^ 2 * derivative s.2)
  map_add' a b := Prod.ext
    (derivative_add (f := a.1) (g := b.1))
    (by show C (n : ℂ) * X * (a.2 + b.2) - X ^ 2 * derivative (a.2 + b.2) =
          (C (n : ℂ) * X * a.2 - X ^ 2 * derivative a.2) +
            (C (n : ℂ) * X * b.2 - X ^ 2 * derivative b.2)
        rw [derivative_add]; ring)
  map_smul' c a := Prod.ext
    (derivative_smul c a.1)
    (by show C (n : ℂ) * X * (c • a.2) - X ^ 2 * derivative (c • a.2) =
          c • (C (n : ℂ) * X * a.2 - X ^ 2 * derivative a.2)
        rw [derivative_smul]; simp only [smul_eq_C_mul]; ring)

/-- The operator `H` in the two charts. -/
def opH (n : ℤ) : Module.End ℂ (ℂ[X] × ℂ[X]) where
  toFun s := (C 2 * (X * derivative s.1) - C (n : ℂ) * s.1,
    C (n : ℂ) * s.2 - C 2 * (X * derivative s.2))
  map_add' a b := Prod.ext
    (by show C 2 * (X * derivative (a.1 + b.1)) - C (n : ℂ) * (a.1 + b.1) =
          (C 2 * (X * derivative a.1) - C (n : ℂ) * a.1) +
            (C 2 * (X * derivative b.1) - C (n : ℂ) * b.1)
        rw [derivative_add]; ring)
    (by show C (n : ℂ) * (a.2 + b.2) - C 2 * (X * derivative (a.2 + b.2)) =
          (C (n : ℂ) * a.2 - C 2 * (X * derivative a.2)) +
            (C (n : ℂ) * b.2 - C 2 * (X * derivative b.2))
        rw [derivative_add]; ring)
  map_smul' c a := Prod.ext
    (by show C 2 * (X * derivative (c • a.1)) - C (n : ℂ) * (c • a.1) =
          c • (C 2 * (X * derivative a.1) - C (n : ℂ) * a.1)
        rw [derivative_smul]; simp only [smul_eq_C_mul]; ring)
    (by show C (n : ℂ) * (c • a.2) - C 2 * (X * derivative (c • a.2)) =
          c • (C (n : ℂ) * a.2 - C 2 * (X * derivative a.2))
        rw [derivative_smul]; simp only [smul_eq_C_mul]; ring)

/-- The representation of `sl2` on the sections of `O(n)`. -/
def sectionRep (n : ℤ) : Sl2Rep (Sections n) :=
  have D : ∀ s ∈ Sections n, ∀ z : ℂ, z ≠ 0 → (derivative s.1).eval z =
      z ^ n * (n * z⁻¹ * s.2.eval z⁻¹ - z⁻¹ ^ 2 * (derivative s.2).eval z⁻¹) := by
    intro s hs z hz
    have h1 : HasDerivAt (fun y : ℂ => s.1.eval y) ((derivative s.1).eval z) z :=
      s.1.hasDerivAt z
    have h2 : HasDerivAt (fun y : ℂ => s.2.eval y⁻¹)
        ((derivative s.2).eval z⁻¹ * (-(z ^ 2)⁻¹)) z :=
      HasDerivAt.comp z (s.2.hasDerivAt z⁻¹) (hasDerivAt_inv hz)
    have h3 := (hasDerivAt_zpow n z (Or.inl hz)).mul h2
    have h4 : (fun y : ℂ => s.1.eval y) =ᶠ[nhds z] fun y => y ^ n * s.2.eval y⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz] with y hy using hs y hy
    have h5 := h1.unique (h3.congr_of_eventuallyEq h4)
    rw [h5, zpow_sub_one₀ hz, inv_pow]
    ring
  { E := (opE n).restrict (p := Sections n) (q := Sections n) fun s hs z hz => by
      show (C (n : ℂ) * X * s.1 - X ^ 2 * derivative s.1).eval z =
        z ^ n * (derivative s.2).eval z⁻¹
      simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow]
      rw [D s hs z hz, hs z hz]
      field_simp
      ring
    F := (opF n).restrict (p := Sections n) (q := Sections n) fun s hs z hz => by
      show (derivative s.1).eval z =
        z ^ n * (C (n : ℂ) * X * s.2 - X ^ 2 * derivative s.2).eval z⁻¹
      simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow]
      exact D s hs z hz
    H := (opH n).restrict (p := Sections n) (q := Sections n) fun s hs z hz => by
      show (C 2 * (X * derivative s.1) - C (n : ℂ) * s.1).eval z =
        z ^ n * (C (n : ℂ) * s.2 - C 2 * (X * derivative s.2)).eval z⁻¹
      simp only [eval_sub, eval_mul, eval_C, eval_X]
      rw [D s hs z hz, hs z hz]
      field_simp
      ring
    lie_E_F := fun s => Subtype.ext (Prod.ext
      (by show (C (n : ℂ) * X * derivative s.1.1 - X ^ 2 * derivative (derivative s.1.1)) -
            derivative (C (n : ℂ) * X * s.1.1 - X ^ 2 * derivative s.1.1) =
              C 2 * (X * derivative s.1.1) - C (n : ℂ) * s.1.1
          simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, derivative_X_pow]
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          ring)
      (by show derivative (C (n : ℂ) * X * s.1.2 - X ^ 2 * derivative s.1.2) -
            (C (n : ℂ) * X * derivative s.1.2 - X ^ 2 * derivative (derivative s.1.2)) =
              C (n : ℂ) * s.1.2 - C 2 * (X * derivative s.1.2)
          simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, derivative_X_pow]
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          ring))
    lie_H_E := fun s => Subtype.ext (Prod.ext
      (by show (C 2 * (X * derivative (C (n : ℂ) * X * s.1.1 - X ^ 2 * derivative s.1.1)) -
            C (n : ℂ) * (C (n : ℂ) * X * s.1.1 - X ^ 2 * derivative s.1.1)) -
            (C (n : ℂ) * X * (C 2 * (X * derivative s.1.1) - C (n : ℂ) * s.1.1) -
              X ^ 2 * derivative (C 2 * (X * derivative s.1.1) - C (n : ℂ) * s.1.1)) =
            (2 : ℂ) • (C (n : ℂ) * X * s.1.1 - X ^ 2 * derivative s.1.1)
          simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
            smul_eq_C_mul]
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, C_ofNat]
          ring)
      (by show (C (n : ℂ) * derivative s.1.2 - C 2 * (X * derivative (derivative s.1.2))) -
            derivative (C (n : ℂ) * s.1.2 - C 2 * (X * derivative s.1.2)) =
              (2 : ℂ) • derivative s.1.2
          simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, smul_eq_C_mul]
          ring))
    lie_H_F := fun s => Subtype.ext (Prod.ext
      (by show (C 2 * (X * derivative (derivative s.1.1)) - C (n : ℂ) * derivative s.1.1) -
            derivative (C 2 * (X * derivative s.1.1) - C (n : ℂ) * s.1.1) =
              -((2 : ℂ) • derivative s.1.1)
          simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, smul_eq_C_mul]
          ring)
      (by show (C (n : ℂ) * (C (n : ℂ) * X * s.1.2 - X ^ 2 * derivative s.1.2) -
            C 2 * (X * derivative (C (n : ℂ) * X * s.1.2 - X ^ 2 * derivative s.1.2))) -
            (C (n : ℂ) * X * (C (n : ℂ) * s.1.2 - C 2 * (X * derivative s.1.2)) -
              X ^ 2 * derivative (C (n : ℂ) * s.1.2 - C 2 * (X * derivative s.1.2))) =
            -((2 : ℂ) • (C (n : ℂ) * X * s.1.2 - X ^ 2 * derivative s.1.2))
          simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
            smul_eq_C_mul]
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, C_ofNat]
          ring)) }

/-- The action of the diagonal torus of `SL2` on the sections of `O(n)`. In the first chart it is
the substitution of `t ^ 2 * z` for `z`, scaled by `t ^ (-n)`. Its fixed points are the origins
of the two charts. -/
def torus (n : ℤ) (t : ℂˣ) : Module.End ℂ (Sections n) where
  toFun s := ⟨(C ((t : ℂ) ^ (-n)) * s.1.1.comp (C ((t : ℂ) ^ 2) * X),
      C ((t : ℂ) ^ n) * s.1.2.comp (C (((t : ℂ) ^ 2)⁻¹) * X)), fun z hz => by
    have ht : (t : ℂ) ≠ 0 := t.ne_zero
    show (C ((t : ℂ) ^ (-n)) * s.1.1.comp (C ((t : ℂ) ^ 2) * X)).eval z =
      z ^ n * (C ((t : ℂ) ^ n) * s.1.2.comp (C (((t : ℂ) ^ 2)⁻¹) * X)).eval z⁻¹
    simp only [eval_mul, eval_C, eval_comp, eval_X]
    rw [s.2 _ (mul_ne_zero (pow_ne_zero 2 ht) hz), mul_inv, mul_zpow, zpow_neg]
    have h : ((t : ℂ) ^ 2) ^ n = (t : ℂ) ^ n * (t : ℂ) ^ n := by rw [pow_two, mul_zpow]
    rw [h]
    have h' : (t : ℂ) ^ n ≠ 0 := zpow_ne_zero n ht
    field_simp⟩
  map_add' a b := Subtype.ext (Prod.ext
    (by show C ((t : ℂ) ^ (-n)) * (a.1.1 + b.1.1).comp (C ((t : ℂ) ^ 2) * X) =
          C ((t : ℂ) ^ (-n)) * a.1.1.comp (C ((t : ℂ) ^ 2) * X) +
            C ((t : ℂ) ^ (-n)) * b.1.1.comp (C ((t : ℂ) ^ 2) * X)
        rw [add_comp, mul_add])
    (by show C ((t : ℂ) ^ n) * (a.1.2 + b.1.2).comp (C (((t : ℂ) ^ 2)⁻¹) * X) =
          C ((t : ℂ) ^ n) * a.1.2.comp (C (((t : ℂ) ^ 2)⁻¹) * X) +
            C ((t : ℂ) ^ n) * b.1.2.comp (C (((t : ℂ) ^ 2)⁻¹) * X)
        rw [add_comp, mul_add]))
  map_smul' c a := Subtype.ext (Prod.ext
    (by show C ((t : ℂ) ^ (-n)) * (c • a.1.1).comp (C ((t : ℂ) ^ 2) * X) =
          c • (C ((t : ℂ) ^ (-n)) * a.1.1.comp (C ((t : ℂ) ^ 2) * X))
        rw [smul_comp, mul_smul_comm])
    (by show C ((t : ℂ) ^ n) * (c • a.1.2).comp (C (((t : ℂ) ^ 2)⁻¹) * X) =
          c • (C ((t : ℂ) ^ n) * a.1.2.comp (C (((t : ℂ) ^ 2)⁻¹) * X))
        rw [smul_comp, mul_smul_comm]))

theorem main :
    (∀ n : ℤ, n < 0 → Sections n = ⊥) ∧
    (∀ n : ℕ, Module.finrank ℂ (Sections n) = n + 1 ∧ (sectionRep n).IsIrred) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (R : Sl2Rep V),
      R.IsIrred → ∃! n : ℕ, (sectionRep n).Iso R) ∧
    (∀ (n : ℕ) (t : ℂˣ),
      (∀ (m : ℤ) (s : Sections n), (sectionRep n).H s = (m : ℂ) • s →
        torus n t s = ((t : ℂ) ^ m) • s) ∧
      ((t : ℂ) ^ 2 ≠ 1 → LinearMap.trace ℂ (Sections n) (torus n t) =
        (t : ℂ) ^ n / (1 - ((t : ℂ) ^ 2)⁻¹) + ((t : ℂ) ^ n)⁻¹ / (1 - (t : ℂ) ^ 2))) := by
  sorry

end

end OMA.S_mo_458213
