import Mathlib

/-!
# Rank two bundles on P1 x P1 from points and residues, with transition matrices

Source: https://mathoverflow.net/questions/384493

The question asks for an explicit version, with transition functions and residues, of the construction of
Griffiths and Harris of a rank two bundle on the surface P1 x P1 from a finite set of points.

Data: points (p i, q i), i = 0, ..., N, in the affine chart of P1 x P1 with pairwise distinct first coordinates, nonzero
residues rho i, and an integer a. Let P(x) be the product of the x - p i, let u be the interpolation polynomial with
u(p i) = 1 / (P'(p i) rho i), and r the interpolation polynomial with r(p i) = u(p i) q i. Points of P1 x P1 are written in
homogeneous coordinates (x0, x1), (y0, y1), with affine coordinates x = x1/x0 and y = y1/y0.

Four open sets: chart (0, i) is x0 nonzero and y_i nonzero, chart (1, i) is the locus where no x1 - p_j x0 vanishes and y_i is
nonzero. The bundle E is given by the explicit matrices trans, and its section by the explicit vectors sec, equal to
(P(x), (u(x) y1 - r(x) y0)/y_i) on the charts (0, i) and to (1, 0) on the charts (1, i).

The theorem: the charts cover, all entries are regular functions on the overlaps, the
matrices satisfy the cocycle condition, det E = O(a, 1), the section is regular and compatible with the matrices, it vanishes exactly
at the given points, and at each of them the residue of dx dy / (f g), which is the inverse of the Jacobian of the
two components f, g of the section, is rho i. For det E = O(a, 1) the residues are not constrained, since O(a-2, -1) has no sections.
-/

namespace OMA.S_mo_384493

open Polynomial

/-- Pairs of homogeneous coordinates. -/
abbrev Pt : Type := (Fin 2 → ℂ) × (Fin 2 → ℂ)

/-- Points and residues. -/
structure Data (N : ℕ) where
  p : Fin (N + 1) → ℂ
  q : Fin (N + 1) → ℂ
  rho : Fin (N + 1) → ℂ
  p_inj : Function.Injective p
  rho_ne : ∀ i, rho i ≠ 0

variable {N : ℕ} (D : Data N)

noncomputable def Data.P : ℂ[X] := ∏ i, (X - C (D.p i))

noncomputable def Data.u : ℂ[X] :=
  Lagrange.interpolate Finset.univ D.p fun i => (D.P.derivative.eval (D.p i) * D.rho i)⁻¹

noncomputable def Data.r : ℂ[X] :=
  Lagrange.interpolate Finset.univ D.p fun i => D.u.eval (D.p i) * D.q i

/-- The four open sets. -/
def Data.chart (al : Fin 2 × Fin 2) : Set Pt :=
  {z | z.1 ≠ 0 ∧ z.2 al.2 ≠ 0 ∧
    if al.1 = 0 then z.1 0 ≠ 0 else ∀ j, z.1 1 - D.p j * z.1 0 ≠ 0}

/-- The affine coordinate x. -/
noncomputable def ax (z : Pt) : ℂ := z.1 1 / z.1 0

/-- The second component of the section on the charts (0, i). -/
noncomputable def Data.sig (i : Fin 2) (z : Pt) : ℂ :=
  (D.u.eval (ax z) * z.2 1 - D.r.eval (ax z) * z.2 0) / z.2 i

/-- The transition function from the frame of O(a) on x0 nonzero to the frame on the second open set. -/
noncomputable def Data.tw (a : ℤ) (z : Pt) : ℂ := (z.1 0 / (z.1 1 - D.p 0 * z.1 0)) ^ a

/-- Transition matrices: coordinates in the frame al are trans al be times coordinates in the frame be. -/
noncomputable def Data.trans (a : ℤ) (al be : Fin 2 × Fin 2) (z : Pt) : Matrix (Fin 2) (Fin 2) ℂ :=
  if al.1 = be.1 then !![1, 0; 0, z.2 be.2 / z.2 al.2]
  else if al.1 = 1 then
    !![(D.P.eval (ax z))⁻¹, 0;
       -(D.tw a z * (z.2 be.2 / z.2 al.2) * D.sig be.2 z), D.tw a z * (z.2 be.2 / z.2 al.2) * D.P.eval (ax z)]
  else
    !![D.P.eval (ax z), 0;
       D.sig al.2 z, (D.tw a z)⁻¹ * (z.2 be.2 / z.2 al.2) * (D.P.eval (ax z))⁻¹]

/-- The section in the four frames. -/
noncomputable def Data.sec (al : Fin 2 × Fin 2) (z : Pt) : Fin 2 → ℂ :=
  if al.1 = 0 then ![D.P.eval (ax z), D.sig al.2 z] else ![1, 0]

/-- The transition function of O(a, 1). -/
noncomputable def Data.lineTrans (a : ℤ) (al be : Fin 2 × Fin 2) (z : Pt) : ℂ :=
  let e : Fin 2 × Fin 2 → ℂ := fun ga =>
    (if ga.1 = 0 then z.1 0 else z.1 1 - D.p 0 * z.1 0) ^ a * z.2 ga.2
  e be / e al

/-- Regular functions on a subset of P1 x P1: homogeneous of degree zero in both sets of variables, and a quotient of polynomials
with nonvanishing denominator. -/
def IsRegular (S : Set Pt) (f : Pt → ℂ) : Prop :=
  (∃ A B : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ, ∀ z ∈ S,
    MvPolynomial.eval (Sum.elim z.1 z.2) B ≠ 0 ∧
    f z = MvPolynomial.eval (Sum.elim z.1 z.2) A / MvPolynomial.eval (Sum.elim z.1 z.2) B) ∧
  ∀ z ∈ S, ∀ s t : ℂ, s ≠ 0 → t ≠ 0 → f (s • z.1, t • z.2) = f z

theorem main : ∀ (N : ℕ) (D : Data N) (a : ℤ),
    -- the charts cover the surface
    (∀ z : Pt, z.1 ≠ 0 → z.2 ≠ 0 → ∃ al, z ∈ D.chart al) ∧
    -- the transition matrices are regular, invertible, and form a cocycle
    (∀ al be i j, IsRegular (D.chart al ∩ D.chart be) fun z => D.trans a al be z i j) ∧
    (∀ al z, z ∈ D.chart al → D.trans a al al z = 1) ∧
    (∀ al be ga z, z ∈ D.chart al → z ∈ D.chart be → z ∈ D.chart ga →
      D.trans a al be z * D.trans a be ga z = D.trans a al ga z) ∧
    -- the determinant is O(a, 1)
    (∀ al be z, z ∈ D.chart al → z ∈ D.chart be → (D.trans a al be z).det = D.lineTrans a al be z) ∧
    -- the section is regular and global
    (∀ al i, IsRegular (D.chart al) fun z => D.sec al z i) ∧
    (∀ al be z, z ∈ D.chart al → z ∈ D.chart be →
      (D.trans a al be z).mulVec (D.sec be z) = D.sec al z) ∧
    -- its zeros are the given points
    (∀ al z, z ∈ D.chart al → (D.sec al z = 0 ↔
      ∃ i, z.1 1 = D.p i * z.1 0 ∧ z.2 1 = D.q i * z.2 0)) ∧
    -- the residues are the given numbers
    (∀ i, ∃ fx fy gx gy : ℂ,
      HasDerivAt (fun x => D.sec (0, 0) (![1, x], ![1, D.q i]) 0) fx (D.p i) ∧
      HasDerivAt (fun y => D.sec (0, 0) (![1, D.p i], ![1, y]) 0) fy (D.q i) ∧
      HasDerivAt (fun x => D.sec (0, 0) (![1, x], ![1, D.q i]) 1) gx (D.p i) ∧
      HasDerivAt (fun y => D.sec (0, 0) (![1, D.p i], ![1, y]) 1) gy (D.q i) ∧
      fx * gy - fy * gx ≠ 0 ∧ (fx * gy - fy * gx)⁻¹ = D.rho i) := by
  sorry

end OMA.S_mo_384493
