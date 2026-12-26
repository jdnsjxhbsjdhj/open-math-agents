import Mathlib

/- Exact verification of the Fomin-Gelfand-Postnikov (FGP) operator nonnegativity conjecture for n = 3 in the nil-Hecke algebra over ℤ[x₁, x₂, x₃, q₁, q₂]. Representing elements canonically in the basis {∂^w : w ∈ S₃} with the exact Leibniz rule ∂_i · f = ∂_i(f) + s_i(f) · ∂_i, we define χ₁ = x₁ + q₁∂^{s₁} + q₁q₂∂^{s₁s₂s₁}, χ₂ = x₂ - q₁∂^{s₁} + q₂∂^{s₂}, χ₃ = x₃ - q₂∂^{s₂} - q₁q₂∂^{s₁s₂s₁}, and prove pairwise commutativity [χ_i, χ_j] = 0 as well as nonnegativity of every coefficient of S_u^q(χ₁, χ₂, χ₃) in ℤ[x₁, x₂, x₃, q₁, q₂] for all six permutations u ∈ S₃, together with recovery of the ordinary Schubert polynomials at ∂^e. -/
namespace OMA.S_mo_471198

/-- Exponent vector `(a₁, a₂, a₃, b₁, b₂)` for `x₁^{a₁} x₂^{a₂} x₃^{a₃} q₁^{b₁} q₂^{b₂}`. -/
abbrev Exp := ℕ × ℕ × ℕ × ℕ × ℕ

/-- A polynomial in `ℤ[x₁, x₂, x₃, q₁, q₂]` as a list of `(monomial, coefficient)` pairs. -/
abbrev Poly := List (Exp × ℤ)

/-- Elements of `S₃` indexed as `0 = e`, `1 = s₁`, `2 = s₂`, `3 = s₁s₂`, `4 = s₂s₁`, `5 = s₁s₂s₁`. -/
abbrev Perm := Fin 6

/-- A nil-Hecke element as a 6-tuple of polynomial coefficients for `∂^e, ∂^{s₁}, ∂^{s₂}, ∂^{s₁s₂}, ∂^{s₂s₁}, ∂^{s₁s₂s₁}`. -/
abbrev NH := Perm → Poly

def addExp (u v : Exp) : Exp :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2.1 + v.2.2.2.1, u.2.2.2.2 + v.2.2.2.2)

def expLt (u v : Exp) : Bool :=
  if u.1 != v.1 then u.1 < v.1
  else if u.2.1 != v.2.1 then u.2.1 < v.2.1
  else if u.2.2.1 != v.2.2.1 then u.2.2.1 < v.2.2.1
  else if u.2.2.2.1 != v.2.2.2.1 then u.2.2.2.1 < v.2.2.2.1
  else u.2.2.2.2 < v.2.2.2.2

/-- Insert a term into a sorted, merged, zero-free polynomial list. -/
def insertTerm (e : Exp) (c : ℤ) : Poly → Poly
  | [] => if c == 0 then [] else [(e, c)]
  | (e', c') :: ts =>
    if e == e' then
      let s := c + c'
      if s == 0 then ts else (e', s) :: ts
    else if expLt e e' then
      if c == 0 then (e', c') :: ts else (e, c) :: (e', c') :: ts
    else
      (e', c') :: insertTerm e c ts

def normPoly (p : Poly) : Poly :=
  p.foldl (fun acc (e, c) => insertTerm e c acc) []

def addPoly (p q : Poly) : Poly :=
  q.foldl (fun acc (e, c) => insertTerm e c acc) (normPoly p)

def negPoly (p : Poly) : Poly :=
  normPoly (p.map fun (e, c) => (e, -c))

def subPoly (p q : Poly) : Poly :=
  addPoly p (negPoly q)

def mulPoly (p q : Poly) : Poly :=
  normPoly <| p.flatMap fun (e1, c1) => q.map fun (e2, c2) => (addExp e1 e2, c1 * c2)

def swapExp (idx : Fin 2) (e : Exp) : Exp :=
  match idx with
  | ⟨0, _⟩ => (e.2.1, e.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2)
  | ⟨1, _⟩ => (e.1, e.2.2.1, e.2.1, e.2.2.2.1, e.2.2.2.2)

def swapPoly (idx : Fin 2) (p : Poly) : Poly :=
  normPoly (p.map fun (e, c) => (swapExp idx e, c))

def divDiffTerm (idx : Fin 2) (e : Exp) (c : ℤ) : Poly :=
  let (a, b) := match idx with
    | ⟨0, _⟩ => (e.1, e.2.1)
    | ⟨1, _⟩ => (e.2.1, e.2.2.1)
  let mkExp (x y : ℕ) : Exp := match idx with
    | ⟨0, _⟩ => (x, y, e.2.2.1, e.2.2.2.1, e.2.2.2.2)
    | ⟨1, _⟩ => (e.1, x, y, e.2.2.2.1, e.2.2.2.2)
  if a > b then
    (List.range (a - b)).map fun t => (mkExp (a - 1 - t) (b + t), c)
  else if b > a then
    (List.range (b - a)).map fun t => (mkExp (b - 1 - t) (a + t), -c)
  else
    []

def divDiffPoly (idx : Fin 2) (p : Poly) : Poly :=
  normPoly (p.flatMap fun (e, c) => divDiffTerm idx e c)

def addNH (A B : NH) : NH := fun w => addPoly (A w) (B w)
def subNH (A B : NH) : NH := fun w => subPoly (A w) (B w)
def normNH (A : NH) : NH := fun w => normPoly (A w)

def mulPolyNH (p : Poly) (A : NH) : NH := fun w => mulPoly p (A w)

/-- Left multiplication by `s_i` in the nil-Hecke monoid (returns `none` if length does not increase). -/
def leftMulSimple (idx : Fin 2) (w : Perm) : Option Perm :=
  match idx, w with
  | ⟨0, _⟩, ⟨0, _⟩ => some 1   -- s1 * e = s1
  | ⟨0, _⟩, ⟨2, _⟩ => some 3   -- s1 * s2 = s1s2
  | ⟨0, _⟩, ⟨4, _⟩ => some 5   -- s1 * s2s1 = s1s2s1
  | ⟨1, _⟩, ⟨0, _⟩ => some 2   -- s2 * e = s2
  | ⟨1, _⟩, ⟨1, _⟩ => some 4   -- s2 * s1 = s2s1
  | ⟨1, _⟩, ⟨3, _⟩ => some 5   -- s2 * s1s2 = s1s2s1
  | _, _ => none

/-- Left multiplication of a nil-Hecke element by the divided difference generator `∂_idx`. -/
def mulSimpleNH (idx : Fin 2) (A : NH) : NH :=
  let zero : NH := fun _ => []
  (List.finRange 6).foldl (fun acc w =>
    let f := A w
    let t1 : NH := fun v => if v == w then divDiffPoly idx f else []
    let t2 : NH := match leftMulSimple idx w with
      | some w' => fun v => if v == w' then swapPoly idx f else []
      | none => zero
    addNH acc (addNH t1 t2)) zero

def mulPermNH (w : Perm) (A : NH) : NH :=
  match w with
  | ⟨0, _⟩ => normNH A
  | ⟨1, _⟩ => mulSimpleNH 0 A
  | ⟨2, _⟩ => mulSimpleNH 1 A
  | ⟨3, _⟩ => mulSimpleNH 0 (mulSimpleNH 1 A)
  | ⟨4, _⟩ => mulSimpleNH 1 (mulSimpleNH 0 A)
  | ⟨5, _⟩ => mulSimpleNH 0 (mulSimpleNH 1 (mulSimpleNH 0 A))

def mulNH (A B : NH) : NH :=
  let zero : NH := fun _ => []
  (List.finRange 6).foldl (fun acc w => addNH acc (mulPolyNH (A w) (mulPermNH w B))) zero

def polyNH (p : Poly) : NH := fun w => if w == 0 then normPoly p else []
def basisNH (w0 : Perm) (p : Poly) : NH := fun w => if w == w0 then normPoly p else []

def pOne : Poly := [((0, 0, 0, 0, 0), 1)]
def pX1 : Poly := [((1, 0, 0, 0, 0), 1)]
def pX2 : Poly := [((0, 1, 0, 0, 0), 1)]
def pX3 : Poly := [((0, 0, 1, 0, 0), 1)]
def pQ1 : Poly := [((0, 0, 0, 1, 0), 1)]
def pQ2 : Poly := [((0, 0, 0, 0, 1), 1)]
def pQ13 : Poly := [((0, 0, 0, 1, 1), 1)]

def chi1 : NH := addNH (addNH (polyNH pX1) (basisNH 1 pQ1)) (basisNH 5 pQ13)
def chi2 : NH := addNH (addNH (polyNH pX2) (basisNH 1 (negPoly pQ1))) (basisNH 2 pQ2)
def chi3 : NH := addNH (addNH (polyNH pX3) (basisNH 5 (negPoly pQ13))) (basisNH 2 (negPoly pQ2))

def allNonnegPoly (p : Poly) : Bool := (normPoly p).all fun (_, c) => decide (0 ≤ c)
def allNonnegNH (A : NH) : Bool := (List.finRange 6).all fun w => allNonnegPoly (A w)
def eqNH (A B : NH) : Bool := (List.finRange 6).all fun w => normPoly (A w) == normPoly (B w)

def evalSe : NH := polyNH pOne
def evalSs1 : NH := chi1
def evalSs2 : NH := addNH chi1 chi2
def evalSs12 : NH := addNH (mulNH chi1 chi2) (polyNH pQ1)
def evalSs21 : NH := subNH (mulNH chi1 chi1) (polyNH pQ1)
def evalSs121 : NH := mulNH chi1 (addNH (mulNH chi1 chi2) (polyNH pQ1))

theorem main :
    eqNH (mulNH chi1 chi2) (mulNH chi2 chi1) = true ∧
    eqNH (mulNH chi1 chi3) (mulNH chi3 chi1) = true ∧
    eqNH (mulNH chi2 chi3) (mulNH chi3 chi2) = true ∧
    allNonnegNH evalSe = true ∧
    allNonnegNH evalSs1 = true ∧
    allNonnegNH evalSs2 = true ∧
    allNonnegNH evalSs12 = true ∧
    allNonnegNH evalSs21 = true ∧
    allNonnegNH evalSs121 = true ∧
    (evalSe 0 == pOne) = true ∧
    (evalSs1 0 == pX1) = true ∧
    (evalSs2 0 == addPoly pX1 pX2) = true ∧
    (evalSs12 0 == mulPoly pX1 pX2) = true ∧
    (evalSs21 0 == mulPoly pX1 pX1) = true ∧
    (evalSs121 0 == mulPoly (mulPoly pX1 pX1) pX2) = true := by
  sorry

end OMA.S_mo_471198
