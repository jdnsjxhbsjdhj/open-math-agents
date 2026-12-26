import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Knot invariants which arise as the solution of differential equations along the knot

Source: https://mathoverflow.net/questions/223396

We construct a concrete knot invariant computed by solving a complex linear
differential equation along the underpasses of a knot diagram:

1. Fix a smooth clock `φ : ℝ → ℝ` with `φ 0 = 0`, `φ 1 = 1`, and
   `deriv φ 0 = deriv φ 1 = 0`.
2. Along an underpass passing under an arc with fixed state parameter `a : ℂ`
   (`a ^ 3 = 1`), solve the linear ODE
   `v'(t) = i π φ'(t) · gen a (v(t))` on `ℂ × ℂ`, where
   `gen a (x, y) = (1/2) (x - a² y, y - a x)`.
   The flow fixes the `+1`-eigenspace of the involution
   `reflect a (x, y) = (a² y, a x)`, rotates the `-1`-eigenspace by a half
   turn (`exp (i π) = -1`), and has a unique solution (proved by undoing the
   phase `exp (-i π φ(t))`) sending `v(0)` to `reflect a (v(0))` with zero
   derivatives at both endpoints.
3. Encoding colours `c : ZMod 3` by pairs of cube roots of unity
   `encode c = (ω^c, ω^(-c))` with `ω = exp (2 π i / 3)`, the underpass ODE
   transports `encode b` to `encode (2a - b)`.
4. Counting consistent ODE states gives `3` on the circle (unknot) and `9` on
   the closed three-crossing braid (trefoil).
5. The count of consistent states is preserved by the three local Reidemeister
   moves (`R1`, `R2`, `R3`) via boundary-preserving bijections.
-/

open scoped Topology

namespace OMA.S_mo_223396

/-- A smooth clock function on `[0, 1]` with zero derivatives at both ends. -/
def IsSmoothClock (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ deriv φ 0 = 0 ∧ deriv φ 1 = 0

/-- The involution on `ℂ × ℂ` associated to an overpass parameter `a : ℂ`.
When `a ^ 3 = 1`, it sends `(ω^b, ω^(-b))` to `(ω^(2a - b), ω^(-(2a - b)))`. -/
def reflect (a : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (a ^ 2 * v.2, a * v.1)

/-- The linear generator of the underpass ODE. It vanishes on the `+1`-eigenspace
of `reflect a` and acts as the identity on the `-1`-eigenspace of `reflect a`. -/
noncomputable def gen (a : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  ((1 / 2 : ℂ) • (v - reflect a v))

/-- A curve `v : ℝ → ℂ × ℂ` solves the linear underpass ODE driven by `φ` with
fixed overpass parameter `a`. -/
def IsUnderpassSolution (φ : ℝ → ℝ) (a : ℂ) (v : ℝ → ℂ × ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt v ((Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ)) • gen a (v t)) t

/-- Transport relation induced by the underpass ODE from `t = 0` to `t = 1`. -/
def SolvesUnderpassODE (φ : ℝ → ℝ) (a : ℂ) (v₀ v₁ : ℂ × ℂ) : Prop :=
  ∃ v : ℝ → ℂ × ℂ, IsUnderpassSolution φ a v ∧ v 0 = v₀ ∧ v 1 = v₁

/-- The primitive cube root of unity `ω = exp (2 π i / 3)`. -/
noncomputable def omega : ℂ :=
  Complex.exp (2 * Complex.I * Real.pi / 3)

/-- Encoding of `ZMod 3` colours as pairs of cube roots of unity `(ω^c, ω^(-c))`. -/
noncomputable def encode (c : ZMod 3) : ℂ × ℂ :=
  (omega ^ c.val, omega ^ ((-c).val))

/-- A crossing in a diagram with `n` arcs. -/
structure Crossing (n : ℕ) where
  over : Fin n
  underIn : Fin n
  underOut : Fin n

/-- A finite knot/link diagram given by its number of arcs and list of crossings. -/
structure KnotDiagram where
  numArcs : ℕ
  crossings : List (Crossing numArcs)

/-- An assignment of arc states is consistent with the underpass ODE driven by `φ`
when every arc carries an encoded `ZMod 3` colour and every crossing is connected
by a solution of the underpass ODE. -/
def IsConsistentState (φ : ℝ → ℝ) (D : KnotDiagram) (s : Fin D.numArcs → ℂ × ℂ) : Prop :=
  (∀ i : Fin D.numArcs, ∃ c : ZMod 3, s i = encode c) ∧
  ∀ cr ∈ D.crossings, SolvesUnderpassODE φ (s cr.over).1 (s cr.underIn) (s cr.underOut)

/-- The circle (unknot): 1 arc and 0 crossings. -/
def unknot : KnotDiagram :=
  ⟨1, []⟩

/-- The closed three-crossing braid (trefoil): 3 arcs and 3 crossings. -/
def trefoil : KnotDiagram :=
  ⟨3, [⟨0, 1, 2⟩, ⟨1, 2, 0⟩, ⟨2, 0, 1⟩]⟩

/-- Local Reidemeister I move: introduce a kink crossing `(a, a, fresh)` on arc `a`. -/
def addR1 (D : KnotDiagram) (a : Fin D.numArcs) : KnotDiagram :=
  { numArcs := D.numArcs + 1
    crossings :=
      ⟨a.castSucc, a.castSucc, Fin.last D.numArcs⟩ ::
      D.crossings.map (fun cr => ⟨cr.over.castSucc, cr.underIn.castSucc, cr.underOut.castSucc⟩) }

/-- Local Reidemeister II move: pass strand `b` twice under strand `a` using
intermediate arc `m` and outgoing arc `b'`. -/
def addR2 (D : KnotDiagram) (a b : Fin D.numArcs) : KnotDiagram :=
  { numArcs := D.numArcs + 2
    crossings :=
      ⟨a.castSucc.castSucc, b.castSucc.castSucc, (Fin.last D.numArcs).castSucc⟩ ::
      ⟨a.castSucc.castSucc, (Fin.last D.numArcs).castSucc, Fin.last (D.numArcs + 1)⟩ ::
      D.crossings.map (fun cr =>
        ⟨cr.over.castSucc.castSucc, cr.underIn.castSucc.castSucc, cr.underOut.castSucc.castSucc⟩) }

/-- Local Reidemeister III left-hand tangle on strands `(a, b, c)`:
fresh arcs are `u` (internal: `b` over `c` → `u`), `y` (`a` over `b` → `y`),
and `z` (`a` over `u` → `z`). -/
def addR3LHS (D : KnotDiagram) (a b c : Fin D.numArcs) : KnotDiagram :=
  let lift : Fin D.numArcs → Fin (D.numArcs + 3) := fun i => i.castSucc.castSucc.castSucc
  let u : Fin (D.numArcs + 3) := (Fin.last D.numArcs).castSucc.castSucc
  let y : Fin (D.numArcs + 3) := (Fin.last (D.numArcs + 1)).castSucc
  let z : Fin (D.numArcs + 3) := Fin.last (D.numArcs + 2)
  { numArcs := D.numArcs + 3
    crossings :=
      ⟨lift b, lift c, u⟩ ::
      ⟨lift a, lift b, y⟩ ::
      ⟨lift a, u, z⟩ ::
      D.crossings.map (fun cr => ⟨lift cr.over, lift cr.underIn, lift cr.underOut⟩) }

/-- Local Reidemeister III right-hand tangle on strands `(a, b, c)`:
fresh arcs are `w` (internal: `a` over `c` → `w`), `y` (`a` over `b` → `y`),
and `z` (`y` over `w` → `z`). -/
def addR3RHS (D : KnotDiagram) (a b c : Fin D.numArcs) : KnotDiagram :=
  let lift : Fin D.numArcs → Fin (D.numArcs + 3) := fun i => i.castSucc.castSucc.castSucc
  let w : Fin (D.numArcs + 3) := (Fin.last D.numArcs).castSucc.castSucc
  let y : Fin (D.numArcs + 3) := (Fin.last (D.numArcs + 1)).castSucc
  let z : Fin (D.numArcs + 3) := Fin.last (D.numArcs + 2)
  { numArcs := D.numArcs + 3
    crossings :=
      ⟨lift a, lift b, y⟩ ::
      ⟨lift a, lift c, w⟩ ::
      ⟨y, w, z⟩ ::
      D.crossings.map (fun cr => ⟨lift cr.over, lift cr.underIn, lift cr.underOut⟩) }

theorem main :
    (∃ φ : ℝ → ℝ, IsSmoothClock φ) ∧
    (∀ φ : ℝ → ℝ, IsSmoothClock φ →
      (∀ (a : ℂ), a ^ 3 = 1 →
        (∀ v : ℝ → ℂ × ℂ, IsUnderpassSolution φ a v →
          reflect a (v 0) = v 0 → ∀ t : ℝ, v t = v 0) ∧
        (∀ v : ℝ → ℂ × ℂ, IsUnderpassSolution φ a v →
          reflect a (v 0) = -v 0 →
          ∀ t : ℝ, v t = Complex.exp (Complex.I * Real.pi * (φ t : ℂ)) • v 0) ∧
        (∀ v₀ : ℂ × ℂ,
          ∃ v : ℝ → ℂ × ℂ,
            IsUnderpassSolution φ a v ∧ v 0 = v₀ ∧ v 1 = reflect a v₀ ∧
            deriv v 0 = 0 ∧ deriv v 1 = 0 ∧
            ∀ w : ℝ → ℂ × ℂ, IsUnderpassSolution φ a w → w 0 = v₀ → w = v)) ∧
      (omega ^ 3 = 1 ∧ omega ≠ 1 ∧ Function.Injective encode ∧
        ∀ (a b : ZMod 3) (v₁ : ℂ × ℂ),
          SolvesUnderpassODE φ (encode a).1 (encode b) v₁ ↔ v₁ = encode (2 * a - b)) ∧
      (Nat.card {s // IsConsistentState φ unknot s} = 3 ∧
        Nat.card {s // IsConsistentState φ trefoil s} = 9) ∧
      (∀ (D : KnotDiagram) (a b c : Fin D.numArcs),
        Nonempty ({s // IsConsistentState φ D s} ≃ {s // IsConsistentState φ (addR1 D a) s}) ∧
        (Nonempty ({s // IsConsistentState φ D s} ≃ {s // IsConsistentState φ (addR2 D a b) s}) ∧
          ∀ s, IsConsistentState φ (addR2 D a b) s →
            s (Fin.last (D.numArcs + 1)) = s b.castSucc.castSucc) ∧
        (∃ e : {s // IsConsistentState φ (addR3LHS D a b c) s} ≃
            {s // IsConsistentState φ (addR3RHS D a b c) s},
          ∀ s,
            (∀ i : Fin D.numArcs,
              (e s).1 i.castSucc.castSucc.castSucc = s.1 i.castSucc.castSucc.castSucc) ∧
            (e s).1 (Fin.last (D.numArcs + 1)).castSucc =
              s.1 (Fin.last (D.numArcs + 1)).castSucc ∧
            (e s).1 (Fin.last (D.numArcs + 2)) = s.1 (Fin.last (D.numArcs + 2))))) := by
  sorry

end OMA.S_mo_223396
