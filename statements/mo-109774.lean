import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Constructions

/-!
# A proof of the gluing axiom of a TQFT

Source: https://mathoverflow.net/questions/109774 (user22741, CC BY-SA)
Credit: @PianothShaveck
B. Bakalov and A. Kirillov, Jr., Lectures on Tensor Categories and Modular
Functors, AMS 2001, §4.2 (gluing), §4.4 (4.4.1), Steps 1–3, pp. 83–87,
especially Figure 4.8. See also https://math.stackexchange.com/q/210860.

The topological assertion asked about: for two oppositely parametrized
coupons in ONE special link X in S³, does sewing their boundary components
give the same underlying manifold as replacing the coupons as drawn,
then doing surgery? We compare up to homeomorphism. The colored ribbons do
not enter either construction of the underlying space. An obstruction
even after forgetting them refutes the pictured rule. This is not the
assertion that the Reshetikhin–Turaev theory itself fails to sew.

Cubical coordinates for the local picture (all genera). Double a 3-ball
K = I × D along its boundary to make S³, using a square for a disk. Call
the two copies the outside and the box of Fig. 4.8. The coupon balls
occupy the first and last thirds of the box. In the outside there are
g paired framed arcs at each end, a further q framed surgery components,
and b untouched coupon bodies of arbitrary genera. One puts the two
facing coupons in this position by thickening the picture, with the
end faces carrying the feet in the same transverse coordinates; the
barred type reverses the order as seen from the opposite side.
Conversely the two balls with their thickened arcs are precisely the
two handlebodies, with product coordinates specifying the framing.
An unused coupon body is a ball drilled through once per handle.

Remove tube interiors (including open feet) on the outside. For sewing,
attach the middle third of the box along its side. Identify the two
punctured ends with their collars by reflection, the middle end faces
by the same reflection and the corresponding arc walls pointwise in
their parameters. For cancellation, connect the feet straight across
the full box. Each pair of arcs now gives one framed surgery circle,
parametrized by the four edges of a square. Fill along the framing:
the longitudinal square boundary bounds a disk with the normal
coordinate held fixed. The old fillings are common to both pictures.
All identifications below generate quotient topologies.
-/

namespace OMA.S_mo_109774

open unitInterval

abbrev D := I × I
abbrev K := I × D

def rim (d : D) : Prop := d.1 = 0 ∨ d.1 = 1 ∨ d.2 = 0 ∨ d.2 = 1

abbrev R := {z : D // rim z}

def skin (x : K) : Prop := x.1 = 0 ∨ x.1 = 1 ∨ rim x.2

def level (x : K) : ℝ := 3 * (x.1 : ℝ)

abbrev Mid := {x : K // 1 ≤ level x ∧ level x ≤ 2}

def reflected (x y : K) : Prop := x.2 = y.2 ∧ level x + level y = 3

def endAt (b : Bool) : I := if b then 1 else 0

def body (n : ℕ) : Set K := {x | ¬ ∃ i : Fin n,
  let u := ((3*n+1 : ℕ) : ℝ) * (x.2.1 : ℝ)
  let v := 3 * (x.2.2 : ℝ)
  3*(i.val : ℝ)+1 < u ∧ u < 3*(i.val : ℝ)+2 ∧ 1 < v ∧ v < 2}

-- A coordinate of a PL map is a continuous selection from finitely
-- many affine functions. Four input coordinates suffice for every piece.
abbrev Coord := ℝ × ℝ × ℝ × ℝ

def coord (x : K) : Coord := (x.1,x.2.1,x.2.2,0)

def plCoord {A : Type} (x : A → Coord) (f : A → ℝ) : Prop :=
  ∃ L : Finset (ℝ × Coord), ∀ u, ∃ l ∈ L, f u =
    l.1 + l.2.1 * (x u).1 + l.2.2.1 * (x u).2.1 +
    l.2.2.2.1 * (x u).2.2.1 + l.2.2.2.2 * (x u).2.2.2

def placed {A : Type} [TopologicalSpace A] (x : A → Coord) (f : A → K) : Prop :=
  Continuous f ∧ Function.Injective f ∧
  plCoord x (fun u => (f u).1) ∧ plCoord x (fun u => (f u).2.1) ∧
  plCoord x (fun u => (f u).2.2)

structure Diagram (g q b : ℕ) where
  port : Fin g → Bool → D → D
  arc : Fin g → Bool → K → K
  torus : Fin q → R × D → K
  genus : Fin b → ℕ
  other : (j : Fin b) → body (genus j) → K

variable {g q b : ℕ} (X : Diagram g q b)

abbrev Pieces (X : Diagram g q b) :=
  (Fin g × Bool × K) ⊕ (Fin q × R × D) ⊕ ((j : Fin b) × body (X.genus j))

def locate : Pieces X → K
  | .inl (i,e,x) => X.arc i e x
  | .inr (.inl (j,z)) => X.torus j z
  | .inr (.inr ⟨j,z⟩) => X.other j z

def Regular : Prop :=
  Function.Injective (locate X) ∧
  (∀ i e, placed coord (X.arc i e) ∧
    (∀ v d, skin (X.arc i e (v,d)) ↔ v = 0 ∨ v = 1) ∧
    (∀ a d, X.arc i e (endAt a,d) = (endAt e, X.port i a d)) ∧
    (∀ a d, ¬rim (X.port i a d))) ∧
  (∀ j, placed (fun z : R × D => (z.1.val.1,z.1.val.2,z.2.1,z.2.2)) (X.torus j) ∧
    ∀ z, ¬skin (X.torus j z)) ∧
  (∀ j, placed (fun z => coord z.val) (X.other j) ∧ ∀ z, ¬skin (X.other j z))

def outside : Set K := {x |
  (∀ i e v d, X.arc i e (v,d) = x → rim d) ∧
  (∀ j u d, X.torus j (u,d) = x → rim d) ∧
  (∀ j, x ∉ interior (Set.range (X.other j)))}

def spliced : Set K := {x | ∀ i a d, X.port i a d = x.2 → rim d}

abbrev SewParts := (outside X) ⊕ Mid ⊕ (Fin q × D × R)
abbrev CutParts := (outside X) ⊕ (spliced X) ⊕ (Fin q × D × R) ⊕ (Fin g × D × R)

inductive Sew : SewParts X → SewParts X → Prop
  | side (x : outside X) (y : Mid) (same : x.val = y.val) (h : rim x.val.2) :
      Sew (.inl x) (.inr (.inl y))
  | ends (x y : outside X) (h : skin x.val) (lo : level x.val ≤ 1)
      (mate : reflected x.val y.val) : Sew (.inl x) (.inl y)
  | faces (x y : Mid) (lo : level x.val = 1) (mate : reflected x.val y.val) :
      Sew (.inr (.inl x)) (.inr (.inl y))
  | walls (i : Fin g) (v : I) (z : R) (x y : outside X)
      (hx : x.val = X.arc i false (v,z.val)) (hy : y.val = X.arc i true (v,z.val)) :
      Sew (.inl x) (.inl y)
  | fill (j : Fin q) (u z : R) (x : outside X) (hx : x.val = X.torus j (u,z.val)) :
      Sew (.inl x) (.inr (.inr (j,u.val,z)))

inductive Cut : CutParts X → CutParts X → Prop
  | shell (x : outside X) (y : spliced X) (same : x.val = y.val) (h : skin x.val) :
      Cut (.inl x) (.inr (.inl y))
  | fill (j : Fin q) (u z : R) (x : outside X) (hx : x.val = X.torus j (u,z.val)) :
      Cut (.inl x) (.inr (.inr (.inl (j,u.val,z))))
  | arc (i : Fin g) (e : Bool) (v : I) (z : R) (x : outside X)
      (hx : x.val = X.arc i e (v,z.val)) :
      Cut (.inl x) (.inr (.inr (.inr (i,(endAt e,v),z))))
  | bridge (i : Fin g) (a : Bool) (t : I) (z : R) (y : spliced X)
      (hy : y.val = (t,X.port i a z.val)) :
      Cut (.inr (.inl y)) (.inr (.inr (.inr (i,(t,endAt a),z))))

theorem main : ∀ (g q b : ℕ) (X : Diagram g q b), Regular X →
    Nonempty (Quot (Sew X) ≃ₜ Quot (Cut X)) := by
  sorry

end OMA.S_mo_109774
