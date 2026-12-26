import Mathlib

/-!
# Descent from a cubic resolvent to a quartic étale algebra

At an odd prime, a unit square class is its residue-field nonsquare bit.
For the four embeddings of the quartic, the embeddings of its cubic
resolvent are the three partitions into two pairs. Choose an inertia-fixed
vertex as vertex zero. Such a vertex exists in the question: the monic
quartic has a rational point at infinity, its branch divisor is the torsor
of halves of a rational Jacobian point, and the cubic Kummer representative
is a unit. Its square roots exist over the maximal unramified base extension
by Hensel's lemma, with product adjusted by changing all three signs.

A field factor has one Frobenius cycle of inertia orbits. Place its residue
bit on one orbit in the cycle and zero on the others. The sum of the three
cubic bits is the norm bit, with each residue bit counted with ramification
multiplicity. For norm-square inputs the three bits have even sum. Copy each
bit to the partner of vertex zero in its pairing and put zero at that vertex.
On each quartic factor sum the bits over its cycle of inertia orbits. The
result is taken modulo the vector of residue degrees modulo two, the image
of a nonsquare ground-field unit. A factor of ramification index one also
ensures that restricting the quotient by ground-field scalars to units
introduces only ground-field unit scalars.

The theorem below concerns the finite Galois sets used by this construction.
It proves equivariance and the inverse on sign modules, descent through
inertia-invariant Frobenius coboundaries, and the independence of residue
bits on every inertia-orbit cycle. It includes the five unramified images
and the ramified prime 117223 of the elliptic curve 234446.a1.

Source: https://mathoverflow.net/questions/394400
Formalization: @manolosake
-/

namespace OMA.S_mo_394400

abbrev Cubic := Fin 3 → Bool
abbrev Quartic := Fin 4 → Bool
abbrev Perm := Equiv.Perm (Fin 4)

def primal (x : Cubic) : Bool := !(x 0 ^^ x 1 ^^ x 2)
def quarticEven (y : Quartic) : Bool := !(y 0 ^^ y 1 ^^ y 2 ^^ y 3)
def lift (x : Cubic) : Quartic := ![false, x 0, x 1, x 2]
def fromQuartic (y : Quartic) : Cubic := fun j => y 0 ^^ y j.succ

/-- The three pairings are indexed by the nonzero bitwise differences. -/
def label (i j : Fin 4) : Fin 3 :=
  if Nat.xor i.val j.val = 1 then 0 else if Nat.xor i.val j.val = 2 then 1 else 2

def reindex (s : Fin 4 → Fin 4) (x : Cubic) : Cubic :=
  fun i => x (label (s 0) (s i.succ))

def fixedC (I : Set Perm) (x : Cubic) : Prop := ∀ s ∈ I, reindex s x = x
def fixedQ (I : Set Perm) (y : Quartic) : Prop := ∀ s ∈ I, ∀ i, y (s i) = y i

def signMap : Prop :=
  (∀ (s : Perm) (x : Cubic), primal x = true →
    ∀ i, lift (reindex s x) i ^^ lift x (s i) = lift x (s 0)) ∧
  (∀ x : Cubic, fromQuartic (lift x) = x ∧ quarticEven (lift x) = primal x) ∧
  (∀ (y : Quartic) (i : Fin 4),
    primal (fromQuartic y) = quarticEven y ∧ lift (fromQuartic y) i = (y i ^^ y 0)) ∧
  (∀ (x z : Cubic) i, lift (fun j => x j ^^ z j) i = (lift x i ^^ lift z i))

/-- Representatives and all the permitted changes of representative are
inertia invariant. The Frobenius permutation can move vertex zero. -/
def descends : Prop :=
  ∀ (I : Set Perm), (∀ s ∈ I, s 0 = 0) →
    (∀ x, fixedC I x → fixedQ I (lift x)) ∧
    (∀ (F : Perm) (x y : Cubic), primal x = true → primal y = true →
      fixedC I x → fixedC I y →
      (∃ t, fixedC I t ∧ ∀ j, (x j ^^ y j) = (t j ^^ reindex F t j)) →
      ∃ v, fixedQ I v ∧ ∃ u : Bool,
        ∀ i, (lift x i ^^ lift y i) = (v i ^^ v (F i) ^^ u))

/-- A walk of length n on the Frobenius cycle of inertia orbits. -/
def finish (F : Perm) (i : Fin 4) : ℕ → Fin 4
  | 0 => i
  | n+1 => finish F (F i) n

def residueSum (F : Perm) (y : Quartic) (i : Fin 4) : ℕ → Bool
  | 0 => false
  | n+1 => y i ^^ residueSum F y (F i) n

def repeatBit (u : Bool) : ℕ → Bool
  | 0 => false
  | n+1 => u ^^ repeatBit u n

/-- A closed walk modulo inertia acquires exactly the base unit to the
power of its length. In particular a Frobenius coboundary sums to zero. -/
def residueDescent : Prop :=
  ∀ (I : Set Perm) (F : Perm) (x y v : Quartic) (u : Bool),
    fixedQ I v → (∀ i, (x i ^^ y i) = (v i ^^ v (F i) ^^ u)) →
    ∀ n i, (∃ s ∈ I, finish F i n = s i) →
      (residueSum F x i n ^^ residueSum F y i n) = repeatBit u n

def bitNat (u : Bool) : ℕ := if u then 1 else 0
def encode (x : Quartic) : ℕ :=
  bitNat (x 0) + 2*bitNat (x 1) + 4*bitNat (x 2) + 8*bitNat (x 3)

def key (s : Fin 4 → Fin 4) (x : Quartic) : ℕ :=
  ((Finset.univ : Finset (Quartic × Bool)).image fun w =>
    encode (fun i => x i ^^ w.1 i ^^ w.1 (s i) ^^ w.2)).min' (by
      apply Finset.image_nonempty.mpr
      exact Finset.univ_nonempty)

def imageSize (s : Fin 4 → Fin 4) : ℕ :=
  (((Finset.univ : Finset Cubic).filter (fun x => primal x = true)).image
    (fun x => key s (lift x))).card

def unramifiedImages : Prop :=
  imageSize ![0,1,2,3] = 4 ∧ imageSize ![1,0,2,3] = 2 ∧
  imageSize ![1,0,3,2] = 2 ∧ imageSize ![1,2,0,3] = 1 ∧
  imageSize ![1,2,3,0] = 1

def halfPolynomial {R : Type} [CommRing R] (t : R) :=
  t^4 - 92*t^3 + 2534*t^2 - 21276*t + 20129

/-- The double root at 117223 corresponds to the two-vertex inertia orbit.
The unique nontrivial cubic unit maps to a nonsquare in the ramified
factor and squares in both unramified factors, modulo a common scalar. -/
def ramifiedExample : Prop :=
  Nat.Prime 117223 ∧
  (∀ t : ℤ, (t+60734)*(t+86856)^2 - (t^3-1267*t+17230) =
    117223*(2*t^2+154357*t+3908577278)) ∧
  (∀ t : ℤ, (t+67854)*(t+86856)^2*(t+110011) - halfPolynomial t =
    117223*(3*t^3+391612*t^2+22508491428*t+480394896237385)) ∧
  (∀ a b : Bool, primal ![a,b,b] = true ↔ a = false) ∧
  (∀ b : Bool, lift ![false,b,b] = ![false,false,b,b]) ∧
  ¬ ∃ u : Bool, ∀ i, lift ![false,true,true] i = u

theorem main : signMap ∧ descends ∧ residueDescent ∧ unramifiedImages ∧ ramifiedExample := by
  sorry

end OMA.S_mo_394400
