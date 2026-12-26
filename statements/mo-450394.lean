import Mathlib

/-!
# Boundedness of stable maps and curve classes of nonprojective varieties

Source: https://mathoverflow.net/questions/450394
Credit: @Kay0k1

The post asks what goes wrong with the moduli stack of stable maps of genus `g` with `n` marked points
and class `β` when the target is complete but not projective, for example Hironaka's threefold.

The theorem treats the combinatorial types of stable maps. Let `S` be the set of irreducible curves of
the target, or of their types, and let `cls` give their classes in a group `Λ`. A type is a connected
graph whose vertices are the components of the source. A component is contracted, or it is mapped onto a
curve `s` with some degree `d > 0`.
1. If some homomorphism `H` is positive on the classes of all curves, as the degree of an ample line
   bundle is, then the number of components plus the total degree is at most
   `2 g - 2 + n + 4 H(β)`.
2. If some nonzero effective cycle has class zero, as in Hironaka's example, then for all `g` and `n`
   and for the class `β` of any effective cycle there is no bound at all.
3. If `S` is finite, then types are bounded for all `g`, `n`, `β` iff no nonzero effective cycle has
   class zero.
-/

namespace OMA.S_mo_450394

open Finset Classical

/-- A combinatorial type of a stable map with `n` marked points to a target with set of curves `S`. -/
structure StableType (S : Type) (n : ℕ) where
  /-- components of the source -/
  V : Type
  /-- nodes of the source -/
  E : Type
  finV : Fintype V
  finE : Fintype E
  /-- the two components meeting at a node -/
  ends : E → V × V
  /-- geometric genus of a component -/
  genus : V → ℕ
  /-- the component containing a marked point -/
  leg : Fin n → V
  /-- the image curve of a component and the degree onto it, or `none` for a contracted component -/
  image : V → Option (S × ℕ+)
  /-- the source is connected -/
  conn : ∀ v w, Relation.EqvGen (fun a b => ∃ e, ends e = (a, b)) v w
  /-- `2 g - 2` plus the number of special points is positive on contracted components -/
  stable : ∀ v, image v = none →
    3 ≤ 2 * genus v + (#{e | (ends e).1 = v} + #{e | (ends e).2 = v} + #{i | leg i = v})

instance {S : Type} {n : ℕ} (t : StableType S n) : Fintype t.V := t.finV

instance {S : Type} {n : ℕ} (t : StableType S n) : Fintype t.E := t.finE

section

variable {S Λ : Type} [AddCommGroup Λ] (cls : S → Λ)

/-- The class of an effective cycle. -/
def cycleClass (Z : S →₀ ℕ) : Λ := Z.sum fun s d => d • cls s

/-- The contribution of one component to the class of the map. -/
def imageClass : Option (S × ℕ+) → Λ
  | none => 0
  | some (s, d) => (d : ℕ) • cls s

/-- The degree of one component onto its image curve. -/
def imageDegree : Option (S × ℕ+) → ℕ
  | none => 0
  | some (_, d) => d

namespace StableType

variable {n : ℕ} (t : StableType S n)

/-- The arithmetic genus of the source. -/
def totalGenus : ℤ := ∑ v, (t.genus v : ℤ) + Fintype.card t.E - Fintype.card t.V + 1

/-- The class of the map. -/
def totalClass : Λ := ∑ v, imageClass cls (t.image v)

/-- The number of components of the source plus the total degree onto image curves. -/
def size : ℕ := Fintype.card t.V + ∑ v, imageDegree (t.image v)

end StableType

/-- Types of genus `g` with `n` marked points and class `β` have bounded size. -/
def Bounded (g n : ℕ) (β : Λ) : Prop :=
  ∃ N : ℕ, ∀ t : StableType S n, t.totalGenus = g → t.totalClass cls = β → t.size ≤ N

end

theorem main : ∀ (S Λ : Type) [AddCommGroup Λ] (cls : S → Λ),
    (∀ H : Λ →+ ℤ, (∀ s, 0 < H (cls s)) → ∀ (n : ℕ) (t : StableType S n),
      (t.size : ℤ) ≤ 2 * t.totalGenus - 2 + n + 4 * H (t.totalClass cls)) ∧
    (∀ Z : S →₀ ℕ, Z ≠ 0 → cycleClass cls Z = 0 →
      ∀ (g n : ℕ) (W : S →₀ ℕ), ¬ Bounded cls g n (cycleClass cls W)) ∧
    (Finite S → ((∀ (g n : ℕ) (β : Λ), Bounded cls g n β) ↔
      ∀ Z : S →₀ ℕ, cycleClass cls Z = 0 → Z = 0)) := by
  sorry

end OMA.S_mo_450394
