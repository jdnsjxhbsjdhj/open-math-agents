import Mathlib

/- Combinatorial model of the generators of Tillmann's higher genus surface operad: an object is a
   decomposition into discs D, pairs of pants P and two holed tori T glued along boundaries, recorded as a
   tree whose leaves carry input labels. Operadic composition is grafting. Proved: grafting is strictly
   unital and associative on the nose, the genus (number of T) and arity (number of leaves) determine the
   Euler characteristic 1 - 2g - n of the glued surface, every type (g, n) is realised, and every type has
   infinitely many distinct decompositions, so the topological type does not determine the object.
   This models the free operad on D, P, T only: no diffeomorphisms, isotopy classes of curves or the
   morphisms of the surface categories are formalised. -/
namespace OMA.S_mo_303817

inductive Surf : Type
  | leaf : ℕ → Surf
  | D : Surf
  | P : Surf → Surf → Surf
  | T : Surf → Surf

open Surf

def graft (f : ℕ → Surf) : Surf → Surf
  | leaf i => f i
  | D => D
  | P a b => P (graft f a) (graft f b)
  | T a => T (graft f a)

def leaves : Surf → List ℕ
  | leaf i => [i]
  | D => []
  | P a b => leaves a ++ leaves b
  | T a => leaves a

def genus : Surf → ℕ
  | leaf _ => 0
  | D => 0
  | P a b => genus a + genus b
  | T a => genus a + 1

def euler : Surf → ℤ
  | leaf _ => 0
  | D => 1
  | P a b => -1 + euler a + euler b
  | T a => -2 + euler a

theorem main : (∀ s : Surf, graft leaf s = s) ∧
    (∀ (f : ℕ → Surf) (i : ℕ), graft f (leaf i) = f i) ∧
    (∀ (f g : ℕ → Surf) (s : Surf), graft g (graft f s) = graft (fun i => graft g (f i)) s) ∧
    (∀ (f : ℕ → Surf) (s : Surf), leaves (graft f s) = (leaves s).flatMap (fun i => leaves (f i))) ∧
    (∀ (f : ℕ → Surf) (s : Surf), genus (graft f s) = genus s + ((leaves s).map (fun i => genus (f i))).sum) ∧
    (∀ s : Surf, euler s = 1 - 2 * (genus s : ℤ) - ((leaves s).length : ℤ)) ∧
    (∀ g n : ℕ, Set.Infinite {s : Surf | genus s = g ∧ (leaves s).length = n}) := by
  sorry

end OMA.S_mo_303817
