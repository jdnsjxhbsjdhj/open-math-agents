import Mathlib

/-!
Source: https://mathoverflow.net/questions/474072
Credit: @Kay0k1

Cyclic bar input to THH of a suspension group ring of a discrete abelian
group. Split each simplex into total label and ordinary bar coordinates,
with explicit inverse. Check first, arbitrary internal and cyclic last
faces and insertion of a unit. The list length is the simplicial degree.
No realization, spectrification or Omega-spectrum claim is made.
-/

namespace OMA.S_mo_474072

theorem main :
  ∀ (G : Type) [AddCommGroup G],
    let F := fun (x : G) (l : List G) => (x+l.sum,l)
    let I := fun p : G × List G => (p.1-p.2.sum,p.2)
    (∀ x l, I (F x l) = (x,l)) ∧
    (∀ p, F (I p).1 (I p).2 = p) ∧
    (∀ x a l, F (x+a) l = ((F x (a::l)).1,l)) ∧
    (∀ x a l, F (a+x) l = ((F x (l++[a])).1,l)) ∧
    (∀ x a b l r, F x (l++(a+b)::r) =
      ((F x (l++a::b::r)).1,l++(a+b)::r)) ∧
    (∀ x l r, F x (l++0::r) = ((F x (l++r)).1,l++0::r)) := by
  sorry

end OMA.S_mo_474072
