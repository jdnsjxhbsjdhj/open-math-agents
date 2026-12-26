import Mathlib

namespace OMA.S_mo_314291

/- For n = 1 compute reduction of B Sq¹B on a product with RP². With B = b + a t + t², a the degree-one class and b the SO(3) obstruction, the t² coefficient is Sq¹b + ab + a³. The calculation uses Cartan and instability in a truncated coefficient model. Topological realization and classification of bordism are outside scope. -/
def cup {R : Type} [CommRing R] (x y : R × R × R) :=
  (x.1*y.1, x.1*y.2.1 + x.2.1*y.1,
   x.1*y.2.2 + x.2.1*y.2.1 + x.2.2*y.1)

def sq {R : Type} [CommRing R] (d : R →+ R) (x : R × R × R) :=
  (d x.1, d x.2.1, d x.2.2 + x.2.1)

theorem main : ∀ (R : Type) [CommRing R] (d : R →+ R),
    (∀ x : R, x+x = 0) → (∀ x y, d (x*y) = d x*y + x*d y) →
    (∀ x y : R × R × R, sq d (cup x y) = cup (sq d x) y + cup x (sq d y)) ∧
    ∀ a b : R, d a = a^2 →
      (cup (b,a,1) (sq d (b,a,1))).2.2 = d b + a*b + a^3 := by sorry

end OMA.S_mo_314291
