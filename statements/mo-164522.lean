import Mathlib

/- Abelian local three-term model. In an ambient additive group d raises form degree and t lowers coefficient level, with degrees suppressed. Gauge triples act by translation on connection triples, compose additively and preserve all three curvature components. No nonlinear brackets or higher arrows. -/
namespace OMA.S_mo_164522

variable {G : Type} [AddCommGroup G]

def gauge (d t : G →+ G) (x u : G × G × G) : G × G × G :=
  (x.1 + d u.1 + t u.2.1, x.2.1 + d u.2.1 + t u.2.2, x.2.2 + d u.2.2)

def curvature (d t : G →+ G) (x : G × G × G) : G × G × G :=
  (d x.1 - t x.2.1, d x.2.1 - t x.2.2, d x.2.2)

theorem main : ∀ (A : Type) [AddCommGroup A] (d t : A →+ A),
    (∀ x, d (d x) = 0) → (∀ x, t (t x) = 0) → (∀ x, d (t x) = t (d x)) →
    ∀ x u v : A × A × A,
      gauge d t (gauge d t x u) v = gauge d t x (u + v) ∧
      gauge d t (gauge d t x u) (-u) = x ∧
      curvature d t (gauge d t x u) = curvature d t x := by
  sorry

end OMA.S_mo_164522
