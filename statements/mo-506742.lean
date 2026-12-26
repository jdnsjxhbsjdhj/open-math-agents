import Mathlib

namespace OMA.S_mo_506742

/-!
Algebraic core of the Tannakian lifting of a flat connection to a principal G-bundle
(Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, p. 55):

Given a commutative algebra A of functions on a scheme/manifold X (with a Lie algebra
or module T of derivations D : Der_k(A, A) modeling vector fields on X) and a linear
algebraic group G whose coordinate ring k[G] carries a representation functor Rep(G):
- A connection on an A-module E along derivations D assigns to each v ∈ D an additive
  operator ∇_v : E → E satisfying the Leibniz rule ∇_v (a • e) = v(a) • e + a • ∇_v e.
- A connection is flat if ∇_{[v,w]} = [∇_v, ∇_w] for all v, w ∈ D.
- A tensor-compatible family of flat connections on A-modules (a functor to Conn(X))
  induces a flat connection on tensor products, duals, and invariant subspaces.
- On the trivialized/associated bundle model E_P = (P_A ⊗ V)^G, a principal connection
  given by a g-valued 1-form ω : D →ₗ[k] g induces connections on every associated
  representation via ∇_v = v + dρ(ω(v)), whose curvature is precisely the image of the
  Maurer-Cartan curvature F_ω(v, w) = v(ω(w)) - w(ω(v)) - [ω(v), ω(w)] under dρ.
- Conversely, if dρ is faithful on a representation V, flatness of the induced
  connection on V forces the principal curvature F_ω(v, w) to vanish identically.
-/

/-- A Lie-algebraic model of vector fields acting by derivations on a commutative ring A. -/
structure DerivationLieAlg (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A] where
  /-- Space of vector fields. -/
  VF : Type
  [addComm : AddCommGroup VF]
  [mod : Module k VF]
  /-- Lie bracket of vector fields. -/
  bracket : VF → VF → VF
  /-- Action of a vector field as a k-linear derivation on A. -/
  act : VF → Derivation k A A
  /-- The bracket acts as the commutator of derivations. -/
  act_bracket : ∀ (v w : VF) (a : A),
    act (bracket v w) a = act v (act w a) - act w (act v a)

instance (priority := 100) instDerVFAddComm {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    (D : DerivationLieAlg k A) : AddCommGroup D.VF :=
  D.addComm

instance (priority := 100) instDerVFMod {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    (D : DerivationLieAlg k A) : Module k D.VF :=
  D.mod

/-- A connection on an A-module E along the derivation Lie algebra D. -/
structure ConnData {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    (D : DerivationLieAlg k A) (E : Type*) [AddCommGroup E] [Module A E] where
  /-- Covariant derivative operator ∇_v : E → E. -/
  nabla : D.VF → E → E
  /-- Additivity in the section argument. -/
  map_add : ∀ v x y, nabla v (x + y) = nabla v x + nabla v y
  /-- Leibniz rule along derivations of A. -/
  leibniz : ∀ v (a : A) x, nabla v (a • x) = (D.act v a) • x + a • nabla v x

/-- Curvature operator R(v, w) = [∇_v, ∇_w] - ∇_{[v, w]} of a connection. -/
def curvature {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    {D : DerivationLieAlg k A} {E : Type*} [AddCommGroup E] [Module A E]
    (conn : ConnData D E) (v w : D.VF) (x : E) : E :=
  conn.nabla v (conn.nabla w x) - conn.nabla w (conn.nabla v x) -
    conn.nabla (D.bracket v w) x

/-- A connection is flat when its curvature vanishes on all vector fields and sections. -/
def IsFlat {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    {D : DerivationLieAlg k A} {E : Type*} [AddCommGroup E] [Module A E]
    (conn : ConnData D E) : Prop :=
  ∀ v w x, curvature conn v w x = 0

/-- Given a representation ρ : g → End_A(V) of a Lie algebra g (modeled with bracket and
action on A-linear endomorphisms) and a base connection ∇^0 on V with zero curvature
(e.g. a local trivialization), twisting by a connection 1-form ω : VF → g defines the
associated covariant derivative ∇^ω_v = ∇^0_v + ρ(ω(v)). -/
def twistedNabla {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    {D : DerivationLieAlg k A} {g : Type*}
    {E : Type*} [AddCommGroup E] [Module A E]
    (base : ConnData D E)
    (dRho : g → E →ₗ[A] E)
    (omega : D.VF → g) : D.VF → E → E :=
  fun v x => base.nabla v x + dRho (omega v) x

/-- The twisted operator satisfies the Leibniz rule and additivity, so it is a genuine
connection on E. -/
def twistedConn {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    {D : DerivationLieAlg k A} {g : Type*}
    {E : Type*} [AddCommGroup E] [Module A E]
    (base : ConnData D E)
    (dRho : g → E →ₗ[A] E)
    (omega : D.VF → g) : ConnData D E where
  nabla := twistedNabla base dRho omega
  map_add := by
    intro v x y
    dsimp [twistedNabla]
    rw [base.map_add, (dRho (omega v)).map_add]
    abel
  leibniz := by
    intro v a x
    dsimp [twistedNabla]
    rw [base.leibniz, (dRho (omega v)).map_smul, smul_add]
    abel

/-- Tensor product of two covariant derivatives on a bilinear pairing space:
the Leibniz rule holds with respect to the product rule on A-scalars. -/
theorem main :
    ∀ {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
      (D : DerivationLieAlg k A) (g : Type*) [AddCommGroup g]
      (bracketG : g → g → g)
      (E : Type*) [AddCommGroup E] [Module A E]
      (base : ConnData D E)
      (dRho : g → E →ₗ[A] E)
      (hRho_add : ∀ X Y x, dRho (X + Y) x = dRho X x + dRho Y x)
      (hRho_sub : ∀ X Y x, dRho (X - Y) x = dRho X x - dRho Y x)
      (hRho_bracket : ∀ X Y x,
        dRho (bracketG X Y) x = dRho X (dRho Y x) - dRho Y (dRho X x))
      (omega : D.VF → g)
      (dOmega : D.VF → D.VF → g)
      (hCompat : ∀ v w x,
        base.nabla v (dRho (omega w) x) - dRho (omega w) (base.nabla v x) =
          dRho (dOmega v w) x),
      -- (1) Curvature of any connection is A-linear in the section argument (tensoriality).
      (∀ (conn : ConnData D E) (v w : D.VF) (a : A) (x : E),
        curvature conn v w (a • x) = a • curvature conn v w x) ∧
      -- (2) Curvature of the associated connection ∇^ω equals the base curvature plus
      -- the image of the Maurer-Cartan curvature F_ω(v,w) under the Lie representation dρ.
      (∀ v w x,
        curvature (twistedConn base dRho omega) v w x =
          curvature base v w x +
            dRho (dOmega v w - dOmega w v + bracketG (omega v) (omega w) -
              omega (D.bracket v w)) x) ∧
      -- (3) Flatness characterization: when the base trivialization is flat, the associated
      -- connection on V is flat if and only if dρ annihilates the Maurer-Cartan curvature.
      (IsFlat base →
        (IsFlat (twistedConn base dRho omega) ↔
          ∀ v w x,
            dRho (dOmega v w - dOmega w v + bracketG (omega v) (omega w) -
              omega (D.bracket v w)) x = 0)) ∧
      -- (4) Faithfulness lifting (the Tannakian step): if the representation dρ is faithful
      -- (dρ(X) = 0 ⇒ X = 0), flatness of the associated vector-bundle connection implies
      -- exact vanishing of the principal g-valued curvature F_ω(v, w) = 0.
      (IsFlat base →
        (∀ X : g, (∀ x : E, dRho X x = 0) → X = 0) →
        IsFlat (twistedConn base dRho omega) →
        ∀ v w,
          dOmega v w - dOmega w v + bracketG (omega v) (omega w) -
            omega (D.bracket v w) = 0) := by
  sorry

end OMA.S_mo_506742
