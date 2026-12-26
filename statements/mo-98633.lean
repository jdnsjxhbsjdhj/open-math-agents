import Mathlib

/- Why maps out of the de Rham stack are flat connections, in the affine case with trivialized parameters. B is a commutative Q algebra with derivations D i, the coordinate vector fields, and V is a B module with operators nabla i satisfying the Leibniz rule. Two points of X that agree on the reduced part differ by a nilpotent displacement h with constant components. If the connection is flat (the nabla i commute) then T h, the exponential of the sum of h i nabla i, is an additive automorphism of V, semilinear over the Taylor pullback of functions, and satisfies the cocycle identity T (h + k) = T h composed with T k. This is the descent datum of a bundle on X de Rham. Conversely the first order transport recovers nabla, and for square zero displacements the commutator of two transports is the product of the two displacements times the curvature, so commuting transports force flatness. Morphisms preserving the connections are exactly the ones commuting with all transports. Stacks, derived structure and general affine groups are outside this statement. -/
namespace OMA.S_mo_98633

noncomputable section

variable {B V : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup V] [Module B V] [Module ℚ V] {n : ℕ}

def field (h : Fin n → B) (N : Fin n → Module.End ℚ V) : Module.End ℚ V :=
  ∑ i, (DistribSMul.toLinearMap ℚ V (h i)).comp (N i)

def pullback (D : Fin n → Derivation ℚ B B) (h : Fin n → B) : Module.End ℚ B :=
  ∑ i, (LinearMap.mulLeft ℚ (h i)).comp (D i).toLinearMap

def transport (h : Fin n → B) (N : Fin n → Module.End ℚ V) : Module.End ℚ V :=
  IsNilpotent.exp (field h N)

def Displacement (D : Fin n → Derivation ℚ B B) (h : Fin n → B) : Prop :=
  (∀ i, IsNilpotent (h i)) ∧ ∀ i j, D i (h j) = 0

theorem main : ∀ (B V : Type) [CommRing B] [Algebra ℚ B] [AddCommGroup V] [Module B V] [Module ℚ V]
    [IsScalarTower ℚ B V] (n : ℕ) (D : Fin n → Derivation ℚ B B) (N : Fin n → Module.End ℚ V),
    (∀ i (f : B) (v : V), N i (f • v) = D i f • v + f • N i v) →
    (∀ i j, Commute (D i).toLinearMap (D j).toLinearMap) →
    ((∀ i j, Commute (N i) (N j)) →
      (∀ h k : Fin n → B, Displacement D h → Displacement D k →
        transport (h + k) N = transport h N * transport k N) ∧
      transport (0 : Fin n → B) N = 1 ∧
      (∀ h : Fin n → B, Displacement D h → ∀ (f : B) (v : V),
        transport h N (f • v) = IsNilpotent.exp (pullback D h) f • transport h N v)) ∧
    (∀ (e : B) (i : Fin n) (v : V), e * e = 0 →
      transport (Pi.single i e) N v = v + e • N i v) ∧
    (∀ (e d : B) (i j : Fin n) (v : V), e * e = 0 → d * d = 0 → (∀ l, D l e = 0) → (∀ l, D l d = 0) →
      transport (Pi.single i e) N (transport (Pi.single j d) N v)
        - transport (Pi.single j d) N (transport (Pi.single i e) N v)
        = (e * d) • (N i (N j v) - N j (N i v))) ∧
    (∀ (M : Fin n → Module.End ℚ V) (φ : V →ₗ[B] V), (∀ i j, Commute (N i) (N j)) → (∀ i j, Commute (M i) (M j)) →
      (∀ i v, φ (N i v) = M i (φ v)) →
      ∀ h : Fin n → B, (∀ i, IsNilpotent (h i)) → (∀ i v, N i (h i • v) = h i • N i v) →
        (∀ i v, M i (h i • v) = h i • M i v) → (∀ i j v, N i (h j • v) = h j • N i v) →
        (∀ i j v, M i (h j • v) = h j • M i v) → ∀ v, φ (transport h N v) = transport h M (φ v)) := by
  sorry

end
end OMA.S_mo_98633
