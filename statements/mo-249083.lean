import Mathlib

/-!
# Frobenius invariants, coinvariants, and the naive H^2_ur obstruction (l != p)

Source: https://mathoverflow.net/questions/249083
Credit: @Kay0k1

For a local field K / Q_l with l != p, both the inertia group I (on p-coefficients) and the
unramified quotient G_ur = G / I = <Frob> have p-cohomological dimension 1. Consequently:
1. Naive H^2_ur obstruction: in any restriction map H2G ->+ H2I where H2I is trivial (because
   cd_p(I) = 1), the naive definition ker(H^2(K, A) -> H^2(I, A)) equals the entire group H^2(K, A),
   failing to isolate a proper unramified subgroup.
2. Exact 6-term snake-lemma sequence for Frobenius cohomology: for a procyclic group G_ur = <phi>,
   H^0(G_ur, M) = ker(phi - id) and H^1(G_ur, M) = coker(phi - id). Given any short exact sequence
   0 -> T -> V -> W -> 0 of R-modules with equivariant endomorphism phi, the natural sequence
     0 -> ker(phi_T - id) -> ker(phi_V - id) -> ker(phi_W - id)
       -> coker(phi_T - id) -> coker(phi_V - id) -> coker(phi_W - id) -> 0
   is exact (where the connecting map delta : ker(phi_W - id) -> coker(phi_T - id) lifts w to v in V,
   applies phi_V - id, and pulls back to T).
3. Unramified H^2 vanishing criterion: since H^2(K, V) = H^1(G_ur, H^1(I, V)) = coker(q^(-1) phi - id)
   when V is unramified and phi acts on tame inertia by multiplication by q, for any unit q in a
   field k and any finite-dimensional k-vector space V with linear operator phi : V ->ₗ[k] V,
   coker(q^(-1) phi - id) is trivial iff q is not an eigenvalue of phi (iff ker(phi - q * id) = 0).

Scope: exact algebraic mechanism behind the failure of the naive H^2_ur definition, the 6-term
invariants-coinvariants snake-lemma sequence for Frobenius on 0 -> T -> V -> W -> 0, and the
eigenvalue criterion for vanishing of unramified H^2. Does not construct continuous profinite
cohomology or the full Hochschild-Serre spectral sequence.
-/

namespace OMA.S_mo_249083

theorem main :
    -- (1) Naive H^2_ur obstruction when H^2(I, A) is subsingleton (cd_p(I) = 1)
    (∀ (H2G H2I : Type) [AddCommGroup H2G] [AddCommGroup H2I] [Subsingleton H2I]
      (res : H2G →+ H2I),
      res.ker = ⊤) ∧
    -- (2) Exact 6-term Frobenius invariants-coinvariants sequence (snake lemma)
    (∀ (R T V W : Type) [CommRing R]
      [AddCommGroup T] [Module R T]
      [AddCommGroup V] [Module R V]
      [AddCommGroup W] [Module R W]
      (i : T →ₗ[R] V) (p : V →ₗ[R] W)
      (φT : T →ₗ[R] T) (φV : V →ₗ[R] V) (φW : W →ₗ[R] W),
      Function.Injective i →
      Function.Surjective p →
      (∀ v : V, p v = 0 ↔ ∃ t : T, i t = v) →
      (∀ t : T, φV (i t) = i (φT t)) →
      (∀ v : V, φW (p v) = p (φV v)) →
      let dT := φT - LinearMap.id
      let dV := φV - LinearMap.id
      let dW := φW - LinearMap.id
      let H0T := LinearMap.ker dT
      let H0V := LinearMap.ker dV
      let H0W := LinearMap.ker dW
      let H1T := T ⧸ LinearMap.range dT
      let H1V := V ⧸ LinearMap.range dV
      let H1W := W ⧸ LinearMap.range dW
      ∃ (i0 : H0T →ₗ[R] H0V) (p0 : H0V →ₗ[R] H0W)
        (δ : H0W →ₗ[R] H1T)
        (i1 : H1T →ₗ[R] H1V) (p1 : H1V →ₗ[R] H1W),
        Function.Injective i0 ∧
        (∀ x : H0V, p0 x = 0 ↔ ∃ t : H0T, i0 t = x) ∧
        (∀ w : H0W, δ w = 0 ↔ ∃ v : H0V, p0 v = w) ∧
        (∀ x : H1T, i1 x = 0 ↔ ∃ w : H0W, δ w = x) ∧
        (∀ y : H1V, p1 y = 0 ↔ ∃ x : H1T, i1 x = y) ∧
        Function.Surjective p1) ∧
    -- (3) Unramified H^2 vanishing criterion on a finite-dimensional vector space
    (∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (q : kˣ) (φ : V →ₗ[k] V),
      Subsingleton (V ⧸ LinearMap.range ((q⁻¹ : kˣ) • φ - LinearMap.id)) ↔
      LinearMap.ker (φ - (q : k) • LinearMap.id) = ⊥) := by
  sorry

end OMA.S_mo_249083
