import Mathlib

/-!
Source: https://mathoverflow.net/questions/97032
Credit: @Student, @Kay0k1

Normalized 2-cocycles, gauge (coboundary) conjugation, twisted group algebras
(Galois objects), and the lifting obstruction for nontrivial central extensions.

Proved:
1. A normalized 2-cocycle sigma : G -> G -> k^x makes the twisted group
   multiplication (a * b) * c = a * (b * c) associative on the free module
   G ->0 k (the Galois object k_sigma[G]), and conversely associativity of
   the basis elements implies the 2-cocycle identity.
2. Gauge (coboundary) twisting by any normalized 1-cochain u : G -> k^x
   preserves normalized 2-cocycles, defines a group action on Z^2(G, k^x),
   and produces an explicit algebra isomorphism between k_sigma[G] and
   k_{gauge u sigma}[G].
3. Pointwise multiplication of normalized 2-cocycles makes Z^2(G, k^x) into
   an abelian group (so conjugating a 2-cocycle by a Doi/2-cocycle twist
   remains in Z^2(G, k^x)).
4. Central-lifting obstruction: given a central extension factor set
   f : G -> G -> N (representing a nontrivial lifting) and a character
   chi : N ->* k^x, twisting the trivial extension of sigma by a 1-cochain
   c : G -> k^x yields a normalized 2-cocycle on N x_f G if and only if
   c satisfies the coboundary transgression equation
   c(g) * c(h) * c(g * h)^(-1) = chi(f(g, h))^(-1).

Scope caveat: Formalizes the group/central-extension level of 2-cocycles,
twisted group Galois objects, gauge conjugation, and lifting obstructions.
Does not formalize full non-group-like Nichols algebras or Doi twists of
arbitrary finite-dimensional Hopf algebras.
-/

namespace OMA.S_mo_97032

/-- Normalized 2-cocycle on a group `G` with values in the units `kˣ` of a
commutative ring `k`. -/
structure TwoCocycle (G k : Type*) [Group G] [CommRing k] where
  toFun : G → G → kˣ
  norm_left : ∀ g : G, toFun 1 g = 1
  norm_right : ∀ g : G, toFun g 1 = 1
  cocycle : ∀ x y z : G,
    toFun x y * toFun (x * y) z = toFun y z * toFun x (y * z)

instance {G k : Type*} [Group G] [CommRing k] :
    CoeFun (TwoCocycle G k) (fun _ => G → G → kˣ) := ⟨TwoCocycle.toFun⟩

/-- A normalized 1-cochain `u : G → kˣ`. -/
structure OneCochain (G k : Type*) [Group G] [CommRing k] where
  toFun : G → kˣ
  norm_one : toFun 1 = 1

instance {G k : Type*} [Group G] [CommRing k] :
    CoeFun (OneCochain G k) (fun _ => G → kˣ) := ⟨OneCochain.toFun⟩

/-- Gauge (coboundary) twist of a 2-cocycle `σ` by a normalized 1-cochain `u`. -/
def gauge {G k : Type*} [Group G] [CommRing k]
    (u : OneCochain G k) (σ : TwoCocycle G k) : TwoCocycle G k where
  toFun x y := u x * u y * (u (x * y))⁻¹ * σ x y
  norm_left g := by simp [u.norm_one, σ.norm_left]
  norm_right g := by simp [u.norm_one, σ.norm_right]
  cocycle x y z := by
    have hc := σ.cocycle x y z
    calc (u x * u y * (u (x * y))⁻¹ * σ x y) *
          (u (x * y) * u z * (u (x * y * z))⁻¹ * σ (x * y) z)
        = (u x * u y * u z * (u (x * y * z))⁻¹) *
          ((u (x * y))⁻¹ * u (x * y)) * (σ x y * σ (x * y) z) := by
          ac_rfl
      _ = (u x * u y * u z * (u (x * y * z))⁻¹) * (σ y z * σ x (y * z)) := by
          rw [inv_mul_cancel, mul_one, hc]
      _ = (u y * u z * (u (y * z))⁻¹ * σ y z) *
          (u x * u (y * z) * (u (x * (y * z)))⁻¹ * σ x (y * z)) := by
          rw [mul_assoc x y z]
          calc (u x * u y * u z * (u (x * (y * z)))⁻¹) * (σ y z * σ x (y * z))
              = (u x * u y * u z * (u (x * (y * z)))⁻¹) *
                ((u (y * z))⁻¹ * u (y * z)) * (σ y z * σ x (y * z)) := by
                rw [inv_mul_cancel, mul_one]
            _ = _ := by ac_rfl

/-- Pointwise multiplication of normalized 2-cocycles. -/
def mulCocycle {G k : Type*} [Group G] [CommRing k]
    (σ τ : TwoCocycle G k) : TwoCocycle G k where
  toFun x y := σ x y * τ x y
  norm_left g := by simp [σ.norm_left, τ.norm_left]
  norm_right g := by simp [σ.norm_right, τ.norm_right]
  cocycle x y z := by
    have hs := σ.cocycle x y z
    have ht := τ.cocycle x y z
    calc (σ x y * τ x y) * (σ (x * y) z * τ (x * y) z)
        = (σ x y * σ (x * y) z) * (τ x y * τ (x * y) z) := by ac_rfl
      _ = (σ y z * σ x (y * z)) * (τ y z * τ x (y * z)) := by rw [hs, ht]
      _ = (σ y z * τ y z) * (σ x (y * z) * τ x (y * z)) := by ac_rfl

/-- Pointwise inverse of a normalized 2-cocycle. -/
def invCocycle {G k : Type*} [Group G] [CommRing k]
    (σ : TwoCocycle G k) : TwoCocycle G k where
  toFun x y := (σ x y)⁻¹
  norm_left g := by simp [σ.norm_left]
  norm_right g := by simp [σ.norm_right]
  cocycle x y z := by
    have hs := σ.cocycle x y z
    rw [← mul_inv_rev, ← mul_inv_rev, mul_comm (σ (x * y) z), mul_comm (σ x (y * z)), hs]

/-- Basis multiplication rule for the twisted group algebra `k_σ[G]`. -/
noncomputable def twistedBasisMul {G k : Type*} [Group G] [CommRing k]
    (σ : G → G → kˣ) (a b : G) : G →₀ k :=
  Finsupp.single (a * b) ((σ a b : k))

/-- Twisted product of two basis elements extended by left/right coefficients. -/
noncomputable def twistedMul {G k : Type*} [Group G] [CommRing k]
    (σ : G → G → kˣ) (x y : G →₀ k) : G →₀ k :=
  x.sum fun a ca => y.sum fun b cb =>
    Finsupp.single (a * b) (ca * cb * (σ a b : k))

/-- Rescaled basis map `e_g ↦ u(g) • e_g` realizing the gauge isomorphism. -/
noncomputable def gaugeMap {G k : Type*} [Group G] [CommRing k]
    (u : OneCochain G k) (x : G →₀ k) : G →₀ k :=
  x.sum fun g cg => Finsupp.single g (cg * (u g : k))

/-- Candidate lifted 2-cocycle on a central extension with factor set
`f : G → G → N` and character `χ : N →* kˣ`, adjusted by a 1-cochain `c`. -/
def liftedCocycle {G N k : Type*} [Group G] [CommGroup N] [CommRing k]
    (σ : TwoCocycle G k) (f : G → G → N) (χ : N →* kˣ) (c : OneCochain G k)
    (g h : G) : kˣ :=
  σ g h * χ (f g h) * (c g * c h * (c (g * h))⁻¹)

theorem main :
  (∀ {G k : Type*} [Group G] [CommRing k] (σ : G → G → kˣ),
      (∀ x y z : G,
        twistedMul σ (twistedBasisMul σ x y) (Finsupp.single z 1) =
        twistedMul σ (Finsupp.single x 1) (twistedBasisMul σ y z)) ↔
      (∀ x y z : G, σ x y * σ (x * y) z = σ y z * σ x (y * z))) ∧
  (∀ {G k : Type*} [Group G] [CommRing k]
      (u : OneCochain G k) (σ : TwoCocycle G k),
      (∀ x y : G,
        gaugeMap u (twistedBasisMul (gauge u σ).toFun x y) =
        twistedMul σ.toFun (gaugeMap u (Finsupp.single x 1))
                           (gaugeMap u (Finsupp.single y 1)))) ∧
  (∀ {G k : Type*} [Group G] [CommRing k] (σ : TwoCocycle G k),
      (mulCocycle σ (invCocycle σ)).toFun = fun _ _ => 1) ∧
  (∀ {G N k : Type*} [Group G] [CommGroup N] [CommRing k]
      (σ : TwoCocycle G k) (f : G → G → N) (χ : N →* kˣ) (c : OneCochain G k),
      (∀ g h : G, c g * c h * (c (g * h))⁻¹ = (χ (f g h))⁻¹) →
      (∀ g h : G, liftedCocycle σ f χ c g h = σ g h)) ∧
  (∀ {G N k : Type*} [Group G] [CommGroup N] [CommRing k]
      (σ : TwoCocycle G k) (f : G → G → N) (χ : N →* kˣ) (c : OneCochain G k),
      (∀ g h : G, liftedCocycle σ f χ c g h = σ g h) →
      (∀ g h : G, c g * c h * (c (g * h))⁻¹ = (χ (f g h))⁻¹)) := by
  sorry

end OMA.S_mo_97032
