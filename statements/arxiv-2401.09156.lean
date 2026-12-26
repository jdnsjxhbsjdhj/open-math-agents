import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Galois Cohomology of Doubling Automorphisms of Homogeneous Spherical Varieties

Source: https://arxiv.org/abs/2401.09156
Author: Spencer Leslie, *Symmetric varieties for endoscopic groups* (arXiv:2401.09156v2, 2024),
Section 3.4.2, Conjecture 3.17.

Let `k` be a field of characteristic zero with algebraic closure `K` and absolute Galois group
`Γ = Gal(K/k)` (equipped with the Krull topology), let `G` be a quasi-split connected reductive
linear algebraic `k`-group with a `k`-rational Borel subgroup `B`, and let `X = H \ G` be a
quasi-affine homogeneous spherical `G`-variety over `k` (with `H` a Zariski-closed `k`-subgroup
of `G` and `H₀ = H°` its identity component, `X° = H° \ G`). In Section 3.4, Leslie introduces
the diagonalizable `k`-group scheme `Aut_d(X)` of doubling automorphisms as a quotient of the
`G`-equivariant automorphism group `A_X = Aut^G(X) = H \ N_G(H)`: for the connected cover `X°`,
`Aut_d(X°) = A_{X°} / A_{X°}^d` where `A_{X°}^d` is the common kernel of the eigenvalue
characters attached to Losev's distinguished spherical roots `Δ_{X°}^{dist}` (the primitive
spherical weights `γ ∈ X*(A_{X°})` doubled in Knop's `n`-spherical roots `Δ_{X°}^n` that lie in
the root lattice of `G`, i.e., are trivial on `Z(G)`), and in general (equation (3.11))
`Aut_d(X) = Aut_d(X°) / Aut_d(π₀(H))`. Conjecture 3.17 asserts that the induced map on first
Galois cohomology `H¹(k, A_X) → H¹(k, Aut_d(X))` is always surjective.
-/

namespace OMA.S_arxiv_2401_09156

/-- Entrywise action of a `k`-algebra automorphism `σ : K ≃ₐ[k] K` on `GL_n(K)`. -/
def galActGL {k K : Type*} [CommRing k] [CommRing K] [Algebra k K] {n : ℕ}
    (σ : K ≃ₐ[k] K) (g : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.GeneralLinearGroup (Fin n) K :=
  Matrix.GeneralLinearGroup.map σ.toRingHom g

/-- Zero locus in `GL_n(K)` of a set `P` of `k`-polynomials in the `n × n` matrix entries. -/
def glZeroLocus (k K : Type*) [CommRing k] [CommRing K] [Algebra k K] {n : ℕ}
    (P : Set (MvPolynomial (Fin n × Fin n) k)) :
    Set (Matrix.GeneralLinearGroup (Fin n) K) :=
  {g | ∀ p ∈ P, MvPolynomial.aeval (fun ij : Fin n × Fin n => g.1 ij.1 ij.2) p = 0}

/-- A subset of `GL_n(K)` is Zariski-closed if it is cut out by polynomial equations over `K`. -/
def IsGLZariskiClosed (K : Type*) [CommRing K] {n : ℕ}
    (S : Set (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∃ P : Set (MvPolynomial (Fin n × Fin n) K), S = glZeroLocus K K P

/-- A subset of `GL_n(K)` is Zariski-closed and defined over `k` if it is cut out by polynomial
equations with coefficients in `k`. -/
def IsGLDefinedOver (k K : Type*) [CommRing k] [CommRing K] [Algebra k K] {n : ℕ}
    (S : Set (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∃ P : Set (MvPolynomial (Fin n × Fin n) k), S = glZeroLocus k K P

/-- A function `f : GL_n(K) → K` is regular on `S ⊆ GL_n(K)` if it lies in the restriction of
the coordinate ring `K[GL_n] = K[X_{ij}, det⁻¹]`, i.e., `f(g) · det(g)^r = p(g)` on `S`. -/
def IsRegularOnGL (K : Type*) [CommRing K] {n : ℕ}
    (S : Set (Matrix.GeneralLinearGroup (Fin n) K))
    (f : Matrix.GeneralLinearGroup (Fin n) K → K) : Prop :=
  ∃ (p : MvPolynomial (Fin n × Fin n) K) (r : ℕ),
    ∀ g ∈ S, f g * g.1.det ^ r =
      MvPolynomial.aeval (fun ij : Fin n × Fin n => g.1 ij.1 ij.2) p

/-- A subset `S ⊆ GL_n(K)` is Zariski-connected if it cannot be partitioned into two nonempty
disjoint relatively Zariski-closed subsets. -/
def IsZariskiConnected (K : Type*) [CommRing K] {n : ℕ}
    (S : Set (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∀ Z₁ Z₂ : Set (Matrix.GeneralLinearGroup (Fin n) K),
    IsGLZariskiClosed K Z₁ → IsGLZariskiClosed K Z₂ →
    S ⊆ Z₁ ∪ Z₂ → Disjoint (S ∩ Z₁) (S ∩ Z₂) → S ⊆ Z₁ ∨ S ⊆ Z₂

/-- An element `g ∈ GL_n(K)` is unipotent if `(g - 1)^n = 0`. -/
def IsUnipotentGL {K : Type*} [CommRing K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  (g.1 - 1) ^ n = 0

/-- `G ≤ GL_n(K)` is a connected reductive linear algebraic `k`-group if it is Zariski-closed and
defined over `k`, geometrically Zariski-connected, and has trivial unipotent radical (every
Zariski-closed connected normal unipotent subgroup of `G` is trivial). -/
def IsConnectedReductiveGroup (k K : Type*) [CommRing k] [CommRing K] [Algebra k K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  IsGLDefinedOver k K (G : Set (Matrix.GeneralLinearGroup (Fin n) K)) ∧
  IsZariskiConnected K (G : Set (Matrix.GeneralLinearGroup (Fin n) K)) ∧
  ∀ U : Subgroup (Matrix.GeneralLinearGroup (Fin n) K),
    U ≤ G →
    IsGLZariskiClosed K (U : Set (Matrix.GeneralLinearGroup (Fin n) K)) →
    IsZariskiConnected K (U : Set (Matrix.GeneralLinearGroup (Fin n) K)) →
    (∀ g ∈ G, ∀ u ∈ U, g * u * g⁻¹ ∈ U) →
    (∀ u ∈ U, IsUnipotentGL u) →
    U = ⊥

/-- `B ≤ G` is a Borel subgroup of `G` if it is a maximal Zariski-closed connected solvable
subgroup of `G`. -/
def IsBorelSubgroup (K : Type*) [CommRing K] {n : ℕ}
    (G B : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  B ≤ G ∧
  IsGLZariskiClosed K (B : Set (Matrix.GeneralLinearGroup (Fin n) K)) ∧
  IsZariskiConnected K (B : Set (Matrix.GeneralLinearGroup (Fin n) K)) ∧
  Group.IsSolvable B ∧
  ∀ B' : Subgroup (Matrix.GeneralLinearGroup (Fin n) K),
    B ≤ B' → B' ≤ G →
    IsGLZariskiClosed K (B' : Set (Matrix.GeneralLinearGroup (Fin n) K)) →
    IsZariskiConnected K (B' : Set (Matrix.GeneralLinearGroup (Fin n) K)) →
    Group.IsSolvable B' →
    B' = B

/-- `H₀` is the algebraic identity component `H°` of `H` if `H₀` is a Zariski-closed connected
normal subgroup of `H` of finite index. -/
def IsIdentityComponent (K : Type*) [CommRing K] {n : ℕ}
    (H H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  H₀ ≤ H ∧
  IsGLZariskiClosed K (H₀ : Set (Matrix.GeneralLinearGroup (Fin n) K)) ∧
  IsZariskiConnected K (H₀ : Set (Matrix.GeneralLinearGroup (Fin n) K)) ∧
  (∀ h ∈ H, ∀ h₀ ∈ H₀, h * h₀ * h⁻¹ ∈ H₀) ∧
  (∃ F : Finset (Matrix.GeneralLinearGroup (Fin n) K),
    (↑F : Set (Matrix.GeneralLinearGroup (Fin n) K)) ⊆ H ∧
    ∀ h ∈ H, ∃ r ∈ F, h * r⁻¹ ∈ H₀)

/-- `H ≤ G` is a spherical subgroup with respect to the Borel subgroup `B` (so `X = H \ G` is a
homogeneous spherical `G`-variety) if some `(H, B)`-double coset `H g₀ B` is a nonempty
Zariski-open subset of `G`. -/
def IsSphericalSubgroup (K : Type*) [CommRing K] {n : ℕ}
    (G B H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∃ (g₀ : Matrix.GeneralLinearGroup (Fin n) K)
    (Z : Set (Matrix.GeneralLinearGroup (Fin n) K)),
    g₀ ∈ G ∧
    IsGLZariskiClosed K Z ∧
    ¬ ((G : Set (Matrix.GeneralLinearGroup (Fin n) K)) ⊆ Z) ∧
    {g ∈ (G : Set (Matrix.GeneralLinearGroup (Fin n) K)) | g ∉ Z} =
      {g | ∃ h ∈ H, ∃ b ∈ B, g = h * g₀ * b}

/-- The homogeneous variety `X = H \ G` is quasi-affine if left `H`-invariant regular functions
`K[X] = K[G]^H` separate right `H`-cosets in `G`. -/
def IsQuasiAffineQuotient (K : Type*) [CommRing K] {n : ℕ}
    (G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∀ g₁ ∈ G, ∀ g₂ ∈ G,
    (∀ f : Matrix.GeneralLinearGroup (Fin n) K → K,
      IsRegularOnGL K (G : Set (Matrix.GeneralLinearGroup (Fin n) K)) f →
      (∀ h ∈ H, ∀ g ∈ G, f (h * g) = f g) →
      f g₁ = f g₂) →
    ∃ h ∈ H, g₂ = h * g₁

/-- A homomorphism `χ : B →* Kˣ` is an algebraic character of `B` if its underlying `K`-valued
function is the restriction of a regular function on `B`. -/
def IsAlgCharacter (K : Type*) [CommRing K] {n : ℕ}
    (B : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (χ : B →* Kˣ) : Prop :=
  ∃ f : Matrix.GeneralLinearGroup (Fin n) K → K,
    IsRegularOnGL K (B : Set (Matrix.GeneralLinearGroup (Fin n) K)) f ∧
    ∀ b : B, f b.1 = (χ b : K)

/-- `f` is a nonzero regular `B`-semi-invariant on `H₀ \ G` of algebraic weight `χ : B →* Kˣ`
(a highest-weight vector in `K[H₀ \ G]^{(B)}_χ`). -/
def IsRegBSemiInvariant (K : Type*) [CommRing K] {n : ℕ}
    (G B H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (χ : B →* Kˣ) (f : Matrix.GeneralLinearGroup (Fin n) K → K) : Prop :=
  IsAlgCharacter K B χ ∧
  IsRegularOnGL K (G : Set (Matrix.GeneralLinearGroup (Fin n) K)) f ∧
  (∃ g : G, f g.1 ≠ 0) ∧
  (∀ h : H₀, ∀ g : G, f (h.1 * g.1) = f g.1) ∧
  (∀ b : B, ∀ g : G, f (g.1 * b.1) = (χ b : K) * f g.1)

/-- The pair `(P, Q)` represents a nonzero rational `B`-semi-invariant `P / Q ∈ K(H₀ \ G)^{(B)}`
of algebraic weight `χ : B →* Kˣ`. -/
def IsRatBSemiInvariant (K : Type*) [CommRing K] {n : ℕ}
    (G B H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (χ : B →* Kˣ) (P Q : Matrix.GeneralLinearGroup (Fin n) K → K) : Prop :=
  IsAlgCharacter K B χ ∧
  IsRegularOnGL K (G : Set (Matrix.GeneralLinearGroup (Fin n) K)) P ∧
  IsRegularOnGL K (G : Set (Matrix.GeneralLinearGroup (Fin n) K)) Q ∧
  (∃ g : G, P g.1 ≠ 0 ∧ Q g.1 ≠ 0) ∧
  (∀ h : H₀, ∀ g : G, P (h.1 * g.1) * Q g.1 = P g.1 * Q (h.1 * g.1)) ∧
  (∀ b : B, ∀ g : G, P (g.1 * b.1) * Q g.1 = (χ b : K) * (P g.1 * Q (g.1 * b.1)))

/-- The spherical weight lattice `𝔛 = X*(A_{X°})` of `X° = H₀ \ G`, realized as the set of
algebraic characters of `B` admitting a nonzero rational `B`-semi-invariant on `H₀ \ G`. -/
def sphericalWeights (K : Type*) [CommRing K] {n : ℕ}
    (G B H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Set (B →* Kˣ) :=
  {χ | ∃ P Q : Matrix.GeneralLinearGroup (Fin n) K → K,
    IsRatBSemiInvariant K G B H₀ χ P Q}

/-- The right `G`-submodule `V(f) ⊆ K[G]` spanned by the right `G`-translates of `f`. -/
def rightTranslateSpan (K : Type*) [CommRing K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (f : Matrix.GeneralLinearGroup (Fin n) K → K) : Submodule K (G → K) :=
  Submodule.span K (Set.range (fun x : G => fun g : G => f (g.1 * x.1)))

/-- Knop's root monoid `Λ_{X°}^+` of `X° = H₀ \ G` (written multiplicatively in `B →* Kˣ`),
generated by `χ₁ · χ₂ · χ₃⁻¹` over triples of dominant spherical weights with
`V(χ₃) ⊆ V(χ₁) · V(χ₂)` in `K[X°]`. -/
def knopRootMonoid (K : Type*) [CommRing K] {n : ℕ}
    (G B H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Submonoid (B →* Kˣ) :=
  Submonoid.closure
    {γ | ∃ (χ₁ χ₂ χ₃ : B →* Kˣ)
        (f₁ f₂ f₃ : Matrix.GeneralLinearGroup (Fin n) K → K),
      IsRegBSemiInvariant K G B H₀ χ₁ f₁ ∧
      IsRegBSemiInvariant K G B H₀ χ₂ f₂ ∧
      IsRegBSemiInvariant K G B H₀ χ₃ f₃ ∧
      rightTranslateSpan K G f₃ ≤
        Submodule.span K {h : G → K |
          ∃ u ∈ rightTranslateSpan K G f₁, ∃ v ∈ rightTranslateSpan K G f₂, h = u * v} ∧
      γ = χ₁ * χ₂ * χ₃⁻¹}

/-- Knop's `n`-spherical roots `Δ_{X°}^n`: the indecomposable nontrivial generators of the root
monoid `Λ_{X°}^+`. -/
def nSphericalRoots (K : Type*) [CommRing K] {n : ℕ}
    (G B H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Set (B →* Kˣ) :=
  {β | β ∈ knopRootMonoid K G B H₀ ∧ β ≠ 1 ∧
    ∀ β₁ ∈ knopRootMonoid K G B H₀, ∀ β₂ ∈ knopRootMonoid K G B H₀,
      β₁ * β₂ = β → β₁ = 1 ∨ β₂ = 1}

/-- Losev's distinguished spherical roots `Δ_{X°}^{dist}` of `X° = H₀ \ G` (Lemma 3.9 and
Remark 3.10): the primitive spherical weights `χ ∈ X*(A_{X°})` that are doubled in `Δ_{X°}^n`
(`χ² ∈ Δ_{X°}^n`) and lie in the root lattice of `G` (equivalently, are trivial on `Z(G) ⊆ B`,
excluding Losev type (D)). -/
def distSphericalRoots (K : Type*) [CommRing K] {n : ℕ}
    (G B H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Set (B →* Kˣ) :=
  {χ | χ ∈ sphericalWeights K G B H₀ ∧ χ ≠ 1 ∧
    (∀ m : ℕ, 0 < m → ∀ η ∈ sphericalWeights K G B H₀, η ^ m = χ → m = 1) ∧
    χ ^ 2 ∈ nSphericalRoots K G B H₀ ∧
    ∀ z : B, (∀ g : G, z.1 * g.1 = g.1 * z.1) → χ z = 1}

/-- The normalizer `N_G(H) = N_{GL_n(K)}(H) ∩ G` of `H` inside `G`. -/
def normalizerIn {K : Type*} [CommRing K] {n : ℕ}
    (G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  Subgroup.normalizer (H : Set (Matrix.GeneralLinearGroup (Fin n) K)) ⊓ G

/-- The simultaneous normalizer `N_G(H) ∩ N_G(H₀)` (equal to `N_G(H)` when `H₀ = H°`). -/
def normalizerInBoth {K : Type*} [CommRing K] {n : ℕ}
    (G H H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  (Subgroup.normalizer (H : Set (Matrix.GeneralLinearGroup (Fin n) K)) ⊓
    Subgroup.normalizer (H₀ : Set (Matrix.GeneralLinearGroup (Fin n) K))) ⊓ G

/-- `H` regarded as a normal subgroup of `N_G(H) ∩ N_G(H₀)`. -/
def stabSubgroup {K : Type*} [CommRing K] {n : ℕ}
    (G H H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Subgroup (normalizerInBoth G H H₀) :=
  H.subgroupOf (normalizerInBoth G H H₀)

/-- Normality of `H` inside `N_G(H) ∩ N_G(H₀)`. -/
instance instNormalStabSubgroup {K : Type*} [CommRing K] {n : ℕ}
    (G H H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    (stabSubgroup G H H₀).Normal :=
  ⟨fun x hx g => (g.2.1.1 x).mp hx⟩

/-- The `G`-equivariant automorphism group `A_X(K) = Aut^G(X)(K) = H \ N_G(H)` of `X = H \ G`. -/
abbrev autGroup {K : Type*} [CommRing K] {n : ℕ}
    (G H H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Type _ :=
  normalizerInBoth G H H₀ ⧸ stabSubgroup G H H₀

/-- An element `x ∈ N_G(H₀)` lies in the kernel `A_{X°}^d` of all distinguished doubling
characters `μ_χ = ⟨χ, ·⟩` (Definition 3.12) if left translation by `x` preserves every rational
`B`-semi-invariant on `H₀ \ G` of weight `χ ∈ Δ_{X°}^{dist}`. -/
def FixesDistinguishedRoots (K : Type*) [CommRing K] {n : ℕ}
    (G B H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (x : Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  ∀ χ ∈ distSphericalRoots K G B H₀,
    ∀ P Q : Matrix.GeneralLinearGroup (Fin n) K → K,
      IsRatBSemiInvariant K G B H₀ χ P Q →
      ∀ g : G, P (x * g.1) * Q g.1 = P g.1 * Q (x * g.1)

/-- Preimage in `N_G(H₀)` of the subgroup generated by `A_{X°}^d` and `π₀(H) = H / H₀`. -/
def autDPrekernel (K : Type*) [CommRing K] {n : ℕ}
    (G B H H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Subgroup (normalizerIn G H₀) :=
  Subgroup.normalClosure
    ({x : normalizerIn G H₀ | x.1 ∈ H} ∪
      {x : normalizerIn G H₀ | FixesDistinguishedRoots K G B H₀ x.1})

/-- Normality of `autDPrekernel` inside `N_G(H₀)`. -/
instance instNormalAutDPrekernel (K : Type*) [CommRing K] {n : ℕ}
    (G B H H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    (autDPrekernel K G B H H₀).Normal :=
  Subgroup.normalClosure_normal

/-- The group of doubling automorphisms `Aut_d(X)(K) = Aut_d(X°)(K) / Aut_d(π₀(H))(K)` of
`X = H \ G` (Leslie, Section 3.4, equations (3.7) and (3.11)). -/
abbrev autD (K : Type*) [CommRing K] {n : ℕ}
    (G B H H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Type _ :=
  normalizerIn G H₀ ⧸ autDPrekernel K G B H H₀

/-- The canonical quotient homomorphism `q_X : A_X(K) → Aut_d(X)(K)` (diagram (3.12)). -/
def toAutD (K : Type*) [CommRing K] {n : ℕ}
    (G B H H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    autGroup G H H₀ →* autD K G B H H₀ :=
  QuotientGroup.lift (stabSubgroup G H H₀)
    ((QuotientGroup.mk' (autDPrekernel K G B H H₀)).comp
      (Subgroup.inclusion (fun _ hx => ⟨hx.1.2, hx.2⟩)))
    (fun _ hx => (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl hx)))

/-- `act` is the Galois action of `Gal(K/k)` on a subquotient `N ⧸ M` of `GL_n(K)` induced by
entrywise Galois conjugation `galActGL`. -/
def IsInducedGalAction (k K : Type*) [Field k] [Field K] [Algebra k K] {n : ℕ}
    (N : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (M : Subgroup N) [M.Normal]
    (act : (K ≃ₐ[k] K) → (N ⧸ M) → (N ⧸ M)) : Prop :=
  (∀ (σ : K ≃ₐ[k] K) (x : N), galActGL σ x.1 ∈ N) ∧
  ∀ (σ : K ≃ₐ[k] K) (x y : N), y.1 = galActGL σ x.1 →
    act σ (QuotientGroup.mk x) = QuotientGroup.mk y

/-- A map `c : Gal(K/k) → Q` is a continuous `1`-cocycle (for the Krull topology on `Gal(K/k)`
and the discrete topology on `Q`) if it is locally constant and satisfies
`c (σ * τ) = c σ * act σ (c τ)`. -/
def IsContOneCocycle {k K Q : Type*} [Field k] [Field K] [Algebra k K] [Group Q]
    (act : (K ≃ₐ[k] K) → Q → Q) (c : (K ≃ₐ[k] K) → Q) : Prop :=
  (∀ σ : K ≃ₐ[k] K, {τ : K ≃ₐ[k] K | c τ = c σ} ∈ nhds σ) ∧
  ∀ σ τ : K ≃ₐ[k] K, c (σ * τ) = c σ * act σ (c τ)

/-- Two `1`-cocycles `c₁, c₂ : Gal(K/k) → Q` are cohomologous if `c₂ σ = b⁻¹ * c₁ σ * act σ b`
for some `b : Q` and all `σ : Gal(K/k)`. -/
def Cohomologous {k K Q : Type*} [Field k] [Field K] [Algebra k K] [Group Q]
    (act : (K ≃ₐ[k] K) → Q → Q) (c₁ c₂ : (K ≃ₐ[k] K) → Q) : Prop :=
  ∃ b : Q, ∀ σ : K ≃ₐ[k] K, c₂ σ = b⁻¹ * c₁ σ * act σ b

/-- Surjectivity of the induced map `H¹(k, A_X) → H¹(k, Aut_d(X))` in continuous Galois
cohomology: for the induced `Gal(K/k)`-actions on `A_X(K)` and `Aut_d(X)(K)`, every continuous
`1`-cocycle valued in `Aut_d(X)(K)` is cohomologous to `q_X ∘ c` for some continuous `1`-cocycle
`c` valued in `A_X(K)`. -/
def IsDoublingH1Surjective (k K : Type*) [Field k] [Field K] [Algebra k K] {n : ℕ}
    (G B H H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∀ (actA : (K ≃ₐ[k] K) → autGroup G H H₀ → autGroup G H H₀)
    (actD : (K ≃ₐ[k] K) → autD K G B H H₀ → autD K G B H H₀),
    IsInducedGalAction k K (normalizerInBoth G H H₀) (stabSubgroup G H H₀) actA →
    IsInducedGalAction k K (normalizerIn G H₀) (autDPrekernel K G B H H₀) actD →
    ∀ d : (K ≃ₐ[k] K) → autD K G B H H₀, IsContOneCocycle actD d →
      ∃ c : (K ≃ₐ[k] K) → autGroup G H H₀, IsContOneCocycle actA c ∧
        Cohomologous actD (fun σ => toAutD K G B H H₀ (c σ)) d

/-- Spencer Leslie (2024), Conjecture 3.17: for every quasi-split connected reductive group `G`
over a field `k` of characteristic zero and every homogeneous spherical `G`-variety `X = H \ G`
over `k`, the map `H¹(k, A_X) → H¹(k, Aut_d(X))` is surjective. -/
theorem main :
    ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
      [IsAlgClosed K] [Algebra.IsAlgebraic k K] (n : ℕ)
      (G B H H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)),
      IsConnectedReductiveGroup k K G →
      IsBorelSubgroup K G B →
      IsGLDefinedOver k K (B : Set (Matrix.GeneralLinearGroup (Fin n) K)) →
      H ≤ G →
      IsGLDefinedOver k K (H : Set (Matrix.GeneralLinearGroup (Fin n) K)) →
      IsIdentityComponent K H H₀ →
      IsSphericalSubgroup K G B H →
      IsQuasiAffineQuotient K G H →
      IsDoublingH1Surjective k K G B H H₀ := by
  sorry

end OMA.S_arxiv_2401_09156
