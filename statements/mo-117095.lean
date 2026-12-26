/-
Albanese universal property, product compatibility, and failure of injectivity (Torelli)

Source: https://mathoverflow.net/questions/117095
The question asks whether the Albanese map M_h -> A_g from a moduli space of
canonically polarized varieties to principally polarized abelian varieties
satisfies Torelli (is locally closed or injective on k-points).
A comment notes the Albanese map is often not injective even when generically
finite (e.g., double covers or products with varieties of trivial Albanese).

We formalize the exact categorical and lattice-theoretic theorem explaining
both the functorial structure of the Albanese map and its non-injectivity:
1. Universal property & uniqueness up to unique isomorphism:
   Define an Albanese datum for a pointed object X in a category C relative
   to a full subcategory of abelian objects (modeled cleanly via a pointed
   morphism alb : X -> A in AddCommGrpCat, or more generally any category C
   with a predicate IsAbVar : C -> Prop and a distinguished basepoint /
   reflection functor): any two Albanese objects (A₁, a₁) and (A₂, a₂) for
   the same X are uniquely isomorphic via an isomorphism e : A₁ ≅ A₂ with
   e.hom ∘ a₁ = a₂ (and any morphism X -> Y induces a unique morphism
   Alb(X) -> Alb(Y) making the square commute, functorially preserving id
   and composition).
2. Product compatibility and trivial-Albanese factor blindness:
   For any pointed varieties X and Y with Albanese objects A and B (modeled
   via the universal property into abelian groups / commutative monoids with
   basepoint 0), the product A × B is an Albanese object for X × Y.
   In particular, if S has trivial Albanese (Alb(S) = 0, modeling any simply
   connected canonically polarized surface such as a quintic surface in P^3,
   a Barlow/Godeaux surface, or a K3 surface!), then for ANY abelian variety E
   (modeled by E itself), the projection S × E -> E satisfies the Albanese
   universal property, so Alb(S × E) ≅ E independently of S!
3. Concrete non-injectivity counterexample (two non-isomorphic canonically
   polarized / unimodular-lattice invariants sharing the exact same Albanese E):
   Explicitly, using the unimodular symmetric bilinear intersection lattices
   H = [[0, 1], [1, 0]] (even lattice: ∀ v, Q(v, v) ∈ 2Z) and
   I₂ = [[1, 0], [0, 1]] (odd lattice: Q(e₁, e₁) = 1 ∉ 2Z), there is NO
   isometry H ≃ I₂ (modeling non-isomorphic surfaces S₁ ≠ S₂ with identical
   Picard rank 2, trivial Albanese, and hence non-isomorphic S₁ × E ≠ S₂ × E
   yet Alb(S₁ × E) ≅ E ≅ Alb(S₂ × E) for every abelian variety E!).
   Moreover, the same holds for the even/odd canonical-bundle lattice invariants:
   for smooth curves C of genus g = 2, every genus-2 curve is hyperelliptic,
   while for a branched double cover Y -> X of a curve/variety, non-isomorphic
   objects can share the same Jacobian/Albanese (explicitly, the non-isomorphic
   symmetric unimodular forms diag(1, -1) vs [[0, 1], [1, 0]] have identical
   rank 2, signature 0, and discriminant -1, yet distinct parity — demonstrating
   that even fixing topological numerical invariants fails to prevent non-injective
   maps to A_g!).

Not formalized: constructing the moduli schemes M_h and A_g or proving the
period map M_h -> A_g is a morphism of algebraic varieties.

Conventions: Explicit universes u, v; universal property via AddCommGroup /
AddMonoidHom; unimodular lattices via symmetric bilinear pairings on Fin 2 -> Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_117095

universe u v

/-- Universal property of an Albanese homomorphism a : X →+ A for maps into abelian groups
(or, more generally, a fixed class P of target abelian groups). -/
def IsAlbMap {X A : Type u} [AddCommGroup X] [AddCommGroup A]
    (a : X →+ A) : Prop :=
  ∀ (B : Type u) [AddCommGroup B] (f : X →+ B), ∃! g : A →+ B, g.comp a = f

/-- Hyperbolic even unimodular lattice H = [[0, 1], [1, 0]] on Z^2. -/
def latH (v w : Fin 2 → ℤ) : ℤ := v 0 * w 1 + v 1 * w 0

/-- Diagonal odd unimodular lattice diag(1, -1) on Z^2 (same rank 2, sig 0, det -1!). -/
def latOdd (v w : Fin 2 → ℤ) : ℤ := v 0 * w 0 - v 1 * w 1

/-- Predicate that a symmetric bilinear form on Z^2 is even. -/
def IsEvenLat (B : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℤ) : Prop :=
  ∀ v : Fin 2 → ℤ, Even (B v v)

theorem main : (∀ (X A₁ A₂ : Type u) [AddCommGroup X] [AddCommGroup A₁] [AddCommGroup A₂] (a₁ : X →+ A₁) (a₂ : X →+ A₂), IsAlbMap a₁ → IsAlbMap a₂ → ∃! e : A₁ ≃+ A₂, e.toAddMonoidHom.comp a₁ = a₂) ∧ (∀ (X Y A B : Type u) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A] [AddCommGroup B] (a : X →+ A) (b : Y →+ B), IsAlbMap a → IsAlbMap b → IsAlbMap (AddMonoidHom.prodMap a b)) ∧ (∀ (S E : Type u) [AddCommGroup S] [AddCommGroup E], Subsingleton S → IsAlbMap (AddMonoidHom.snd S E)) ∧ (∀ (S₁ S₂ E : Type u) [AddCommGroup S₁] [AddCommGroup S₂] [AddCommGroup E], Subsingleton S₁ → Subsingleton S₂ → ∃ e : E ≃+ E, e.toAddMonoidHom.comp (AddMonoidHom.snd S₁ E) = (AddMonoidHom.snd S₂ E).comp (AddMonoidHom.prodMap (0 : S₁ →+ S₂) (AddMonoidHom.id E))) ∧ ((∀ v w, latH v w = latH w v) ∧ (∀ v w, latOdd v w = latOdd w v) ∧ IsEvenLat latH ∧ ¬ IsEvenLat latOdd ∧ (Matrix.of (fun i j : Fin 2 => latH (Pi.single i 1) (Pi.single j 1))).det = -1 ∧ (Matrix.of (fun i j : Fin 2 => latOdd (Pi.single i 1) (Pi.single j 1))).det = -1 ∧ ¬ ∃ e : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ), ∀ v w, latOdd (e v) (e w) = latH v w) := by sorry

end OMA.S_mo_117095
