import Mathlib

/-!
# Associative and commutative algebras without operads: the Segal condition, on the level of sets

Source: https://mathoverflow.net/questions/348302
Credit: @Kay0k1

The post asks for the definition of A_infinity and E_infinity algebras with the least machinery, and why the commutative case
needs more than the associative case.  For a cartesian monoidal infinity-category C there are two definitions without operads:
* an A_infinity algebra is a functor X from the opposite of the simplex category to C such that the maps X[n] → X[1]^n
  given by the edges i ≤ i + 1 are equivalences;
* an E_infinity algebra is a functor X from finite pointed sets to C such that the maps X(n_+) → X(1_+)^n given by the n maps
  n_+ → 1_+ which keep one point are equivalences.
main proves that for C the category of sets these definitions are correct: they give exactly the monoids and the commutative
monoids.  No multiplication and no axiom is part of the data; both are recovered in a unique way.

A pointed map n_+ → m_+ is written as a function Fin n → Option (Fin m), where none is the base point.
1. The set X(1_+) of a Segal functor X on finite pointed sets has exactly one structure of a commutative monoid for which each
   pointed map acts by the products over its fibres.
2. Every commutative monoid arises in this way.
3. Natural transformations of such functors are the same as homomorphisms of monoids.
4. The set X[1] of a Segal simplicial set X has exactly one structure of a monoid for which the edge a ≤ c of a simplex is the product
   of the edges a ≤ b and b ≤ c, and the degenerate edges are 1.
   If X is not assumed to be the restriction of a functor on finite pointed sets, this monoid need not be commutative, by 5.
5. Every monoid arises in this way.
-/

namespace OMA.S_mo_348302

/-- A functor from finite pointed sets to sets. -/
structure GammaSet where
  obj : ℕ → Type
  map : ∀ {n m : ℕ}, (Fin n → Option (Fin m)) → obj n → obj m
  map_id : ∀ (n : ℕ) (x : obj n), map (fun i => some i) x = x
  map_comp : ∀ {n m l : ℕ} (f : Fin n → Option (Fin m)) (g : Fin m → Option (Fin l)) (x : obj n),
    map (fun i => (f i).bind g) x = map g (map f x)

/-- The pointed map n_+ → 1_+ which keeps only the point i. -/
def rho {n : ℕ} (i : Fin n) : Fin n → Option (Fin 1) := fun j => if j = i then some 0 else none

/-- The Segal condition on a functor on finite pointed sets. -/
def GammaSegal (F : GammaSet) : Prop :=
  ∀ n, Function.Bijective (fun (x : F.obj n) (i : Fin n) => F.map (rho i) x)

/-- Pointed maps act by the products over their fibres. -/
def GammaCompat (F : GammaSet) (M : CommMonoid (F.obj 1)) : Prop :=
  ∀ (n m : ℕ) (φ : Fin n → Option (Fin m)) (x : F.obj n) (j : Fin m),
    F.map (rho j) (F.map φ x) = ∏ i ∈ Finset.univ.filter (fun i => φ i = some j), F.map (rho i) x

/-- Natural transformations. -/
def GammaNatural (F G : GammaSet) (η : ∀ n, F.obj n → G.obj n) : Prop :=
  ∀ (n m : ℕ) (φ : Fin n → Option (Fin m)) (x : F.obj n), η m (F.map φ x) = G.map φ (η n x)

/-- A simplicial set. -/
structure DeltaSet where
  obj : ℕ → Type
  map : ∀ {m n : ℕ}, (Fin (m + 1) →o Fin (n + 1)) → obj n → obj m
  map_id : ∀ (n : ℕ) (x : obj n), map OrderHom.id x = x
  map_comp : ∀ {l m n : ℕ} (f : Fin (l + 1) →o Fin (m + 1)) (g : Fin (m + 1) →o Fin (n + 1)) (x : obj n),
    map (g.comp f) x = map f (map g x)

/-- The edge a ≤ b of the simplex [n]. -/
def edge {n : ℕ} (a b : Fin (n + 1)) (h : a ≤ b) : Fin (1 + 1) →o Fin (n + 1) :=
  ⟨![a, b], Fin.monotone_iff_le_succ.2 (Fin.forall_fin_one.2 h)⟩

/-- The Segal condition on a simplicial set, with one object. -/
def DeltaSegal (D : DeltaSet) : Prop :=
  ∀ n, Function.Bijective
    (fun (x : D.obj n) (i : Fin n) => D.map (edge i.castSucc i.succ (Fin.castSucc_le_succ i)) x)

/-- Degenerate edges are 1 and composite edges are products. -/
def DeltaCompat (D : DeltaSet) (M : Monoid (D.obj 1)) : Prop :=
  ∀ (n : ℕ) (x : D.obj n) (a b c : Fin (n + 1)) (h : a ≤ b) (h' : b ≤ c),
    D.map (edge a a le_rfl) x = 1 ∧
      D.map (edge a c (h.trans h')) x = D.map (edge a b h) x * D.map (edge b c h') x

theorem main :
    (∀ F : GammaSet, GammaSegal F → ∃! M : CommMonoid (F.obj 1), GammaCompat F M) ∧
    (∀ (A : Type) [CommMonoid A], ∃ F : GammaSet, GammaSegal F ∧ ∃ (M : CommMonoid (F.obj 1)) (_ : F.obj 1 ≃* A),
      GammaCompat F M) ∧
    (∀ F G : GammaSet, GammaSegal F → GammaSegal G →
      ∀ (M : CommMonoid (F.obj 1)) (N : CommMonoid (G.obj 1)), GammaCompat F M → GammaCompat G N →
        (∀ f : F.obj 1 →* G.obj 1, ∃! η : ∀ n, F.obj n → G.obj n, GammaNatural F G η ∧ ∀ a, η 1 a = f a) ∧
        (∀ η : ∀ n, F.obj n → G.obj n, GammaNatural F G η → ∃ f : F.obj 1 →* G.obj 1, ∀ a, η 1 a = f a)) ∧
    (∀ D : DeltaSet, DeltaSegal D → ∃! M : Monoid (D.obj 1), DeltaCompat D M) ∧
    (∀ (A : Type) [Monoid A], ∃ D : DeltaSet, DeltaSegal D ∧ ∃ (M : Monoid (D.obj 1)) (_ : D.obj 1 ≃* A),
      DeltaCompat D M) := by
  sorry

end OMA.S_mo_348302
