import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Direct comparison zig-zag between cochain theories

Source: https://mathoverflow.net/questions/327461 (David Roberts, CC BY-SA)
Credit: @PianothShaveck

Use the single-theory characterization in M. Mandell, Cochain Multiplications,
Amer. J. Math. 124 (2002), 547–566, §2, especially Definition 2.2, and
Theorem 1.6. For dg modules it is equivalent to require

* the dimension axiom on simplices, with generator pulled back from a point,
* descent, i.e. the canonical evaluation τ into the homotopy end is a
  natural quasi-isomorphism.

In fact A.1, A.4 and Theorem 1.6 give these tests. Conversely for a single
functor the argument of Proposition 2.4 uses only quasi-isomorphisms from
the point to the simplex values. Hence descent implies A.1–3 by Proposition
1.5(i), and the zero simplex gives A.4. This is the choice of definition
here. The equivalence of definitions is background, not part of the proof.
We use the unnormalized product total complex of the cobar diagram (split
degeneracies), with the horizontal sign given by internal degree.

The comparison requested is a particular natural span between the two
ends. Its center is their simultaneous pullback after good truncation
on each simplex. With the canonical evaluations this gives four arrows.
No comparison of either theory with an ordinary cochain model occurs in
the construction.
-/

open CategoryTheory
noncomputable section
namespace OMA.S_mo_327461

universe u v
variable {k : Type v} [CommRing k]

/-- A graded module is given by its pieces inside an ambient module.
One can always take the product of all degrees for the ambient module.
Only restrictions to the indicated pieces are used. -/
structure System (k : Type v) [CommRing k] where
  V : TopCat.{u} → ModuleCat.{u} k
  gr : ∀ X, ℤ → Submodule k (V X)
  d : ∀ X, V X →ₗ[k] V X
  pull : ∀ {X Y}, (X ⟶ Y) → V Y →ₗ[k] V X
  inc : ∀ X n a, a ∈ gr X n → d X a ∈ gr X (n+1)
  sq : ∀ X a, d X (d X a) = 0
  deg : ∀ {X Y} (f : X ⟶ Y) n a, a ∈ gr Y n → pull f a ∈ gr X n
  id_pull : ∀ X a, pull (𝟙 X) a = a
  comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) a, pull (f ≫ g) a = pull f (pull g a)
  chain : ∀ {X Y} (f : X ⟶ Y) a, d X (pull f a) = pull f (d Y a)

abbrev Δ := SimplexCategory
abbrev sp (c : Δ) := SimplexCategory.toTop.{u}.obj c

/-- A string of p simplex operators ending at a singular simplex of X,
indexed by the *source* of the string. -/
inductive Flag (X : TopCat.{u}) : ℕ → Δ → Type u where
  | start {c} (σ : sp c ⟶ X) : Flag X 0 c
  | add {p c e} (w : Flag X p c) (a : e ⟶ c) : Flag X (p+1) e

variable {X Y : TopCat.{u}} {p : ℕ} {c e : Δ}

def Flag.push (f : X ⟶ Y) : ∀ {p c}, Flag X p c → Flag Y p c
  | _, _, .start σ => .start (σ ≫ f)
  | _, _, .add w a => .add (w.push f) a

/-- All faces of the extended string except the one removing its source. -/
def Flag.drop : ∀ {p c e}, Flag X p c → (e ⟶ c) → Fin (p+1) → Flag X p e
  | _, _, _, .start σ, a, _ => .start (SimplexCategory.toTop.map a ≫ σ)
  | _, _, _, .add w b, a, i =>
    Fin.lastCases (.add w (a ≫ b)) (fun j => .add (w.drop b j) a) i

variable (T : System.{u,v} k)
abbrev Col (X : TopCat.{u}) (p : ℕ) := ∀ c, Flag X p c → T.V (sp c)
abbrev EndC (X : TopCat.{u}) := ∀ p, Col T X p

def Good (n : ℤ) (x : EndC T X) : Prop :=
  ∀ (p : ℕ) c w, x p c w ∈ T.gr (sp c) (n - p)

def res (f : X ⟶ Y) (x : EndC T Y) : EndC T X :=
  fun p c w => x p c (w.push f)

def horiz (x : Col T X p) : Col T X (p+1)
  | _, .add w a =>
    (∑ i : Fin (p+1), (-1 : k) ^ i.val • x _ (w.drop a i)) +
      (-1 : k) ^ (p+1) • T.pull (SimplexCategory.toTop.map a) (x _ w)

def D (n : ℤ) (x : EndC T X) : EndC T X
  | 0, c, w => T.d (sp c) (x 0 c w)
  | p+1, c, w => T.d (sp c) (x (p+1) c w) +
      (if Even (n - (p : ℤ)) then (1 : k) else -1) • horiz T (x p) c w

def ev (a : T.V X) : EndC T X
  | 0, _, .start σ => T.pull σ a
  | _+1, _, _ => 0

abbrev Gen := ∀ c : Δ, T.V (sp c)

def Represents (t : Gen T) (c : Δ) (a : T.V (sp c)) (r : k) : Prop :=
  ∃ z ∈ T.gr (sp c) (-1), a = r • t c + T.d (sp c) z

structure Dimension (t : Gen T) : Prop where
  degree : ∀ c, t c ∈ T.gr (sp c) 0
  closed : ∀ c, T.d (sp c) (t c) = 0
  constant : ∀ {c e} (a : e ⟶ c), T.pull (SimplexCategory.toTop.map a) (t c) = t e
  cohom : ∀ c a, a ∈ T.gr (sp c) 0 → T.d (sp c) a = 0 → ∃! r, Represents T t c a r
  exactAway : ∀ c (q : ℤ), q ≠ 0 → ∀ a ∈ T.gr (sp c) q, T.d (sp c) a = 0 →
    ∃ z ∈ T.gr (sp c) (q-1), T.d (sp c) z = a

/-- Single-functor cobar criterion. The last two conditions express surjectivity
and injectivity on cohomology. The preceding ones record that this concrete
total differential, reindexing and evaluation give a natural cochain map. -/
structure Descent : Prop where
  inc : ∀ {X} (n : ℤ) (x : EndC T X), Good T n x → Good T (n+1) (D T n x)
  sq : ∀ {X} (n : ℤ) (x : EndC T X), D T (n+1) (D T n x) = 0
  pull : ∀ {X Y} (f : X ⟶ Y) n x, res T f (D T n x) = D T n (res T f x)
  id_pull : ∀ X (x : EndC T X), res T (𝟙 X) x = x
  comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) x, res T (f ≫ g) x = res T f (res T g x)
  unit : ∀ X n (a : T.V X), a ∈ T.gr X n → Good T n (ev T a)
  chain : ∀ X n (a : T.V X), D T n (ev T a) = ev T (T.d X a)
  natural : ∀ {X Y} (f : X ⟶ Y) a, res T f (ev T a) = ev T (T.pull f a)
  onto : ∀ {X} n (x : EndC T X), Good T n x → D T n x = 0 →
    ∃ a ∈ T.gr X n, T.d X a = 0 ∧ ∃ y : EndC T X,
      Good T (n-1) y ∧ x = ev T a + D T (n-1) y
  inj : ∀ X n (a : T.V X), a ∈ T.gr X n → T.d X a = 0 →
    ∀ y : EndC T X, Good T (n-1) y → ev T a = D T (n-1) y →
    ∃ b ∈ T.gr X (n-1), a = T.d X b

variable (U : System.{u,v} k) (t : Gen T) (u : Gen U)

/-- In each simplex use the fiber product of the two good truncations
over the common degree-zero cohomology. -/
def Match (q : ℤ) (c : Δ) (a : T.V (sp c)) (b : U.V (sp c)) : Prop :=
  (0 < q → a = 0 ∧ b = 0) ∧
  (q = 0 → ∃ r, Represents T t c a r ∧ Represents U u c b r)

def Paired (n : ℤ) (x : EndC T X) (y : EndC U X) : Prop :=
  Good T n x ∧ Good U n y ∧
    ∀ (p : ℕ) c w, Match T U t u (n-p) c (x p c w) (y p c w)

/-- The indicated center of the span is a natural subcomplex of the product. -/
structure Bridge : Prop where
  zero : ∀ X n, Paired T U t u (X := X) n 0 0
  add : ∀ {X n} {x x' : EndC T X} {y y' : EndC U X},
    Paired T U t u n x y → Paired T U t u n x' y' → Paired T U t u n (x+x') (y+y')
  scale : ∀ {X n} (r : k) {x : EndC T X} {y : EndC U X},
    Paired T U t u n x y → Paired T U t u n (r • x) (r • y)
  inc : ∀ {X n} {x : EndC T X} {y : EndC U X}, Paired T U t u n x y →
    Paired T U t u (n+1) (D T n x) (D U n y)
  pull : ∀ {X Y n} (f : X ⟶ Y) {x : EndC T Y} {y : EndC U Y},
    Paired T U t u n x y → Paired T U t u n (res T f x) (res U f y)

/-- Quasi-isomorphism of the first projection, expressed as acyclicity
of its cone. Swap the theories for the other projection. -/
def ProjectionQI : Prop :=
  ∀ (X : TopCat.{u}) (n : ℤ) (a : EndC T X) (b : EndC U X) (x : EndC T X),
    Paired T U t u (n+1) a b → Good T n x → D T (n+1) a = 0 →
    D U (n+1) b = 0 → D T n x = a →
    ∃ y : EndC T X, ∃ z : EndC U X, ∃ w : EndC T X,
      Paired T U t u n y z ∧ Good T (n-1) w ∧
      D T n y = a ∧ D U n z = b ∧ y + D T (n-1) w = x

theorem main : ∀ (k : Type v) [CommRing k] (T U : System.{u,v} k)
    (t : Gen T) (u : Gen U), Dimension T t → Dimension U u → Descent T → Descent U →
    Bridge T U t u ∧ ProjectionQI T U t u ∧ ProjectionQI U T u t := by
  sorry

end OMA.S_mo_327461
end
