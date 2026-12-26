import Mathlib

/-!
# One placement of the function spaces in the ultrafunction construction

Mikhail Katz, MathOverflow 301455, questions on pp. 6922–6925
https://mathoverflow.net/questions/301455/embedding-standard-function-spaces-into-superstructure
Benci and Luperi Baglini, arXiv:1602.01593, §§2–3, Example 11 and Definitions 13, 15, 16.
Credit: @mk1over137-source

X is the domain, f lists the actual functions of V and j sends them to
their L² classes. Density of V in L² separates the functionals given by
integration against V. The topology on V may be finer than the induced
one. We test explicitly whether passing to classes is faithful.

Use a typed superstructure. The ground data are points paired with scalars
and tagged scalars, already bounded rank for a Euclidean domain. Members
of successive power sets carry their rank. A function graph is at rank
one and a graph of a functional at rank two. The indices are all finite
subsets of the union. Germs at a fine ultrafilter are the ultrapowers.
-/

noncomputable section
open MeasureTheory Filter

namespace OMA.S_mo_301455

def layer (X : Type) : ℕ → Type
  | 0 => (X × ℝ) ⊕ ℝ
  | n + 1 => Set (layer X n)

abbrev UniverseOf (X : Type) := Σ n, layer X n

def graph {X : Type} (g : X → ℝ) : Set ((X × ℝ) ⊕ ℝ) :=
  Set.range (fun x => Sum.inl (x, g x))

def pointCode {X : Type} (g : X → ℝ) : UniverseOf X :=
  ⟨1, graph g⟩

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

def dualGraph (f : V →ₗ[ℝ] (X → ℝ)) (T : V →L[ℝ] ℝ) : UniverseOf X :=
  ⟨2, Set.range (fun v => (insert (Sum.inr (T v)) (graph (f v)) : Set ((X × ℝ) ⊕ ℝ)))⟩

def pairing (j : V →L[ℝ] Lp ℝ 2 μ) (h : Lp ℝ 2 μ) : V →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) h).comp j

def classCode (s : (X →ₘ[μ] ℝ) →ₗ[ℝ] (X → ℝ)) (a : X →ₘ[μ] ℝ) : UniverseOf X :=
  pointCode (s a)

def hilbertCode (s : (X →ₘ[μ] ℝ) →ₗ[ℝ] (X → ℝ)) (h : Lp ℝ 2 μ) : UniverseOf X :=
  classCode s h.val

def starSet {I A : Type} (U : Filter I) (B : Set A) : Set (Germ U A) :=
  {x | ∃ a : I → A, (a : Germ U A) = x ∧ ∀ᶠ i in U, a i ∈ B}

def inside {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Filter I) (W : I → Submodule ℝ H) (x : Germ U H) : Prop :=
  ∃ a : I → H, (a : Germ U H) = x ∧ ∀ᶠ i in U, a i ∈ W i

def stage {S V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : V → S) (j : V → H) (l : Finset S) : Submodule ℝ H :=
  Submodule.span ℝ (j '' {v | e v ∈ l})

/-- The finite spans use the original V codes. The last equivalence
characterizes the projection by internal pairings, including uniqueness. -/
def canonical {S E H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : E → S) (j : E → H) (U : Filter (Finset S)) : Prop :=
  (∀ l, FiniteDimensional ℝ (stage e j l)) ∧
  (∀ h, inside U (stage e j) (Germ.const h) ↔ h ∈ Set.range j) ∧
  (∀ x, inside U (stage e j) x → x ∈ Set.range (Germ.map j)) ∧
  ∃ P : Germ U H →ₗ[ℝ] Germ U H, ∀ x y, P x = y ↔
    inside U (stage e j) y ∧ ∀ z, inside U (stage e j) z →
      Germ.map₂ (inner ℝ) y z = Germ.map₂ (inner ℝ) x z

/-- Interpret a net of chosen representatives as an internal function. -/
def evalStar {I : Type} (U : Filter I) (s : (X →ₘ[μ] ℝ) →ₗ[ℝ] (X → ℝ))
    (x : Germ U (Lp ℝ 2 μ)) : Germ U X → Germ U ℝ :=
  Germ.map₂ (fun (h : Lp ℝ 2 μ) u => s h.val u) x

variable [TopologicalSpace X]

def localClasses (μ : Measure X) : Set (X →ₘ[μ] ℝ) :=
  {a | LocallyIntegrable (a : X → ℝ) μ}

theorem main :
    ∀ (f : V →ₗ[ℝ] (X → ℝ)) (j : V →L[ℝ] Lp ℝ 2 μ),
    Function.Injective f → DenseRange j →
    (∀ v, f v =ᵐ[μ] (j v : X → ℝ)) →
    (Function.Injective j ↔
    ∃ (s : (X →ₘ[μ] ℝ) →ₗ[ℝ] (X → ℝ)) (d : (V →L[ℝ] ℝ) → UniverseOf X),
      (∀ a, s a =ᵐ[μ] (a : X → ℝ)) ∧
      (∀ v, s (j v).val = f v) ∧
      Function.Injective (classCode s) ∧
      Function.Injective (hilbertCode s) ∧
      Function.Injective d ∧
      (∀ v, hilbertCode s (j v) = pointCode (f v)) ∧
      (∀ h, d (pairing j h) = hilbertCode s h) ∧
      (∀ T, T ∉ Set.range (pairing j) → d T = dualGraph f T) ∧
      (∀ h, hilbertCode s h ∈ classCode s '' localClasses μ ↔
        LocallyIntegrable (h : X → ℝ) μ) ∧
      (∃ U : Ultrafilter (Finset (UniverseOf X)), U.toFilter ≤ atTop) ∧
      ∀ U : Ultrafilter (Finset (UniverseOf X)), U.toFilter ≤ atTop →
        Function.Injective (Germ.map (l := U.toFilter) (hilbertCode s)) ∧
        Function.Injective (Germ.map (l := U.toFilter) d) ∧
        Function.Injective (evalStar U.toFilter s) ∧
        (∀ a : Germ U.toFilter V, evalStar U.toFilter s (Germ.map j a) = Germ.map₂ f a) ∧
        (∀ x : Germ U.toFilter (Lp ℝ 2 μ),
          Germ.map d (Germ.map (pairing j) x) = Germ.map (hilbertCode s) x) ∧
        starSet U.toFilter (classCode s '' localClasses μ ∩ Set.range (hilbertCode s)) =
          starSet U.toFilter (classCode s '' localClasses μ) ∩ starSet U.toFilter (Set.range (hilbertCode s)) ∧
        canonical (fun v => pointCode (f v)) j U.toFilter) := by
  sorry

end OMA.S_mo_301455
