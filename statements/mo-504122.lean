import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Group

/-!
# Holonomy by horizontal segments in the simplicial realization
Source https://mathoverflow.net/questions/504122
Credit: @asternberg

Record the endpoints of horizontal arcs in each simplex times the
total space at that level. For a connection form this means the
arc is piecewise smooth and the form vanishes on the velocities.
The only fact about arcs used by the construction is invariance
of horizontality under the principal right action. We also allow
all changes of simplex representative, faces and degeneracies.

The relation below represents finite strings. At a chosen total
point p take the group elements h for which p and p h are related.
The bar model verifies that this construction on a flat bundle
associated to a representation recovers precisely its image.
-/
namespace OMA.S_mo_504122
noncomputable section
abbrev Ind (n : ℕ) := Fin (n+1)
abbrev Δ (n : ℕ) := ↥(stdSimplex ℝ (Ind n))
abbrev Sim (m n : ℕ) := Ind m →o Ind n

variable {G : Type} [Group G]
structure Bundle (G : Type) [Group G] where
  E : ℕ → Type
  right : ∀ {n}, E n → G → E n
  unit : ∀ {n} (x : E n), right x 1 = x
  mul : ∀ {n} (x : E n) g h, right (right x g) h = right x (g*h)
  pull : ∀ {m n}, Sim m n → E n → E m
  equiv : ∀ {m n} (θ : Sim m n) x g, pull θ (right x g) = right (pull θ x) g
  arc : ∀ {n}, Δ n → E n → Δ n → E n → Prop
  translate : ∀ {n} (t : Δ n) x u y, arc t x u y → ∀ g, arc t (right x g) u (right y g)

structure Pt (D : Bundle G) where
  n : ℕ
  t : Δ n
  x : D.E n

def shift {D : Bundle G} (p : Pt D) (g : G) : Pt D := ⟨p.n,p.t,D.right p.x g⟩

inductive Route (D : Bundle G) : Pt D → Pt D → Prop
  | stay (p) : Route D p p
  | along {n} (s t : Δ n) (x y : D.E n) (h : D.arc s x t y) :
      Route D ⟨n,s,x⟩ ⟨n,t,y⟩
  | glue {m n} (θ : Sim m n) (s : Δ m) (x : D.E n) :
      Route D ⟨n,stdSimplex.map θ s,x⟩ ⟨m,s,D.pull θ x⟩
  | rev {p q} : Route D p q → Route D q p
  | join {p q r} : Route D p q → Route D q r → Route D p r

def hol {D : Bundle G} (p : Pt D) : Set G := {g | Route D p (shift p g)}

variable {Γ : Type} [Group Γ]
abbrev Word (Γ : Type) [Group Γ] (n : ℕ) := {w : Ind n → Γ // w 0 = 1}
def restrictWord {m n : ℕ} (θ : Sim m n) (w : Word Γ n) : Word Γ m :=
  ⟨fun i => (w.val (θ 0))⁻¹ * w.val (θ i),by simp⟩

def bar (ρ : Γ →* G) : Bundle G where
  E := fun n => Word Γ n × G
  right := fun x a => (x.1,x.2 * a)
  unit := fun x => by simp
  mul := fun x a b => by simp [mul_assoc]
  pull := fun θ x => (restrictWord θ x.1,(ρ (x.1.val (θ 0)))⁻¹ * x.2)
  equiv := fun θ x g => by simp [mul_assoc]
  arc := fun _ x _ y => x = y
  translate := fun _ x _ y h g => by rw [h]

def tip (ρ : Γ →* G) : Pt (bar ρ) :=
  ⟨0,⟨fun _ => 1,by simp [stdSimplex,Ind]⟩,(⟨fun _ => 1,rfl⟩,1)⟩

theorem main : ∀ (G : Type) [Group G],
    (∀ (D : Bundle G) (p : Pt D),
      (∃ S : Subgroup G, (S:Set G) = hol p) ∧
      (∀ q, Route D p q → hol p = hol q) ∧
      (∀ g h, h ∈ hol (shift p g) ↔ g*h*g⁻¹ ∈ hol p) ∧
      (∀ (h : G), h ∈ hol p ↔
        ∀ (f : Pt D → Prop), (∀ n (s t : Δ n) x y, D.arc s x t y → (f ⟨n,s,x⟩ ↔ f ⟨n,t,y⟩)) →
        (∀ m n (θ : Sim m n) s x, f ⟨n,stdSimplex.map θ s,x⟩ ↔ f ⟨m,s,D.pull θ x⟩) →
        (f p ↔ f (shift p h)))) ∧
    ∀ (Γ : Type) [Group Γ] (ρ : Γ →* G), hol (tip ρ) = (ρ.range:Set G) := by
  sorry
end
end OMA.S_mo_504122
