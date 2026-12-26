import Mathlib

namespace OMA.S_mo_439222

abbrev Pt (N : ℕ) := Fin N → ℝ

/-- Coordinates in a rigidly moved orthonormal frame. The disk occupies the first n axes. -/
structure Cylinder (N : ℕ) where
  n : ℕ
  dim : n ≤ N
  coord : Pt N ≃ Pt N
  rigid : ∀ x y, ∑ i, (coord x i - coord y i)^2 = ∑ i, (x i - y i)^2

variable {N : ℕ}

def Cylinder.rad (c : Cylinder N) (x : Pt N) : ℝ :=
  ∑ i : Fin N, if i.val < c.n then (c.coord x i)^2 else 0

def Cylinder.body (c : Cylinder N) : Set (Pt N) :=
  {x | c.rad x ≤ 1 ∧ ∀ i : Fin N, c.n ≤ i.val → |c.coord x i| ≤ 1}

/-- Closed hemispherical cells. On the unit sphere the first i coordinates
vanish and the next has the indicated weak sign. For product cells it
suffices to generate the interval endpoints separately. -/
def Cylinder.cut (c : Cylinder N) (S : Set (Pt N)) : Prop :=
  ∃ i : Fin N, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ((i.val < c.n ∧ S = {x | c.rad x = 1 ∧ (∀ j < i, c.coord x j = 0) ∧
      0 ≤ s * c.coord x i}) ∨
     (c.n ≤ i.val ∧ S = {x | c.coord x i = s}))

structure Wall (N : ℕ) where
  a : Pt N
  nz : a ≠ 0
  b : ℝ

def Wall.eval (w : Wall N) (x : Pt N) : ℝ := ∑ i, w.a i * x i

structure Data (N : ℕ) where
  cylinders : Set (Cylinder N)
  walls : Set (Wall N)
  finiteC : cylinders.Finite
  finiteW : walls.Finite

def body (d : Data N) : Set (Pt N) :=
  {x | (∀ c ∈ d.cylinders, x ∈ c.body) ∧ (∀ w ∈ d.walls, w.eval x ≤ w.b)}

def bounded (d : Data N) := ∀ x ∈ body d, ∀ i, |x i| ≤ 1

def cut (d : Data N) (S : Set (Pt N)) : Prop :=
  (∃ c ∈ d.cylinders, c.cut S) ∨ (∃ w ∈ d.walls, S = {x | w.eval x = w.b})

/-- Proper part of the inclusion poset. Adjoining universal bottom and
top just cones the order complex. Intersections are taken as sets,
without subdividing disconnected intersections into components. -/
def face (d : Data N) (F : Set (Pt N)) : Prop :=
  F.Nonempty ∧ F ≠ body d ∧ ∃ T : Set (Set (Pt N)), (∀ S ∈ T, cut d S) ∧
    F = {x | x ∈ body d ∧ ∀ S ∈ T, x ∈ S}

abbrev ChainSet (N : ℕ) := Set (Set (Pt N))

/-- The open part excludes all proper subfaces in the same poset. -/
def core (d : Data N) (F : Set (Pt N)) :=
  {x | x ∈ F ∧ ∀ G, face d G → G ⊆ F → x ∈ G → G = F}

def flag (P : Set (Pt N) → Prop) (C : ChainSet N) : Prop :=
  (∀ F ∈ C, P F) ∧ ∀ F ∈ C, ∀ G ∈ C, F ⊆ G ∨ G ⊆ F

def maximalFlag (P : Set (Pt N) → Prop) (C : ChainSet N) : Prop :=
  flag P C ∧ ∀ D, flag P D → C ⊆ D → D ⊆ C

/-- Björner–Wachs shelling criterion on the order complex, allowing
even nonpure shellings. Every flag extends to a listed maximal flag. -/
def shell (P : Set (Pt N) → Prop) (k : ℕ) (L : Fin k → ChainSet N) : Prop :=
  Function.Injective L ∧ (∀ i, maximalFlag P (L i)) ∧
  (∀ C, flag P C → ∃ i, C ⊆ L i) ∧
  ∀ i j, i < j → ∃ r, r < j ∧ ∃ F ∈ L j, F ∉ L i ∧ L j \ L r = {F}

def shellable (P : Set (Pt N) → Prop) := ∃ k L, shell P k L

def facet (P : Set (Pt N) → Prop) (F : Set (Pt N)) :=
  P F ∧ ∀ G, P G → F ⊆ G → G ⊆ F

/-- Visibility from a point means an unobstructed open segment. -/
def visible (X : Set (Pt N)) (p x : Pt N) :=
  ∀ t : ℝ, 0 < t → t < 1 → (1-t) • p + t • x ∉ X

/-- Projective line sweep with parameter u = -1/t. Travel out on the
positive ray, then return from negative infinity. Mark a facet when
some point becomes visible on the way out or ceases to be visible
on the way back. For flat facets this is the usual supporting-plane order. -/
def marked (X : Set (Pt N)) (p v : Pt N) (F : Set (Pt N)) (u : ℝ) :=
  (u < 0 ∧ ∃ x ∈ F, visible X (p + (-1/u) • v) x) ∨
  (0 < u ∧ ∃ x ∈ F, ¬ visible X (p + (-1/u) • v) x)

/-- A strict time gap. Attainment at a common threshold does not break ties. -/
def before (d : Data N) (p v : Pt N) (F G : Set (Pt N)) :=
  ∃ u w : ℝ, u < w ∧ marked (body d) p v (core d F) u ∧
    ∀ z ≤ w, ¬ marked (body d) p v (core d G) z

/-- Allow all directions and tie resolutions, even interleaving flags of tied facets. -/
def sweep (d : Data N) (p v : Pt N) : Prop :=
  ∃ k L, shell (face d) k L ∧
    ∀ F G, facet (face d) F → facet (face d) G → before d p v F G →
    ∀ i j, F ∈ L i → G ∈ L j → i < j

/-- Both questions use literal intersections of closed strata and
dividing planes, without splitting disconnected intersections.
The CW assertion in the question is not an extra hypothesis. -/
theorem main :
    (∃ (N : ℕ) (d : Data N), bounded d ∧ ¬ shellable (face d)) ∧
    (∃ (N : ℕ) (d : Data N), bounded d ∧ (interior (body d)).Nonempty ∧
      (∀ F, facet (face d) F → (core d F).Nonempty) ∧
      shellable (face d) ∧ ∀ p ∈ interior (body d), ∀ v, v ≠ 0 → ¬ sweep d p v) := by sorry

end OMA.S_mo_439222
