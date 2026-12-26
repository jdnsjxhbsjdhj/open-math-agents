import Mathlib

/-!
# Explicit Kan complexes for spheres with simplices given by tuples of reduced words

Source: https://mathoverflow.net/questions/510132

The question observes that the circle has a simple Kan model, the bar construction of the
integers, whose simplices of dimension m are tuples of m integers with nothing left to cancel, and
asks for similarly simple Kan complexes representing the higher spheres.

Construction. sph n is the simplicial group whose group in dimension m is free on the monotone
surjections from [m] to [n], that is on the simplices of Delta^n modulo its boundary other than the
base point; a generator which stops being surjective is sent to 1. This is the free group
construction of Milnor on the n sphere. dB G is the diagonal of the levelwise bar construction of a
simplicial group G: a simplex of dimension m is a family c i j of elements of G_m, for vertices i
and j, with c i j * c j k = c i k, equivalently the tuple of the m elements c i (i + 1).

Proved scope.
(1) The simplicial set underlying any simplicial group is a Kan complex (theorem of Moore).
(2) dB G is a Kan complex for every simplicial group G, and its simplices of dimension m are
exactly the tuples of m elements of G_m.
(3) In particular dB (sph n) is a Kan complex. Its simplices of dimension m are tuples of m
reduced words in finitely many letters, there are countably many of them, and only one when m is
less than n.
(4) For n = 0 horns of dimension at least two have at most one filler (the bar construction of the
integers).
(5) Obstruction. If in some simplicial set all horns of dimension greater than m have at most one
filler, then every simplex of dimension greater than m whose faces are those of a degenerate
simplex at a vertex is this degenerate simplex. So such a rigid model carries no homotopy above
dimension m and the feature (4) of the circle cannot persist for higher spheres.

Caveats. That dB (sph n) has the homotopy type of the sphere of dimension n + 1 is the classical
theorem of Milnor together with the classifying space property of the bar construction; it is
quoted, not formalized. Cubical models are not treated.
-/

namespace OMA.S_mo_510132

open CategoryTheory Opposite Simplicial

/-- The map of vertices underlying a simplicial operator. -/
abbrev vx {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (i : Fin (b.unop.len + 1)) :
    Fin (a.unop.len + 1) := f.unop.toOrderHom i

/-- The diagonal of the levelwise bar construction of a simplicial group. -/
def dB (G : SimplicialObject GrpCat.{0}) : SSet.{0} where
  obj m := {c : Fin (m.unop.len + 1) → Fin (m.unop.len + 1) → G.obj m //
    ∀ i j k, c i j * c j k = c i k}
  map f := ↾fun c => ⟨fun i j => (G.map f).hom (c.1 (vx f i) (vx f j)), fun i j k => by
    rw [← map_mul, c.2]⟩
  map_id a := by
    ext c i j
    change (G.map (𝟙 a)).hom (c.1 i j) = c.1 i j
    rw [G.map_id]; rfl
  map_comp f g := by
    ext c i j
    change (G.map (f ≫ g)).hom _ = (G.map g).hom ((G.map f).hom _)
    rw [G.map_comp]; rfl

/-- Monotone surjections from [m] to [n]. -/
abbrev Sj (m : SimplexCategoryᵒᵖ) (n : ℕ) :=
  {a : Fin (m.unop.len + 1) →o Fin (n + 1) // Function.Surjective a}

open Classical in
/-- Restriction of a generator along a simplicial operator. -/
noncomputable def res (n : ℕ) {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (s : Sj a n) :
    FreeGroup (Sj b n) :=
  if h : Function.Surjective (s.1.comp f.unop.toOrderHom) then
    FreeGroup.of ⟨s.1.comp f.unop.toOrderHom, h⟩ else 1

/-- The free simplicial group on the sphere of dimension n modulo its base point. -/
noncomputable def sph (n : ℕ) : SimplicialObject GrpCat.{0} where
  obj m := GrpCat.of (FreeGroup (Sj m n))
  map f := GrpCat.ofHom (FreeGroup.lift (res n f))
  map_id a := by
    apply GrpCat.hom_ext
    apply FreeGroup.ext_hom
    intro s
    change FreeGroup.lift (res n (𝟙 a)) (FreeGroup.of s) = FreeGroup.of s
    rw [FreeGroup.lift_apply_of]
    exact dif_pos s.2
  map_comp {a b c} f g := by
    apply GrpCat.hom_ext
    apply FreeGroup.ext_hom
    intro s
    change FreeGroup.lift (res n (f ≫ g)) (FreeGroup.of s) =
      FreeGroup.lift (res n g) (FreeGroup.lift (res n f) (FreeGroup.of s))
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    by_cases h : Function.Surjective (s.1.comp f.unop.toOrderHom)
    · have e : res n f s = FreeGroup.of ⟨s.1.comp f.unop.toOrderHom, h⟩ := dif_pos h
      rw [e, FreeGroup.lift_apply_of]
      rfl
    · have e : res n f s = 1 := dif_neg h
      rw [e, map_one]
      refine dif_neg (fun h' => h ?_)
      intro y
      obtain ⟨x, hx⟩ := h' y
      exact ⟨g.unop.toOrderHom x, hx⟩

/-- The degenerate simplex of dimension n at a vertex. -/
def pt (X : SSet.{0}) (v : X _⦋0⦌) (n : ℕ) : X _⦋n⦌ :=
  X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v

/-- Horns of dimension n + 1 have at most one filler. -/
def UniqueFill (X : SSet.{0}) (n : ℕ) : Prop :=
  ∀ (k : Fin (n + 2)) (s t : X _⦋n + 1⦌), (∀ j, j ≠ k → X.δ j s = X.δ j t) → s = t

theorem main :
    (∀ G : SimplicialObject GrpCat.{0}, SSet.KanComplex (G ⋙ forget GrpCat)) ∧
    (∀ G : SimplicialObject GrpCat.{0}, SSet.KanComplex (dB G) ∧
      ∀ m : ℕ, Function.Bijective (fun (c : (dB G) _⦋m⦌) (i : Fin m) =>
        (c.1 i.castSucc i.succ : G _⦋m⦌))) ∧
    (∀ n : ℕ, SSet.KanComplex (dB (sph n)) ∧
      ∀ m : ℕ, Finite (Sj (op ⦋m⦌) n) ∧ Countable ((dB (sph n)) _⦋m⦌) ∧
        (m < n → Subsingleton ((dB (sph n)) _⦋m⦌))) ∧
    (∀ n : ℕ, 1 ≤ n → UniqueFill (dB (sph 0)) n) ∧
    (∀ (X : SSet.{0}) (m : ℕ), (∀ n, m ≤ n → UniqueFill X n) →
      ∀ n, m ≤ n → ∀ (v : X _⦋0⦌) (s : X _⦋n + 1⦌),
        (∀ j, X.δ j s = pt X v n) → s = pt X v (n + 1)) := by
  sorry

end OMA.S_mo_510132
