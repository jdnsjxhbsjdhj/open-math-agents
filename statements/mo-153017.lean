import Mathlib

/-!
# What the two push-forwards in the convolution of DQ-modules are

Source: https://mathoverflow.net/questions/153017

The post asks what the operations p13_* and p13_! are, for sheaves of modules on
X1 x X2 x X3 and the projection p13 to X1 x X3: the ordinary push-forward and push-forward
with proper supports, or something special to modules over algebroids. The statement is the
underived answer, for any continuous map f : X -> Y (here p13) and any sheaf F of R-modules
(R any commutative ring, for instance Z[h] or C[[h]]).

The sections of f_* F on an open V are F(f^-1 V). The sections of f_! F on V are the
sections s in F(f^-1 V) whose support, the set of points with nonzero germ, is proper over V
under f. main states

1. f_! F (V) is an R-submodule of f_* F (V);
2. it is stable under restriction to smaller opens, and a section of f_* F over a union of
   opens which lies in f_! F on each of them lies in f_! F: f_! F is a subsheaf of f_* F;
3. it is functorial in F;
4. any operation which does not increase supports preserves f_! F. In particular if a sheaf of
   rings on Y acts on f_* F through its inverse image acting on F, then f_! F is a submodule;
   this is why the same definition makes sense for modules over f^-1 of an algebra or, locally,
   of an algebroid;
5. if f is proper then f_! F = f_* F, so the two convolutions agree at this level when p13 is
   proper, in particular when X2 is compact;
6. over a point f_! F is the module of global sections with compact support.

Scope: the derived functors Rf_* and Rf_! are the right derived functors of these two functors;
derived categories, the stack-theoretic gluing for algebroids and the completed tensor product
of the convolution are not formalized. The projection and X2 compact are covered by an explicit
clause for a product of two spaces.
-/

open CategoryTheory TopologicalSpace Opposite

namespace OMA.S_mo_153017

variable {R : Type} [CommRing R] {X Y : TopCat.{0}}

/-- The support of a section, as a set of points of its domain. -/
def secSupp (F : TopCat.Presheaf (ModuleCat.{0} R) X) (U : Opens X) (s : F.obj (op U)) : Set U :=
  {x | F.germ U x.1 x.2 s ≠ 0}

/-- The sections of f_! F on V, inside the sections F(f^-1 V) of f_* F: the support is proper
over V. -/
def shriek (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) (V : Opens Y) :
    Set (F.obj (op ((Opens.map f).obj V))) :=
  {s | IsProperMap fun x : secSupp F ((Opens.map f).obj V) s =>
    (⟨f x.1.1, x.1.2⟩ : V)}

/-- Restriction of sections of f_* F. -/
def res (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) {V W : Opens Y} (h : W ≤ V)
    (s : F.obj (op ((Opens.map f).obj V))) : F.obj (op ((Opens.map f).obj W)) :=
  F.map ((Opens.map f).map (homOfLE h)).op s

theorem main : ∀ (R : Type) [CommRing R] (X Y : TopCat.{0}) (f : X ⟶ Y)
    (F : TopCat.Sheaf (ModuleCat.{0} R) X),
    (∀ V : Opens Y, ∃ N : Submodule R (F.1.obj (op ((Opens.map f).obj V))),
      (N : Set _) = shriek f F.1 V) ∧
    ((∀ (V W : Opens Y) (h : W ≤ V), ∀ s ∈ shriek f F.1 V, res f F.1 h s ∈ shriek f F.1 W) ∧
      (∀ (I : Type) (W : I → Opens Y) (t : ∀ i, F.1.obj (op ((Opens.map f).obj (W i)))),
        (∀ i, t i ∈ shriek f F.1 (W i)) →
        (∀ i j, res f F.1 (inf_le_left : W i ⊓ W j ≤ W i) (t i) =
          res f F.1 (inf_le_right : W i ⊓ W j ≤ W j) (t j)) →
        ∃! s : F.1.obj (op ((Opens.map f).obj (iSup W))),
          s ∈ shriek f F.1 (iSup W) ∧ ∀ i, res f F.1 (le_iSup W i) s = t i)) ∧
    (∀ (G : TopCat.Sheaf (ModuleCat.{0} R) X) (φ : F.1 ⟶ G.1) (V : Opens Y),
      ∀ s ∈ shriek f F.1 V, φ.app _ s ∈ shriek f G.1 V) ∧
    (∀ (V : Opens Y) (s t : F.1.obj (op ((Opens.map f).obj V))), s ∈ shriek f F.1 V →
      secSupp F.1 _ t ⊆ secSupp F.1 _ s → t ∈ shriek f F.1 V) ∧
    (IsProperMap f → ∀ V : Opens Y, shriek f F.1 V = Set.univ) ∧
    (∀ (_ : Unique Y) (s : F.1.obj (op ((Opens.map f).obj ⊤))),
      s ∈ shriek f F.1 ⊤ ↔ IsCompact {x : X | TopCat.Presheaf.germ F.1 ((Opens.map f).obj ⊤) x trivial s ≠ 0}) ∧
    (∀ (B K : Type) [TopologicalSpace B] [TopologicalSpace K] [CompactSpace K]
      (G : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of (B × K))) (V : Opens (TopCat.of B)),
      shriek (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ : TopCat.of (B × K) ⟶ TopCat.of B) G.1 V =
        Set.univ) := by
  sorry

end OMA.S_mo_153017
