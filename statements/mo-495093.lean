import Mathlib

namespace OMA.S_mo_495093

/-!
# Nerve of a Lie groupoid: simplicial face and degeneracy identities

Source: https://mathoverflow.net/q/495093 (question body discusses differential stacks over
manifolds with corners and compares the geometric realization of the Lie groupoid nerve
X x_X X => X with the simplicial groupoid X(Delta^bullet)).

Formalized here for any groupoid G = (X, M) (objects X, arrows M, source src, target tgt, unit id,
composition comp, inverse inv):
(1) nerve levels N0 = X, N1 = M, N2 = {(g, h) | tgt g = src h}, N3 = {(f, g, h) | tgt f = src g
    and tgt g = src h} with exact face maps d0, d1, d2 : N2 -> N1, d0, d1, d2, d3 : N3 -> N2, and
    degeneracy maps s0 : N0 -> N1, s0, s1 : N1 -> N2;
(2) exact simplicial identities in degree 1: src(s0 x) = x, tgt(s0 x) = x,
    d0(s0 g) = g, d1(s0 g) = g, d1(s1 g) = g, d2(s1 g) = g, and d0(s1 g) = s0(tgt g),
    d2(s0 g) = s0(src g);
(3) exact simplicial identities in degree 2 (from associativity of groupoid composition!):
    for every composable triple (f, g, h) in N3:
    d0 (d1 t) = d0 (d0 t), d0 (d2 t) = d1 (d0 t), d0 (d3 t) = d2 (d0 t),
    d1 (d2 t) = d1 (d1 t), d1 (d3 t) = d2 (d1 t), d2 (d3 t) = d2 (d2 t);
(4) exact groupoid invertibility on nerve 2-simplices: d1(g, inv g) = s0(src g) and
    d1(inv g, g) = s0(tgt g)!

Not formalized: smooth stacks over manifolds with corners or weak homotopy equivalence
|X(Delta^bullet)| ~ |X x_X X => X|.

Credit: @yhay81
-/

universe u v

structure GroupoidData (X : Type u) (M : Type v) where
  src : M → X
  tgt : M → X
  id : X → M
  comp : M → M → M
  inv : M → M
  src_id : ∀ x, src (id x) = x
  tgt_id : ∀ x, tgt (id x) = x
  src_comp : ∀ g h, tgt g = src h → src (comp g h) = src g
  tgt_comp : ∀ g h, tgt g = src h → tgt (comp g h) = tgt h
  id_comp : ∀ g, comp (id (src g)) g = g
  comp_id : ∀ g, comp g (id (tgt g)) = g
  comp_assoc : ∀ f g h, tgt f = src g → tgt g = src h → comp (comp f g) h = comp f (comp g h)
  src_inv : ∀ g, src (inv g) = tgt g
  tgt_inv : ∀ g, tgt (inv g) = src g
  comp_inv : ∀ g, comp g (inv g) = id (src g)
  inv_comp : ∀ g, comp (inv g) g = id (tgt g)

abbrev Nerve2 {X : Type u} {M : Type v} (G : GroupoidData X M) :=
  { p : M × M // G.tgt p.1 = G.src p.2 }

abbrev Nerve3 {X : Type u} {M : Type v} (G : GroupoidData X M) :=
  { t : M × M × M // G.tgt t.1 = G.src t.2.1 ∧ G.tgt t.2.1 = G.src t.2.2 }

def d2_0 {X : Type u} {M : Type v} (G : GroupoidData X M) (p : Nerve2 G) : M := p.val.2
def d2_1 {X : Type u} {M : Type v} (G : GroupoidData X M) (p : Nerve2 G) : M := G.comp p.val.1 p.val.2
def d2_2 {X : Type u} {M : Type v} (G : GroupoidData X M) (p : Nerve2 G) : M := p.val.1

def s1_0 {X : Type u} {M : Type v} (G : GroupoidData X M) (g : M) : Nerve2 G :=
  ⟨(G.id (G.src g), g), G.tgt_id (G.src g)⟩
def s1_1 {X : Type u} {M : Type v} (G : GroupoidData X M) (g : M) : Nerve2 G :=
  ⟨(g, G.id (G.tgt g)), (G.src_id (G.tgt g)).symm⟩

def d3_0 {X : Type u} {M : Type v} (G : GroupoidData X M) (t : Nerve3 G) : Nerve2 G :=
  ⟨(t.val.2.1, t.val.2.2), t.property.2⟩
def d3_1 {X : Type u} {M : Type v} (G : GroupoidData X M) (t : Nerve3 G) : Nerve2 G :=
  ⟨(G.comp t.val.1 t.val.2.1, t.val.2.2), (G.tgt_comp t.val.1 t.val.2.1 t.property.1).trans t.property.2⟩
def d3_2 {X : Type u} {M : Type v} (G : GroupoidData X M) (t : Nerve3 G) : Nerve2 G :=
  ⟨(t.val.1, G.comp t.val.2.1 t.val.2.2), t.property.1.trans (G.src_comp t.val.2.1 t.val.2.2 t.property.2).symm⟩
def d3_3 {X : Type u} {M : Type v} (G : GroupoidData X M) (t : Nerve3 G) : Nerve2 G :=
  ⟨(t.val.1, t.val.2.1), t.property.1⟩

theorem main : ∀ (X : Type u) (M : Type v) (G : GroupoidData X M), (∀ g : M, d2_0 G (s1_0 G g) = g ∧ d2_1 G (s1_0 G g) = g ∧ d2_2 G (s1_0 G g) = G.id (G.src g) ∧ d2_0 G (s1_1 G g) = G.id (G.tgt g) ∧ d2_1 G (s1_1 G g) = g ∧ d2_2 G (s1_1 G g) = g) ∧ (∀ t : Nerve3 G, d2_0 G (d3_1 G t) = d2_0 G (d3_0 G t) ∧ d2_0 G (d3_2 G t) = d2_1 G (d3_0 G t) ∧ d2_0 G (d3_3 G t) = d2_2 G (d3_0 G t) ∧ d2_1 G (d3_2 G t) = d2_1 G (d3_1 G t) ∧ d2_1 G (d3_3 G t) = d2_2 G (d3_1 G t) ∧ d2_2 G (d3_3 G t) = d2_2 G (d3_2 G t)) ∧ (∀ g : M, d2_1 G ⟨(g, G.inv g), (G.src_inv g).symm⟩ = G.id (G.src g) ∧ d2_1 G ⟨(G.inv g, g), G.tgt_inv g⟩ = G.id (G.tgt g)) := by sorry

end OMA.S_mo_495093
