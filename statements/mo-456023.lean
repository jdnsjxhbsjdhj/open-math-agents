import Mathlib

/-!
# Analytic maps from algebraic simplices: the homology is topological, not motivic

Source: https://mathoverflow.net/questions/456023

The post takes algebraic simplices (Delta^n is the affine space C^n) and replaces algebraic maps into the group completion of Sym^oo(X) by analytic maps, and asks what the homology is.

For a smooth projective curve X the group completion of Sym^oo(X) is, up to projective space bundles, Z x Jac(X), and in general it maps to Z x Alb(X). The theorem computes the
construction for the target T = V/L, V a complex normed space, L a discrete subgroup (so for every complex torus, in particular a Jacobian, an Albanese variety,
an elliptic curve). The maps into T form a simplicial abelian group, and its complex in degrees 2, 1, 0 is written out in the coordinates
t -> (1 - t, t) of Delta^1 and (x, y) -> (1 - x - y, x, y) of Delta^2.

1. Analytic maps: H_0 = 0 and H_1 = L. This is the homotopy of the topological space T (pi_0 = 0, pi_1 = L), and the isomorphism is the classical period map: it sends a cycle z to
F(1) - F(0) for a continuous lift F of z.

2. Algebraic maps: a morphism from the affine line to a projective variety extends to the projective line, so it has a limit at infinity. An analytic map C -> T with a limit at infinity is
constant. So for algebraic maps H_0 is the whole group T and H_1 = 0, as in Suslin homology, where T is the kernel of the map H_0 -> Z x 0 for a curve.

3. Zero cycles on X = T: the differences f(1) - f(0) with f an analytic map from Delta^1 to T generate all cycles of degree 0. So the analytic version of H_0(X) is Z = H_0(X(C), Z), and not
the Chow group of zero cycles.
-/

open Filter Topology

noncomputable section

namespace OMA.S_mo_456023

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The group of analytic maps from E to V/L: they lift locally to holomorphic maps to V. -/
def An (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (L : AddSubgroup V) : AddSubgroup (E → V ⧸ L) where
  carrier := {f | ∀ x, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ F : E → V, DifferentiableOn ℂ F U ∧ ∀ y ∈ U, f y = (F y : V ⧸ L)}
  zero_mem' _ := ⟨Set.univ, isOpen_univ, trivial, 0, differentiableOn_const 0, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg x
    obtain ⟨U, hU, hxU, F, hF, h1⟩ := hf x
    obtain ⟨W, hW, hxW, G, hG, h2⟩ := hg x
    exact ⟨U ∩ W, hU.inter hW, ⟨hxU, hxW⟩, F + G, (hF.mono Set.inter_subset_left).add (hG.mono Set.inter_subset_right),
      fun y hy => by simp [h1 y hy.1, h2 y hy.2]⟩
  neg_mem' := by
    intro f hf x
    obtain ⟨U, hU, hxU, F, hF, h1⟩ := hf x
    exact ⟨U, hU, hxU, -F, hF.neg, fun y hy => by simp [h1 y hy]⟩

/-- The boundary from degree 1 to degree 0. -/
def d1 (L : AddSubgroup V) : (ℂ → V ⧸ L) →+ V ⧸ L where
  toFun f := f 1 - f 0
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply]; abel

/-- The boundary from degree 2 to degree 1. -/
def d2 (L : AddSubgroup V) : (ℂ × ℂ → V ⧸ L) →+ (ℂ → V ⧸ L) where
  toFun f t := f (1 - t, t) - f (0, t) + f (t, 0)
  map_zero' := by ext; simp
  map_add' f g := by ext t; simp only [Pi.add_apply]; abel

/-- Homology in degree 0. -/
abbrev H0 (L : AddSubgroup V) : Type := (V ⧸ L) ⧸ (An ℂ L).map (d1 L)

/-- Cycles in degree 1. -/
abbrev Z1 (L : AddSubgroup V) : AddSubgroup (ℂ → V ⧸ L) := An ℂ L ⊓ (d1 L).ker

/-- Homology in degree 1. -/
abbrev H1 (L : AddSubgroup V) : Type := Z1 L ⧸ ((An (ℂ × ℂ) L).map (d2 L)).addSubgroupOf (Z1 L)

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (L : AddSubgroup V), IsDiscrete (L : Set V) →
    (Subsingleton (H0 L) ∧ (An (ℂ × ℂ) L).map (d2 L) ≤ Z1 L ∧
      ∃ e : H1 L ≃+ L, ∀ (z : Z1 L) (F : ℂ → V), Continuous F → (∀ t, z.1 t = (F t : V ⧸ L)) → ((e (QuotientAddGroup.mk z) : L) : V) = F 1 - F 0) ∧
    (∀ f ∈ An ℂ L, (∃ a, Tendsto f (cocompact ℂ) (𝓝 a)) → ∀ t, f t = f 0) ∧
    ∀ c : (V ⧸ L) →₀ ℤ, c ∈ AddSubgroup.closure {b | ∃ f ∈ An ℂ L, b = Finsupp.single (f 1) 1 - Finsupp.single (f 0) 1} ↔ (c.sum fun _ n => n) = 0 := by
  sorry

end OMA.S_mo_456023
