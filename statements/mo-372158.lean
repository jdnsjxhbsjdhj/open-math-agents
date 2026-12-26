import Mathlib

/-
MathOverflow 372158: is there a list of types of Lie groupoids such that every Lie groupoid is
Morita equivalent to one of them?

A Morita equivalence of Lie groupoids induces an equivalence of the underlying categories.  This
statement records what survives at that level and uses it as an obstruction.
(1) Abstractly, classification is complete: every groupoid is equivalent to the disjoint union,
    over its orbits, of the one object groupoids of its isotropy groups.
(2) The isotropy group is preserved by equivalences.
(3) A smooth family of one dimensional groups over the line, with arrows (t, a), 1 + t a nonzero,
    and product a + b + t a b (a deformation of the additive group): the arrow set is open in the
    plane and composition and inversion are smooth there.  The isotropy at t = 0 is the additive
    reals and at t nonzero the multiplicative group of nonzero reals.
(4) Consequently this family is not equivalent to any groupoid whose isotropy groups are all
    isomorphic (a single group, a manifold, a submersion or pair groupoid, a gauge groupoid, a
    general linear groupoid of a vector bundle).

Caveats: Lie groupoid Morita equivalence and bibundles are not formalized.  Action groupoids and
foliation groupoids have varying isotropy and are NOT excluded by (4).  No complete smooth
classification is claimed.
-/
namespace OMA.S_mo_372158

open CategoryTheory

structure Pt where
  t : ℝ

noncomputable instance : Groupoid Pt where
  Hom x y := {a : ℝ // x.t = y.t ∧ 1 + x.t * a ≠ 0}
  id x := ⟨0, rfl, by simp⟩
  comp {x y z} f g := ⟨f.1 + g.1 + x.t * f.1 * g.1, f.2.1.trans g.2.1, by
    rw [show 1 + x.t * (f.1 + g.1 + x.t * f.1 * g.1)
      = (1 + x.t * f.1) * (1 + x.t * g.1) by ring]
    exact mul_ne_zero f.2.2 (by rw [f.2.1]; exact g.2.2)⟩
  inv {x y} f := ⟨-f.1 / (1 + x.t * f.1), f.2.1.symm, by
    have key : ∀ a t t' : ℝ, t = t' → 1 + t * a ≠ 0 → 1 + t' * (-a / (1 + t * a)) ≠ 0 := by
      intro a t t' e h
      subst e
      have e' : 1 + t * (-a / (1 + t * a)) = 1 / (1 + t * a) := by
        rw [eq_div_iff h, add_mul, mul_assoc, div_mul_cancel₀ _ h]
        ring
      rw [e']
      exact one_div_ne_zero h
    exact key f.1 x.t y.t f.2.1 f.2.2⟩
  id_comp f := by
    apply Subtype.ext
    simp
  comp_id f := by
    apply Subtype.ext
    simp
  assoc {w x y z} f g h := by
    apply Subtype.ext
    have key : ∀ a b c t t' : ℝ, t = t' →
        (a + b + t * a * b) + c + t * (a + b + t * a * b) * c
          = a + (b + c + t' * b * c) + t * a * (b + c + t' * b * c) := by
      intro a b c t t' e
      subst e
      ring
    exact key f.1 g.1 h.1 w.t x.t f.2.1
  inv_comp {x y} f := by
    apply Subtype.ext
    have key : ∀ a t t' : ℝ, t = t' → 1 + t * a ≠ 0 →
        -a / (1 + t * a) + a + t' * (-a / (1 + t * a)) * a = 0 := by
      intro a t t' e h
      subst e
      rw [show ∀ b a t : ℝ, b + a + t * b * a = b * (1 + t * a) + a by intros; ring,
        div_mul_cancel₀ _ h, neg_add_cancel]
    exact key f.1 x.t y.t f.2.1 f.2.2
  comp_inv {x y} f := by
    apply Subtype.ext
    have h := f.2.2
    change f.1 + -f.1 / (1 + x.t * f.1) + x.t * f.1 * (-f.1 / (1 + x.t * f.1)) = 0
    rw [show ∀ a b t : ℝ, a + b + t * a * b = a + b * (1 + t * a) by intros; ring,
      div_mul_cancel₀ _ h, add_neg_cancel]

theorem main : (∀ (C : Type) [Groupoid.{0} C],
      Nonempty ((Σ o : Quotient (isIsomorphicSetoid C), SingleObj (Aut o.out)) ≌ C)) ∧
    (∀ (C D : Type) [Groupoid.{0} C] [Groupoid.{0} D] (e : C ≌ D) (X : C),
      Nonempty (Aut X ≃* Aut (e.functor.obj X))) ∧
    (IsOpen {q : ℝ × ℝ | 1 + q.1 * q.2 ≠ 0} ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ => q.2.1 + q.2.2 + q.1 * q.2.1 * q.2.2) Set.univ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => -q.2 / (1 + q.1 * q.2))
        {q : ℝ × ℝ | 1 + q.1 * q.2 ≠ 0}) ∧
    Nonempty (Aut (Pt.mk 0) ≃* Multiplicative ℝ) ∧
    (∀ t : ℝ, t ≠ 0 → Nonempty (Aut (Pt.mk t) ≃* ℝˣ)) ∧
    (∀ (D : Type) [Groupoid.{0} D], (∀ Y Z : D, Nonempty (Aut Y ≃* Aut Z)) →
      IsEmpty (Pt ≌ D)) := by
  sorry

end OMA.S_mo_372158
