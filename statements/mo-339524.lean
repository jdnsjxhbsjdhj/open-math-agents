import Mathlib

/-!
Source: https://mathoverflow.net/questions/339524
Credit: @Kay0k1

Functoriality of twisted K-theory. In the parametrized approach a twist is a principal G-bundle P
over X (G a topological group model of infinite complex projective space), and the twisted theory is
built from the associated bundles P x_G F, where F runs through the levels of the K-theory spectrum
with its G-action. The post asks how the action map P x G to P, whose source is the trivial bundle
over P, induces a map from the untwisted K-theory of P to the twisted K-theory of X.

Scope: the space level statement, for an arbitrary topological group G, right G-space P and left
G-space F. Equivariant maps induce continuous maps of associated bundles, functorially and over the
map of bases; if the target action is free, the associated bundle of the source is the pullback of
that of the target (as a set, by the natural continuous map). For the action map, the associated
bundle of the trivial bundle P x G is homeomorphic to P x F, and under this homeomorphism the
induced map is the quotient map P x F to P x_G F, which is universal among G-balanced maps.
Not covered: spectra, smash products, homotopy groups, and the K-theory of the statement in the
quoted proof; these are obtained by applying the above in each level.
-/

namespace OMA.S_mo_339524

open MulOpposite

/-- The relation (p g, x) ~ (p, g x) on P x F, presented as an equivalence relation. -/
def balSetoid (G P F : Type) [Group G] [MulAction Gᵐᵒᵖ P] [MulAction G F] : Setoid (P × F) where
  r a b := ∃ g : G, a.1 = op g • b.1 ∧ b.2 = g • a.2
  iseqv :=
    { refl := fun a => ⟨1, by simp, by simp⟩
      symm := by
        rintro a b ⟨g, h1, h2⟩
        exact ⟨g⁻¹, by rw [h1, smul_smul, ← op_mul]; simp, by rw [h2, smul_smul]; simp⟩
      trans := by
        rintro a b c ⟨g, h1, h2⟩ ⟨k, h3, h4⟩
        exact ⟨k * g, by rw [h1, h3, smul_smul, ← op_mul], by rw [h4, h2, smul_smul]⟩ }

/-- The associated bundle P x_G F, with the quotient topology. -/
def Assoc (G P F : Type) [Group G] [MulAction Gᵐᵒᵖ P] [MulAction G F] : Type :=
  Quotient (balSetoid G P F)

instance (G P F : Type) [Group G] [MulAction Gᵐᵒᵖ P] [MulAction G F] [TopologicalSpace P]
    [TopologicalSpace F] : TopologicalSpace (Assoc G P F) :=
  inferInstanceAs (TopologicalSpace (Quotient (balSetoid G P F)))

/-- The class of (p, x). -/
def cls (G : Type) {P F : Type} [Group G] [MulAction Gᵐᵒᵖ P] [MulAction G F] (a : P × F) :
    Assoc G P F := Quotient.mk (balSetoid G P F) a

/-- The base X = P / G. -/
abbrev Base (G P : Type) [Group G] [MulAction Gᵐᵒᵖ P] : Type := MulAction.orbitRel.Quotient Gᵐᵒᵖ P

/-- The point of the base under p. -/
def pt (G : Type) {P : Type} [Group G] [MulAction Gᵐᵒᵖ P] (p : P) : Base G P := Quotient.mk _ p

/-- The bundle projection. -/
def proj {G P F : Type} [Group G] [MulAction Gᵐᵒᵖ P] [MulAction G F] : Assoc G P F → Base G P :=
  Quotient.lift (fun a => pt G a.1) (by
    rintro a b ⟨g, h1, -⟩
    exact Quotient.sound ⟨op g, h1.symm⟩)

/-- The map of associated bundles induced by an equivariant map. -/
def Assoc.map {G P Q : Type} (F : Type) [Group G] [MulAction Gᵐᵒᵖ P] [MulAction Gᵐᵒᵖ Q]
    [MulAction G F] (f : P →[Gᵐᵒᵖ] Q) : Assoc G P F → Assoc G Q F :=
  Quotient.map (fun a => (f a.1, a.2)) (by
    rintro a b ⟨g, h1, h2⟩
    exact ⟨g, by simp only [h1, map_smul], h2⟩)

/-- The map of bases induced by an equivariant map. -/
def baseMap {G P Q : Type} [Group G] [MulAction Gᵐᵒᵖ P] [MulAction Gᵐᵒᵖ Q] (f : P →[Gᵐᵒᵖ] Q) :
    Base G P → Base G Q :=
  Quotient.map f (by
    rintro a b ⟨g, h⟩
    exact ⟨g, by rw [← h]; exact (map_smul f g b).symm⟩)

/-- The trivial principal bundle P x G over P: the group acts by right translation on G only. -/
def Triv (P G : Type) : Type := P × G

instance (P G : Type) [TopologicalSpace P] [TopologicalSpace G] : TopologicalSpace (Triv P G) :=
  inferInstanceAs (TopologicalSpace (P × G))

instance (P G : Type) [Group G] : MulAction Gᵐᵒᵖ (Triv P G) where
  smul g a := (a.1, a.2 * g.unop)
  one_smul a := Prod.ext rfl (mul_one _)
  mul_smul g h a := Prod.ext rfl (mul_assoc _ _ _).symm

/-- The action map P x G to P, as an equivariant map from the trivial bundle. -/
def actMap (G P : Type) [Group G] [MulAction Gᵐᵒᵖ P] : Triv P G →[Gᵐᵒᵖ] P where
  toFun a := op a.2 • a.1
  map_smul' g a := by
    change op (a.2 * g.unop) • a.1 = g • op a.2 • a.1
    rw [smul_smul, op_mul, op_unop]

theorem main :
    ∀ (G F : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace F]
      [MulAction G F] [ContinuousSMul G F],
      (∀ (P Q R : Type) [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
        [MulAction Gᵐᵒᵖ P] [MulAction Gᵐᵒᵖ Q] [MulAction Gᵐᵒᵖ R]
        (f : P →[Gᵐᵒᵖ] Q) (h : Q →[Gᵐᵒᵖ] R),
        Assoc.map F (MulActionHom.id Gᵐᵒᵖ : P →[Gᵐᵒᵖ] P) = id ∧
        Assoc.map F (h.comp f) = Assoc.map F h ∘ Assoc.map F f ∧
        (Continuous f → Continuous (Assoc.map F f)) ∧
        (∀ w : Assoc G P F, proj (Assoc.map F f w) = baseMap f (proj w)) ∧
        ((∀ (g : G) (y : Q), op g • y = y → g = 1) →
          ∀ (b : Base G P) (w : Assoc G Q F), proj w = baseMap f b →
            ∃! v : Assoc G P F, proj v = b ∧ Assoc.map F f v = w)) ∧
      (∀ (P : Type) [TopologicalSpace P] [MulAction Gᵐᵒᵖ P] [ContinuousSMul Gᵐᵒᵖ P],
        ∃ e : Assoc G (Triv P G) F ≃ₜ P × F,
          (∀ (p : P) (g : G) (x : F), e (cls G ((p, g), x)) = (p, g • x)) ∧
          (∀ v, Assoc.map F (actMap G P) v = cls G (e v)) ∧
          Continuous (Assoc.map F (actMap G P)) ∧
          Topology.IsQuotientMap (cls G : P × F → Assoc G P F) ∧
          (∀ (Z : Type) [TopologicalSpace Z] (k : P × F → Z), Continuous k →
            (∀ (p : P) (g : G) (x : F), k (op g • p, x) = k (p, g • x)) →
            ∃! l : Assoc G P F → Z, Continuous l ∧ ∀ a, l (cls G a) = k a)) := by
  sorry

end OMA.S_mo_339524
