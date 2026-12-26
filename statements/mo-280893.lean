import Mathlib

/-!
# Quillen Homology of a Group Homomorphism: Coslice Model Structure, Cofiber Abelianization, and Mapping-Cone LES

Source: https://mathoverflow.net/questions/280893

In MathOverflow question 280893, the author recalls Quillen homology of a discrete
group `Γ` as `H_n Γ = π_{n-1}(QΓ)_ab`, defines a relative invariant for a group
homomorphism `f : G → H` via `H_n f = π_{n-1} (hocofib_{sGrp}(QG → QH))_ab`
fitting into a long exact sequence `⋯ → H_n G → H_n H → H_n f → H_{n-1} G → ⋯`,
and asks whether one can view `f` as an object in the coslice category `G ↓ sGrp`.

This statement formalizes three self-contained foundational theorems underlying
that setup:
1. For any Quillen closed model category `M` (two-out-of-three, retract closure,
   lifting axioms, two factorizations) and any object `G : M`, the coslice
   category `G ↓ M` inherits a Quillen model category structure whose weak
   equivalences, cofibrations, and fibrations are created by the forgetful
   functor `G ↓ M → M`; moreover `(X, i : G ⟶ X)` is cofibrant in `G ↓ M` iff
   `i` is a cofibration in `M`, and fibrant in `G ↓ M` iff `X` is fibrant in `M`
   (when `M` has a terminal object `T`).
2. For any group homomorphism `f : G →* H`, letting `K = normalClosure (range f)`
   so `H ⧸ K` is the strict group-theoretic cofiber (pushout of `H ← G → 1`),
   abelianization satisfies the universal property for maps to commutative groups
   and sends `H ⧸ K` isomorphically onto `Ab(H) ⧸ range(Ab(f))`.
3. For any chain map `φ : A → B` of `ℤ`-indexed chain complexes of abelian groups,
   the algebraic mapping cone `Cone(φ)_n = A_{n-1} × B_n` with differential
   `d(a, b) = (-d a, φ a + d b)` is a chain complex sitting in a degreewise short
   exact sequence `0 → B → Cone(φ) → A[-1] → 0`, and induces an exact sequence
   `H_n(A) →[φ_*] H_n(B) →[i_*] H_n(Cone(φ)) →[δ] H_{n-1}(A) →[φ_*] H_{n-1}(B)`
   in every integer degree `n`.

What is not stated: the question's open-ended comparison of `H_n f` with the
derived functor `H_n^↓ f` in the coslice model category `G ↓ sGrp`, and the
identification `π_{n-1}(GX)_ab ≅ H̃_n(X)`.

Credit: @yhay81
-/

namespace OMA.S_mo_280893

open CategoryTheory
open scoped commutatorElement

universe u v

/-- Left lifting property `l ⋔ r` in a category `C`. -/
def LLP {C : Type u} [Category.{v} C] {A B X Y : C} (l : A ⟶ B) (r : X ⟶ Y) : Prop :=
  ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ r = l ≫ v → ∃ h : B ⟶ X, l ≫ h = u ∧ h ≫ r = v

/-- Morphism `f` is a retract of `g` in the arrow category of `C`. -/
def IsRetract {C : Type u} [Category.{v} C] {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B') : Prop :=
  ∃ (iA : A ⟶ A') (rA : A' ⟶ A) (iB : B ⟶ B') (rB : B' ⟶ B),
    iA ≫ rA = 𝟙 A ∧ iB ≫ rB = 𝟙 B ∧ iA ≫ g = f ≫ iB ∧ rA ≫ f = g ≫ rB

/-- Predicate asserting that three morphism classes satisfy the Quillen model category axioms. -/
structure IsModelStructure {C : Type u} [Category.{v} C]
    (W Cof Fib : ∀ {X Y : C}, (X ⟶ Y) → Prop) : Prop where
  two_of_three_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W f → W g → W (f ≫ g)
  two_of_three_left : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W f → W (f ≫ g) → W g
  two_of_three_right : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W g → W (f ≫ g) → W f
  retract_W : ∀ {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}, IsRetract f g → W g → W f
  retract_Cof : ∀ {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}, IsRetract f g → Cof g → Cof f
  retract_Fib : ∀ {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}, IsRetract f g → Fib g → Fib f
  lift_cof_acfib : ∀ {A B X Y : C} (l : A ⟶ B) (r : X ⟶ Y), Cof l → W r → Fib r → LLP l r
  lift_accof_fib : ∀ {A B X Y : C} (l : A ⟶ B) (r : X ⟶ Y), W l → Cof l → Fib r → LLP l r
  factor_cof_acfib : ∀ {X Y : C} (f : X ⟶ Y), ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧ Cof i ∧ W p ∧ Fib p
  factor_accof_fib : ∀ {X Y : C} (f : X ⟶ Y), ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧ W i ∧ Cof i ∧ Fib p

/-- Objects of the coslice category `G ↓ C`. -/
structure CosliceObj {C : Type u} [Category.{v} C] (G : C) where
  obj : C
  hom : G ⟶ obj

/-- Morphisms of the coslice category `G ↓ C`. -/
structure CosliceHom {C : Type u} [Category.{v} C] {G : C} (X Y : CosliceObj G) where
  hom : X.obj ⟶ Y.obj
  w : X.hom ≫ hom = Y.hom

instance cosliceCategory {C : Type u} [Category.{v} C] (G : C) :
    Category.{v} (CosliceObj G) where
  Hom X Y := CosliceHom X Y
  id X := ⟨𝟙 X.obj, Category.comp_id X.hom⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [← Category.assoc, f.w, g.w]⟩
  id_comp f := by cases f; congr 1; exact Category.id_comp _
  comp_id f := by cases f; congr 1; exact Category.comp_id _
  assoc f g h := by cases f; cases g; cases h; congr 1; exact Category.assoc _ _ _

/-- Induced class on `G ↓ C` created by forgetting the map from `G`. -/
def createdClass {C : Type u} [Category.{v} C] {G : C}
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) {X Y : CosliceObj G} (f : X ⟶ Y) : Prop :=
  P f.hom

/-- Initial object `(G, id_G)` in `G ↓ C`. -/
def cosliceInit {C : Type u} [Category.{v} C] (G : C) : CosliceObj G := ⟨G, 𝟙 G⟩

/-- Canonical morphism from `(G, id_G)` to `(X, i)` in `G ↓ C`. -/
def cosliceFromInit {C : Type u} [Category.{v} C] {G : C} (X : CosliceObj G) :
    cosliceInit G ⟶ X :=
  ⟨X.hom, Category.id_comp X.hom⟩

/-- Terminal object `(T, unique)` in `G ↓ C` from a terminal object `T` in `C`. -/
def cosliceTerm {C : Type u} [Category.{v} C] (G T : C) (toT : ∀ X : C, X ⟶ T) : CosliceObj G :=
  ⟨T, toT G⟩

/-- Canonical morphism from `(X, i)` to `(T, toT G)` in `G ↓ C`. -/
def cosliceToTerm {C : Type u} [Category.{v} C] {G T : C} (toT : ∀ X : C, X ⟶ T)
    (uniqT : ∀ {X : C} (a b : X ⟶ T), a = b) (X : CosliceObj G) :
    X ⟶ cosliceTerm G T toT :=
  ⟨toT X.obj, uniqT _ _⟩

/-- Abelianization `G ⧸ commutator G` of a group. -/
abbrev AbGrp (G : Type u) [Group G] : Type u := G ⧸ commutator G

instance abGrpComm (G : Type u) [Group G] : CommGroup (AbGrp G) :=
  { (inferInstance : Group (AbGrp G)) with
    mul_comm := fun a b => by
      induction a using QuotientGroup.induction_on with
      | H x =>
        induction b using QuotientGroup.induction_on with
        | H y =>
          apply QuotientGroup.eq.mpr
          change (x * y)⁻¹ * (y * x) ∈ commutator G
          have h : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
            simp [commutatorElement_def, mul_assoc]
          rw [h]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _) }

instance abSubgroupNormal {G : Type u} [Group G] (K : Subgroup (AbGrp G)) : K.Normal where
  conj_mem n hn g := by
    have : g * n * g⁻¹ = n := by rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]
    rwa [this]

/-- Induced homomorphism on abelianizations. -/
def abMap {G H : Type u} [Group G] [Group H] (f : G →* H) : AbGrp G →* AbGrp H :=
  QuotientGroup.map (commutator G) (commutator H) f (by
    rw [← Subgroup.map_le_iff_le_comap, commutator_eq_closure, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

/-- A non-negatively graded chain complex of abelian groups. -/
structure ChainCx where
  X : ℕ → Type u
  [inst : ∀ n, AddCommGroup (X n)]
  d : ∀ n, X (n + 1) →+ X n
  dd : ∀ n (x : X (n + 2)), d n (d (n + 1) x) = 0

instance chainCxInst (A : ChainCx.{u}) (n : ℕ) : AddCommGroup (A.X n) := A.inst n

/-- A chain map between chain complexes of abelian groups. -/
structure ChainMap (A B : ChainCx.{u}) where
  f : ∀ n, A.X n →+ B.X n
  comm : ∀ n (x : A.X (n + 1)), B.d n (f (n + 1) x) = f n (A.d n x)

/-- The `(n + 1)`-st homology group `ker(d_n) ⧸ im(d_{n+1})` of a chain complex. -/
abbrev Homol (A : ChainCx.{u}) (n : ℕ) : Type u :=
  (A.d n).ker ⧸ ((A.d (n + 1)).range.comap (A.d n).ker.subtype)

/-- The shifted algebraic mapping cone `Cone(φ)_n = A_n × B_{n+1}` with
`d_n(a, b) = (-d_n a, φ_{n+1} a + d_{n+1} b)`. -/
def mappingCone {A B : ChainCx.{u}} (φ : ChainMap A B) : ChainCx.{u} where
  X n := A.X n × B.X (n + 1)
  d n :=
    { toFun := fun p => (-A.d n p.1, φ.f (n + 1) p.1 + B.d (n + 1) p.2)
      map_zero' := by simp
      map_add' := fun p q => by
        apply Prod.ext
        · simp [add_comm]
        · simp; abel }
  dd n p := by
    apply Prod.ext
    · change -A.d n (-A.d (n + 1) p.1) = 0
      rw [map_neg, neg_neg, A.dd]
    · change φ.f (n + 1) (-A.d (n + 1) p.1) +
        B.d (n + 1) (φ.f (n + 2) p.1 + B.d (n + 2) p.2) = 0
      rw [map_neg, map_add, φ.comm, B.dd, add_zero, neg_add_cancel]

/-- Inclusion `i_n : B_{n+1} → Cone(φ)_n` sending `b ↦ (0, b)`. -/
def coneIncl {A B : ChainCx.{u}} (φ : ChainMap A B) (n : ℕ) :
    B.X (n + 1) →+ (mappingCone φ).X n where
  toFun b := (0, b)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero 0).symm rfl

/-- Projection `p_n : Cone(φ)_n → A_n` sending `(a, b) ↦ a`. -/
def coneProj {A B : ChainCx.{u}} (φ : ChainMap A B) (n : ℕ) :
    (mappingCone φ).X n →+ A.X n :=
  AddMonoidHom.fst (A.X n) (B.X (n + 1))

/-- Induced map on homology `H_{n+1}(A) →+ H_{n+1}(B)`. -/
def homolMap {A B : ChainCx.{u}} (φ : ChainMap A B) (n : ℕ) : Homol A n →+ Homol B n :=
  QuotientAddGroup.map
    ((A.d (n + 1)).range.comap (A.d n).ker.subtype)
    ((B.d (n + 1)).range.comap (B.d n).ker.subtype)
    { toFun := fun z => ⟨φ.f (n + 1) z.1, by
        change B.d n (φ.f (n + 1) z.1) = 0
        rw [φ.comm, show A.d n z.1 = 0 from z.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    (by
      rintro ⟨a, _⟩ ⟨a', ha'⟩
      refine ⟨φ.f (n + 2) a', ?_⟩
      change B.d (n + 1) (φ.f (n + 2) a') = φ.f (n + 1) a
      rw [φ.comm]
      exact congrArg (φ.f (n + 1)) ha')

/-- Induced inclusion map on homology `i_* : H_{n+2}(B) →+ H_{n+1}(Cone(φ))`. -/
def coneInclHomol {A B : ChainCx.{u}} (φ : ChainMap A B) (n : ℕ) :
    Homol B (n + 1) →+ Homol (mappingCone φ) n :=
  QuotientAddGroup.map
    ((B.d (n + 2)).range.comap (B.d (n + 1)).ker.subtype)
    (((mappingCone φ).d (n + 1)).range.comap ((mappingCone φ).d n).ker.subtype)
    { toFun := fun z => ⟨(0, z.1), by
        apply Prod.ext
        · change -A.d n 0 = 0; simp
        · change φ.f (n + 1) 0 + B.d (n + 1) z.1 = 0
          rw [map_zero, zero_add]; exact z.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => Subtype.ext (Prod.ext (add_zero 0).symm rfl) }
    (by
      rintro ⟨b, _⟩ ⟨b', hb'⟩
      refine ⟨(0, b'), ?_⟩
      apply Prod.ext
      · change -A.d (n + 1) 0 = 0; simp
      · change φ.f (n + 2) 0 + B.d (n + 2) b' = b
        rw [map_zero, zero_add]; exact hb')

/-- Connecting homomorphism `δ : H_{n+1}(Cone(φ)) →+ H_{n+1}(A)` sending `[(a, b)] ↦ [a]`. -/
def coneDelta {A B : ChainCx.{u}} (φ : ChainMap A B) (n : ℕ) :
    Homol (mappingCone φ) n →+ Homol A n :=
  QuotientAddGroup.map
    (((mappingCone φ).d (n + 1)).range.comap ((mappingCone φ).d n).ker.subtype)
    ((A.d (n + 1)).range.comap (A.d n).ker.subtype)
    { toFun := fun z => ⟨z.1.1, by
        have h := congrArg Prod.fst z.2
        change -A.d n z.1.1 = 0 at h
        exact neg_eq_zero.mp h⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (by
      rintro ⟨⟨a, b⟩, _⟩ ⟨⟨a', b'⟩, h⟩
      have ha : -A.d (n + 1) a' = a := congrArg Prod.fst h
      exact ⟨-a', by change A.d (n + 1) (-a') = a; rw [map_neg, ha]⟩)

theorem main : (∀ {C : Type u} [Category.{v} C] (G T : C) (toT : ∀ X : C, X ⟶ T) (uniqT : ∀ {X : C} (a b : X ⟶ T), a = b) (W Cof Fib : ∀ {X Y : C}, (X ⟶ Y) → Prop), IsModelStructure W Cof Fib → IsModelStructure (createdClass (G := G) W) (createdClass (G := G) Cof) (createdClass (G := G) Fib) ∧ (∀ X : CosliceObj G, createdClass Cof (cosliceFromInit X) ↔ Cof X.hom) ∧ (∀ X : CosliceObj G, createdClass Fib (cosliceToTerm toT uniqT X) ↔ Fib (toT X.obj)) ∧ (∀ X : CosliceObj G, (∃! f : cosliceInit G ⟶ X, f = f) ∧ (∃! f : X ⟶ cosliceTerm G T toT, f = f))) ∧ (∀ {G H : Type u} [Group G] [Group H] (f : G →* H), (∀ {A : Type u} [CommGroup A] (g : G →* A), ∃! h : AbGrp G →* A, h.comp (QuotientGroup.mk' (commutator G)) = g) ∧ Nonempty (AbGrp (H ⧸ Subgroup.normalClosure (Set.range f)) ≃* (AbGrp H ⧸ (abMap f).range))) ∧ (∀ (A B : ChainCx.{u}) (φ : ChainMap A B) (n : ℕ), (∀ b, coneIncl φ n b = 0 → b = 0) ∧ (∀ a, ∃ p, coneProj φ n p = a) ∧ (∀ p, coneProj φ n p = 0 ↔ ∃ b, coneIncl φ n b = p) ∧ (coneInclHomol φ n).ker = (homolMap φ (n + 1)).range ∧ (coneDelta φ n).ker = (coneInclHomol φ n).range ∧ (homolMap φ n).ker = (coneDelta φ n).range) := by sorry

end OMA.S_mo_280893
