import OMAStatements.S_mo_396373
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_396373

namespace Aux396373

section geom
variable {k : Type} [Field k]

theorem Sm.hom_ext {X Y : Sm k} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- a finite etale scheme with an involution -/
structure Cov (k : Type) [Field k] where
  Q : Sm k
  et : Etale Q.s
  fin : IsFinite Q.s
  g : Q ⟶ Q
  gg : g ≫ g = 𝟙 Q
  free : ∀ (W : Scheme.{0}) (w : W ⟶ Q.X), w ≫ g.1 = w → IsEmpty W

variable (C : Cov k)

noncomputable def T (X : Sm k) : Sm k :=
  haveI := C.et
  haveI := C.fin
  haveI := X.smooth
  haveI := X.sep
  haveI := X.qc
  { X := pullback X.s C.Q.s
    s := pullback.fst X.s C.Q.s ≫ X.s
    smooth := inferInstance
    sep := inferInstance
    qc := inferInstance }

noncomputable def pr (X : Sm k) : T C X ⟶ X := ⟨pullback.fst X.s C.Q.s, rfl⟩

noncomputable def pq (X : Sm k) : T C X ⟶ C.Q := ⟨pullback.snd X.s C.Q.s, pullback.condition.symm⟩

noncomputable def lft {W X : Sm k} (a : W ⟶ X) (b : W ⟶ C.Q) : W ⟶ T C X :=
  ⟨pullback.lift a.1 b.1 (a.2.trans b.2.symm), by
    change pullback.lift a.1 b.1 _ ≫ pullback.fst X.s C.Q.s ≫ X.s = _
    rw [pullback.lift_fst_assoc, a.2]⟩

theorem lft_pr {W X : Sm k} (a : W ⟶ X) (b : W ⟶ C.Q) : lft C a b ≫ pr C X = a := Subtype.ext (pullback.lift_fst _ _ _)
theorem lft_pq {W X : Sm k} (a : W ⟶ X) (b : W ⟶ C.Q) : lft C a b ≫ pq C X = b := Subtype.ext (pullback.lift_snd _ _ _)

theorem T_ext {W X : Sm k} {a b : W ⟶ T C X} (h1 : a ≫ pr C X = b ≫ pr C X) (h2 : a ≫ pq C X = b ≫ pq C X) : a = b :=
  Subtype.ext (pullback.hom_ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))

noncomputable def Tm {X Y : Sm k} (f : X ⟶ Y) : T C X ⟶ T C Y := lft C (pr C X ≫ f) (pq C X)

noncomputable def sg (X : Sm k) : T C X ⟶ T C X := lft C (pr C X) (pq C X ≫ C.g)

theorem Tm_id (X : Sm k) : Tm C (𝟙 X) = 𝟙 (T C X) := by
  apply T_ext
  · rw [Tm, lft_pr, Category.comp_id, Category.id_comp]
  · rw [Tm, lft_pq, Category.id_comp]

theorem Tm_comp {X Y Z : Sm k} (f : X ⟶ Y) (g : Y ⟶ Z) : Tm C (f ≫ g) = Tm C f ≫ Tm C g := by
  apply T_ext
  · rw [Tm, lft_pr, Category.assoc, Tm, Tm, lft_pr, ← Category.assoc (lft C _ _), lft_pr, Category.assoc]
  · rw [Tm, lft_pq, Category.assoc, Tm, Tm, lft_pq, lft_pq]

theorem sg_Tm {X Y : Sm k} (f : X ⟶ Y) : sg C X ≫ Tm C f = Tm C f ≫ sg C Y := by
  apply T_ext
  · rw [Category.assoc, Category.assoc, Tm, sg, sg, lft_pr, lft_pr, lft_pr, ← Category.assoc, lft_pr]
  · rw [Category.assoc, Category.assoc, Tm, sg, sg, lft_pq, lft_pq, lft_pq, ← Category.assoc, lft_pq]

theorem sg_sg (X : Sm k) : sg C X ≫ sg C X = 𝟙 _ := by
  apply T_ext
  · rw [Category.assoc, sg, lft_pr, lft_pr, Category.id_comp]
  · rw [Category.assoc, sg, lft_pq, ← Category.assoc, lft_pq, Category.assoc, C.gg, Category.comp_id, Category.id_comp]

theorem sg_iso (X : Sm k) : IsIso (sg C X).1 :=
  ⟨(sg C X).1, congrArg Subtype.val (sg_sg C X), congrArg Subtype.val (sg_sg C X)⟩

theorem pb {X Y : Sm k} (f : Y ⟶ X) : IsPullback (Tm C f).1 (pr C Y).1 (pr C X).1 f.1 := by
  have hY : IsPullback (pr C Y).1 (pq C Y).1 Y.s C.Q.s := IsPullback.of_hasPullback Y.s C.Q.s
  have hX : IsPullback (pr C X).1 (pq C X).1 X.s C.Q.s := IsPullback.of_hasPullback X.s C.Q.s
  have e1 : (pq C Y).1 = (Tm C f).1 ≫ (pq C X).1 := congrArg Subtype.val (lft_pq C (pr C Y ≫ f) (pq C Y)).symm
  have hY' : IsPullback (pr C Y).1 ((Tm C f).1 ≫ (pq C X).1) (f.1 ≫ X.s) C.Q.s :=
    (congrArg₂ (fun (a : (T C Y).X ⟶ C.Q.X) (b : Y.X ⟶ Spec (CommRingCat.of k)) => IsPullback (pr C Y).1 a b C.Q.s) e1 f.2.symm).mp hY
  exact (IsPullback.of_bot hY' (congrArg Subtype.val (lft_pr C (pr C Y ≫ f) (pq C Y)).symm) hX).flip

theorem cartT {A B C' D : Sm k} {f : A ⟶ B} {q : A ⟶ C'} {p : B ⟶ D} {g : C' ⟶ D} (h : Cart f q p g) :
    Cart (Tm C f) (Tm C q) (Tm C p) (Tm C g) := by
  have h1 := (pb C f).paste_vert h
  have e1 : (pr C A).1 ≫ q.1 = (Tm C q).1 ≫ (pr C C').1 := congrArg Subtype.val (lft_pr C (pr C A ≫ q) (pq C A)).symm
  have e2 : (pr C B).1 ≫ p.1 = (Tm C p).1 ≫ (pr C D).1 := congrArg Subtype.val (lft_pr C (pr C B ≫ p) (pq C B)).symm
  rw [e1, e2] at h1
  refine IsPullback.of_bot h1 ?_ (pb C g)
  have h2 : f ≫ p = q ≫ g := Subtype.ext h.w
  have h3 : Tm C f ≫ Tm C p = Tm C q ≫ Tm C g := by rw [← Tm_comp, h2, Tm_comp]
  exact congrArg Subtype.val h3

theorem cartS {X Y : Sm k} (f : Y ⟶ X) : Cart (Tm C f) (sg C Y) (sg C X) (Tm C f) := by
  have := sg_iso C X
  have := sg_iso C Y
  exact IsPullback.of_vert_isIso ⟨congrArg Subtype.val (sg_Tm C f).symm⟩

theorem pr_et (X : Sm k) : Etale (pr C X).1 := by
  have := C.et
  exact inferInstanceAs (Etale (pullback.fst X.s C.Q.s))

theorem pr_fin (X : Sm k) : IsFinite (pr C X).1 := by
  have := C.fin
  exact inferInstanceAs (IsFinite (pullback.fst X.s C.Q.s))

theorem bc (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange] {X Y : Sm k} (f : Y ⟶ X) (h : P f.1) : P (Tm C f).1 :=
  MorphismProperty.of_isPullback (pb C f).flip h

theorem rng {X Y : Sm k} (f : Y ⟶ X) : Set.range (Tm C f).1 = (pr C X).1 ⁻¹' Set.range f.1 := by
  have h := (pb C f).flip
  have e := h.isoPullback_hom_snd
  rw [← Scheme.Pullback.range_snd, ← e]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨h.isoPullback.hom y, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨h.isoPullback.inv y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]

theorem dimT {X : Sm k} {d : ℕ} (h : SmoothOfRelativeDimension d X.s) : SmoothOfRelativeDimension d (T C X).s := by
  have := pr_et C X
  have h1 : SmoothOfRelativeDimension (0 + d) ((pr C X).1 ≫ X.s) := inferInstance
  rw [zero_add] at h1
  exact h1

theorem pairT {c : ℕ} {Z X U : Sm k} {z : Z ⟶ X} {u : U ⟶ X} (h : IsPair c z u) : IsPair c (Tm C z) (Tm C u) where
  closed := bc C @IsClosedImmersion z h.closed
  opn := bc C @IsOpenImmersion u h.opn
  compl := by rw [rng, rng, h.compl, Set.preimage_compl]
  dims := by
    obtain ⟨d, h1, h2⟩ := h.dims
    exact ⟨d, dimT C h1, dimT C h2⟩

theorem lineT {X Y : Sm k} {p : Y ⟶ X} (h : IsAffineLine p) : IsAffineLine (Tm C p) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨(pr C Y).1 ≫ t, (pb C p).paste_vert ht⟩
end geom

section lin
variable {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U] [Module ℚ V] [Module ℚ W] [Module ℚ U]

/-- the part on which s acts by -1 -/
def anti (s : V →ₗ[ℚ] V) : Submodule ℚ V := LinearMap.ker (s + LinearMap.id)

theorem mem_anti {s : V →ₗ[ℚ] V} {x : V} : x ∈ anti s ↔ s x = -x := by
  rw [anti, LinearMap.mem_ker]
  exact add_eq_zero_iff_eq_neg

theorem zero_of_neg {x : V} (h : x = -x) : x = 0 := by
  have h1 : (2 : ℚ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel x
  exact (smul_eq_zero.1 h1).resolve_left (by norm_num)

def am {s : V →ₗ[ℚ] V} {s' : W →ₗ[ℚ] W} (f : V →ₗ[ℚ] W) (h : ∀ x, s' (f x) = f (s x)) : anti s →ₗ[ℚ] anti s' :=
  f.restrict fun x hx => mem_anti.2 (by rw [h, mem_anti.1 hx, map_neg])

/-- average -/
theorem lift_anti {s : V →ₗ[ℚ] V} (hs : ∀ x, s (s x) = x) {s' : W →ₗ[ℚ] W} (f : V →ₗ[ℚ] W) (h : ∀ x, s' (f x) = f (s x))
    (w : W) (hw : w ∈ anti s') (v : V) (hv : f v = w) : ∃ v' : anti s, f v' = w := by
  refine ⟨⟨(1 / 2 : ℚ) • (v - s v), mem_anti.2 ?_⟩, ?_⟩
  · rw [map_smul, map_sub, hs, ← smul_neg, neg_sub]
  · change f ((1 / 2 : ℚ) • (v - s v)) = w
    rw [map_smul, map_sub, ← h, hv, mem_anti.1 hw, sub_neg_eq_add, ← two_smul ℚ w, smul_smul]
    norm_num

theorem ex_anti {s : V →ₗ[ℚ] V} (hs : ∀ x, s (s x) = x) {s' : W →ₗ[ℚ] W} {s'' : U →ₗ[ℚ] U} (f : V →ₗ[ℚ] W)
    (h : ∀ x, s' (f x) = f (s x)) (g : W →ₗ[ℚ] U) (h' : ∀ x, s'' (g x) = g (s' x)) (e : ∀ x, g x = 0 ↔ ∃ y, f y = x) (x : anti s') :
    am g h' x = 0 ↔ ∃ y, am f h y = x := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (e x).1 (congrArg Subtype.val hx)
    obtain ⟨y', hy'⟩ := lift_anti hs f h x x.2 y hy
    exact ⟨y', Subtype.ext hy'⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext ((e _).2 ⟨y, rfl⟩)

theorem bij_anti {s : V →ₗ[ℚ] V} (hs : ∀ x, s (s x) = x) {s' : W →ₗ[ℚ] W} (f : V →ₗ[ℚ] W)
    (h : ∀ x, s' (f x) = f (s x)) (e : Function.Bijective f) : Function.Bijective (am f h) := by
  constructor
  · intro x y hxy
    exact Subtype.ext (e.1 (congrArg Subtype.val hxy))
  · intro w
    obtain ⟨v, hv⟩ := e.2 w
    obtain ⟨v', hv'⟩ := lift_anti hs f h w w.2 v hv
    exact ⟨v', Subtype.ext hv'⟩
end lin

section twist
variable {k : Type} [Field k] (C : Cov k) (H : Theory k)

instance (i j : ℤ) (X : Sm k) : AddCommGroup (H.H i j X) := H.grp i j X
instance (i j : ℤ) (X : Sm k) : Module ℚ (H.H i j X) := H.mod i j X

/-- the involution on the cohomology of the covering -/
noncomputable def inv' (i j : ℤ) (X : Sm k) : H.H i j (T C X) →ₗ[ℚ] H.H i j (T C X) := H.res i j (sg C X)

theorem inv_inv (i j : ℤ) (X : Sm k) (x) : inv' C H i j X (inv' C H i j X x) = x := by
  rw [inv', ← H.res_comp, sg_sg, H.res_id]

theorem res_inv (i j : ℤ) {X Y : Sm k} (f : X ⟶ Y) (x) :
    inv' C H i j X (H.res i j (Tm C f) x) = H.res i j (Tm C f) (inv' C H i j Y x) := by
  rw [inv', inv', ← H.res_comp, ← H.res_comp, sg_Tm]

theorem tr_inv (i j : ℤ) {X Y : Sm k} (f : Y ⟶ X) (h1 : IsFinite (Tm C f).1) (h2 : Flat (Tm C f).1) (x) :
    inv' C H i j X (H.tr i j (Tm C f) h1 h2 x) = H.tr i j (Tm C f) h1 h2 (inv' C H i j Y x) :=
  H.tr_base i j _ _ _ _ (cartS C f) h1 h2 h1 h2 x

theorem sg_et (X : Sm k) : Etale (sg C X).1 := by
  have := sg_iso C X
  infer_instance

theorem gys_inv (i j : ℤ) {c : ℕ} {Z X U : Sm k} {z : Z ⟶ X} {u : U ⟶ X} (h : IsPair c z u) (x) :
    inv' C H _ _ X (H.gys i j (pairT C h) x) = H.gys i j (pairT C h) (inv' C H i j Z x) :=
  H.gys_nat i j (pairT C h) (pairT C h) (sg C X) (sg C Z) (sg_et C X) (cartS C z) x

theorem bd_inv (i j : ℤ) {c : ℕ} {Z X U : Sm k} {z : Z ⟶ X} {u : U ⟶ X} (h : IsPair c z u) (x) :
    inv' C H _ _ Z (H.bd i j (pairT C h) x) = H.bd i j (pairT C h) (inv' C H _ _ U x) :=
  H.bd_nat i j (pairT C h) (pairT C h) (sg C X) (sg C Z) (sg C U) (sg_et C X) (cartS C z) (cartS C u) x

/-- the twisted theory -/
noncomputable def tw : Theory k where
  H i j X := anti (inv' C H i j X)
  grp i j X := inferInstance
  mod i j X := inferInstance
  res i j {_ _} f := am (H.res i j (Tm C f)) (res_inv C H i j f)
  res_id i j X x := Subtype.ext (by
    change H.res i j (Tm C (𝟙 X)) x = x
    rw [Tm_id, H.res_id])
  res_comp i j {_ _ _} f g x := Subtype.ext (by
    change H.res i j (Tm C (f ≫ g)) x = H.res i j (Tm C f) (H.res i j (Tm C g) x)
    rw [Tm_comp, H.res_comp])
  empty i j X hX := by
    have h1 : IsEmpty (T C X).X := Function.isEmpty (pr C X).1
    have h2 := H.empty i j _ h1
    exact ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  additive i j {A B X} a b ha hb hab := by
    have hab' : IsCompl (Set.range (Tm C a).1) (Set.range (Tm C b).1) := by
      rw [rng, rng, ← hab.compl_eq, Set.preimage_compl]
      exact isCompl_compl
    have h := H.additive i j (Tm C a) (Tm C b) (bc C @IsOpenImmersion a ha) (bc C @IsOpenImmersion b hb) hab'
    constructor
    · intro x y hxy
      exact Subtype.ext (h.1 (Prod.ext (congrArg (fun t => (t.1 : H.H i j (T C A))) hxy) (congrArg (fun t => (t.2 : H.H i j (T C B))) hxy)))
    · rintro ⟨u, v⟩
      obtain ⟨x, hx⟩ := h.2 (u.1, v.1)
      have h1 : H.res i j (Tm C a) x = u.1 := congrArg Prod.fst hx
      have h2 : H.res i j (Tm C b) x = v.1 := congrArg Prod.snd hx
      refine ⟨⟨x, mem_anti.2 (h.1 (Prod.ext ?_ ?_))⟩, Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
      · change H.res i j (Tm C a) _ = H.res i j (Tm C a) _
        rw [← res_inv, h1, map_neg, h1]
        exact mem_anti.1 u.2
      · change H.res i j (Tm C b) _ = H.res i j (Tm C b) _
        rw [← res_inv, h2, map_neg, h2]
        exact mem_anti.1 v.2
  homotopy i j {_ _} p hp := bij_anti (inv_inv C H i j _) _ _ (H.homotopy i j (Tm C p) (lineT C hp))
  gys i j {_ _ _ _ _ _} h := am (H.gys i j (pairT C h)) (gys_inv C H i j h)
  bd i j {_ _ _ _ _ _} h := am (H.bd i j (pairT C h)) (bd_inv C H i j h)
  exact_X i j {_ _ _ _ _ _} h x := ex_anti (inv_inv C H _ _ _) _ _ _ _ (H.exact_X i j (pairT C h)) x
  exact_U i j {_ _ _ _ _ _} h x := ex_anti (inv_inv C H _ _ _) _ _ _ _ (H.exact_U i j (pairT C h)) x
  exact_Z i j {_ _ _ _ _ _} h x := ex_anti (inv_inv C H _ _ _) _ _ _ _ (H.exact_Z i j (pairT C h)) x
  gys_nat i j {_ _ _ _ _ _ _ _ _ _ _} h h' f fZ hf hc a :=
    Subtype.ext (H.gys_nat i j (pairT C h) (pairT C h') (Tm C f) (Tm C fZ) (bc C @Etale f hf) (cartT C hc) a)
  bd_nat i j {_ _ _ _ _ _ _ _ _ _ _} h h' f fZ fU hf hc hc' a :=
    Subtype.ext (H.bd_nat i j (pairT C h) (pairT C h') (Tm C f) (Tm C fZ) (Tm C fU) (bc C @Etale f hf) (cartT C hc) (cartT C hc') a)
  tr i j {_ _} f h1 h2 := am (H.tr i j (Tm C f) (bc C @IsFinite f h1) (bc C @Flat f h2)) (tr_inv C H i j f _ _)
  tr_id i j X h h' x := Subtype.ext (by
    change H.tr i j (Tm C (𝟙 X)) _ _ x = x
    have : ∀ (e : T C X ⟶ T C X) (he : e = 𝟙 _) (a : IsFinite e.1) (b : Flat e.1), H.tr i j e a b x = x := by
      rintro _ rfl a b
      exact H.tr_id i j _ _ _ _
    exact this _ (Tm_id C X) _ _)
  tr_comp i j {X Y Z} f g h1 h2 h3 h4 h5 h6 x := Subtype.ext (by
    change H.tr i j (Tm C (f ≫ g)) _ _ x = H.tr i j (Tm C g) _ _ (H.tr i j (Tm C f) _ _ x)
    have : ∀ (e : T C Z ⟶ T C X) (he : e = Tm C f ≫ Tm C g) (a : IsFinite e.1) (b : Flat e.1), H.tr i j e a b x =
        H.tr i j (Tm C g) (bc C @IsFinite g h3) (bc C @Flat g h4) (H.tr i j (Tm C f) (bc C @IsFinite f h1) (bc C @Flat f h2) x) := by
      rintro _ rfl a b
      exact H.tr_comp i j _ _ _ _ _ _ _ _ _
    exact this _ (Tm_comp C f g) _ _)
  tr_base i j {_ _ _ _} f' q p f h h1 h2 h3 h4 x := Subtype.ext (H.tr_base i j _ _ _ _ (cartT C h) _ _ _ _ x)
  tr_degree i j {_ _} f h1 h2 d hd x := Subtype.ext (H.tr_degree i j (Tm C f) _ _ d (fun y => by
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (pb C f).flip]
    exact hd _) x)

theorem tw_pt (htriv : ∀ i j x, H.res i j C.g x = x) (i j : ℤ) : Subsingleton ((tw C H).H i j (pt k)) := by
  have key : ∀ x : (tw C H).H i j (pt k), x.1 = 0 := by
    intro x
    let e : C.Q ⟶ T C (pt k) := lft C ⟨C.Q.s, Category.comp_id _⟩ (𝟙 _)
    have h1 : e ≫ sg C (pt k) = C.g ≫ e := by
      apply T_ext
      · rw [Category.assoc, Category.assoc, sg, lft_pr, lft_pr]
        exact Subtype.ext C.g.2.symm
      · rw [Category.assoc, Category.assoc, sg, lft_pq, lft_pq, ← Category.assoc, lft_pq, Category.id_comp, Category.comp_id]
    have h2 : pq C (pt k) ≫ e = 𝟙 _ := by
      apply T_ext
      · rw [Category.assoc, lft_pr, Category.id_comp]
        refine Subtype.ext ?_
        have := (pr C (pt k)).2
        exact (pq C (pt k)).2.trans ((Category.comp_id _).symm.trans this).symm
      · rw [Category.assoc, lft_pq, Category.id_comp, Category.comp_id]
    have hx := mem_anti.1 x.2
    have h3 : H.res i j e x.1 = - H.res i j e x.1 := by
      refine (htriv i j _).symm.trans ((H.res_comp i j C.g e x.1).symm.trans ?_)
      rw [← h1, H.res_comp]
      exact (congrArg (H.res i j e) hx).trans (map_neg _ _)
    have h4 := zero_of_neg h3
    rw [← H.res_id i j _ x.1, ← h2, H.res_comp, h4, map_zero]
  exact ⟨fun x y => Subtype.ext ((key x).trans (key y).symm)⟩

theorem tw_ne (i j : ℤ) (a : H.H i j C.Q) (ha : a ≠ 0) : ∃ x : (tw C H).H i j C.Q, x.1 ≠ 0 := by
  let D : C.Q ⟶ T C C.Q := lft C (𝟙 _) (𝟙 _)
  have hp1 := pr_et C C.Q
  have hp2 := pr_fin C C.Q
  have hs : D ≫ pr C C.Q = 𝟙 _ := lft_pr C _ _
  have hs1 : D.1 ≫ (pr C C.Q).1 = 𝟙 _ := congrArg Subtype.val hs
  have e0 : Etale D.1 := by
    have : Etale (D.1 ≫ (pr C C.Q).1) := by
      rw [hs1]
      infer_instance
    exact Etale.of_comp D.1 (pr C C.Q).1
  have e1 : IsFinite D.1 := by
    have : IsFinite (D.1 ≫ (pr C C.Q).1) := by
      rw [hs1]
      infer_instance
    exact IsFinite.of_comp D.1 (pr C C.Q).1
  have e2 : Flat D.1 := inferInstance
  have mono : Mono D.1 := by
    have : Mono (D.1 ≫ (pr C C.Q).1) := by
      rw [hs1]
      infer_instance
    exact mono_of_mono D.1 (pr C C.Q).1
  let G : C.Q ⟶ T C C.Q := D ≫ sg C C.Q
  -- the diagonal and the graph do not meet
  have hG1 : G ≫ pr C C.Q = 𝟙 _ := by rw [Category.assoc, sg, lft_pr, hs]
  have hG2 : G ≫ pq C C.Q = C.g := by rw [Category.assoc, sg, lft_pq, ← Category.assoc, lft_pq, Category.id_comp]
  have hW : IsEmpty ↥(pullback G.1 D.1) := by
    refine C.free _ (pullback.fst G.1 D.1) ?_
    have h1 : pullback.fst G.1 D.1 ≫ G.1 = pullback.snd G.1 D.1 ≫ D.1 := pullback.condition
    have h2 : pullback.fst G.1 D.1 = pullback.snd G.1 D.1 := by
      have := congrArg (fun t => t ≫ (pr C C.Q).1) h1
      simp only [Category.assoc] at this
      rw [hs1, show G.1 ≫ (pr C C.Q).1 = 𝟙 _ from congrArg Subtype.val hG1, Category.comp_id, Category.comp_id] at this
      exact this
    have h3 := congrArg (fun t => t ≫ (pq C C.Q).1) h1
    simp only [Category.assoc] at h3
    rw [show G.1 ≫ (pq C C.Q).1 = C.g.1 from congrArg Subtype.val hG2,
      show D.1 ≫ (pq C C.Q).1 = 𝟙 _ from congrArg Subtype.val (lft_pq C _ _), Category.comp_id, ← h2] at h3
    exact h3
  have := C.et
  have := C.fin
  let E : Sm k :=
    { X := pullback G.1 D.1
      s := pullback.fst G.1 D.1 ≫ C.Q.s
      smooth := inferInstance
      sep := inferInstance
      qc := inferInstance }
  let f' : E ⟶ C.Q := ⟨pullback.fst G.1 D.1, rfl⟩
  let q' : E ⟶ C.Q := ⟨pullback.snd G.1 D.1, by
    change _ = pullback.fst G.1 D.1 ≫ C.Q.s
    have h1 : pullback.fst G.1 D.1 ≫ G.1 = pullback.snd G.1 D.1 ≫ D.1 := pullback.condition
    have a1 : pullback.fst G.1 D.1 ≫ C.Q.s = (pullback.fst G.1 D.1 ≫ G.1) ≫ (T C C.Q).s :=
      (congrArg (fun t => pullback.fst G.1 D.1 ≫ t) G.2.symm).trans (Category.assoc _ _ _).symm
    have a2 : pullback.snd G.1 D.1 ≫ C.Q.s = (pullback.snd G.1 D.1 ≫ D.1) ≫ (T C C.Q).s :=
      (congrArg (fun t => pullback.snd G.1 D.1 ≫ t) D.2.symm).trans (Category.assoc _ _ _).symm
    rw [a1, a2, h1]⟩
  have hc : Cart f' q' G D := IsPullback.of_hasPullback G.1 D.1
  have f1 : IsFinite f'.1 := inferInstanceAs (IsFinite (pullback.fst G.1 D.1))
  have f2 : Flat f'.1 := inferInstanceAs (Flat (pullback.fst G.1 D.1))
  have hE : Subsingleton (H.H i j E) := H.empty i j E hW
  have r1 : H.res i j G (H.tr i j D e1 e2 a) = 0 := by
    rw [H.tr_base i j f' q' G D hc e1 e2 f1 f2, Subsingleton.elim (H.res i j q' a) 0, map_zero]
  have r2 : H.res i j D (H.tr i j D e1 e2 a) = a := by
    have hk : Cart (𝟙 C.Q) (𝟙 C.Q) D D := IsKernelPair.id_of_mono D.1
    rw [H.tr_base i j (𝟙 _) (𝟙 _) D D hk e1 e2 (inferInstanceAs (IsFinite (𝟙 C.Q.X))) (inferInstanceAs (Flat (𝟙 C.Q.X))), H.tr_id, H.res_id]
  refine ⟨⟨H.tr i j D e1 e2 a - inv' C H i j _ (H.tr i j D e1 e2 a), mem_anti.2 (by rw [map_sub, inv_inv, neg_sub])⟩, ?_⟩
  intro h0
  apply ha
  have h1 := congrArg (H.res i j D) h0
  rw [map_zero, map_sub, r2, inv', ← H.res_comp] at h1
  rw [show H.res i j (D ≫ sg C C.Q) (H.tr i j D e1 e2 a) = 0 from r1, sub_zero] at h1
  exact h1
end twist

theorem free_aut {k L : Type} [Field k] [Field L] [Algebra k L] (t : L ≃ₐ[k] L) (ht : t ≠ 1) (W : Scheme.{0})
    (w : W ⟶ Spec (CommRingCat.of L)) (h : w ≫ Spec.map (CommRingCat.ofHom (t : L →+* L)) = w) : IsEmpty W := by
  refine ⟨fun x => ht ?_⟩
  obtain ⟨f, hf⟩ := Spec.map_surjective (W.fromSpecResidueField x ≫ w)
  have h1 : CommRingCat.ofHom (t : L →+* L) ≫ f = f := by
    apply Spec.map_injective
    rw [Spec.map_comp, hf, Category.assoc, h]
  ext a
  have h2 : f.hom (t a) = f.hom a := congrArg (fun g => g.hom a) h1
  exact f.hom.injective h2

theorem mainthm (k L : Type) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [Algebra.IsSeparable k L] (t : L ≃ₐ[k] L)
      (ht : t ≠ 1) (htt : t * t = 1) (H : Theory k) (htriv : ∀ i j x, H.res i j (specAut t) x = x)
      (hne : ∃ i j, ∃ x : H.H i j (specL k L), letI := H.grp i j (specL k L); x ≠ 0) :
      ∃ h : Theory k, (∀ i j, Subsingleton (h.H i j (pt k))) ∧
        ∃ i j, ∃ X : Sm k, ∃ x : h.H i j X, letI := h.grp i j X; x ≠ 0 := by
  let C : Cov k :=
    { Q := specL k L
      et := by
        have h1 : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
        have h2 : Algebra.Etale k L := { finitePresentation := Algebra.FinitePresentation.of_finiteType.1 inferInstance }
        exact HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 h2)
      fin := by
        refine (IsFinite.SpecMap_iff _).2 ?_
        exact RingHom.finite_algebraMap.2 inferInstance
      g := specAut t
      gg := by
        refine Subtype.ext ((Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_id _)))
        ext x
        exact DFunLike.congr_fun htt x
      free := free_aut t ht }
  obtain ⟨i, j, a, ha⟩ := hne
  obtain ⟨x, hx⟩ := tw_ne C H i j a ha
  exact ⟨tw C H, tw_pt C H htriv, i, j, specL k L, x, fun h => hx (congrArg Subtype.val h)⟩

end Aux396373

theorem OMA.solution : type_of% @OMA.S_mo_396373.main := Aux396373.mainthm
