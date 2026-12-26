import OMAStatements.S_mo_135525
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

-- Problem: Subgroups of a group algebraic space
-- Upstream: formal-conjectures statements/mo-135525.lean:0 (declaration OMA.S_mo_135525.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/135525 (mton)
-- Source: https://stacks.math.columbia.edu/tag/025Y (atlas and diagonal conventions)
-- Source: https://stacks.math.columbia.edu/tag/076M (equivalent étale-sheaf convention)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_135525

namespace OMA.P_mo_135525

universe u

private lemma et_eq : et.{u} = @Etale.{u} := by
  ext X Y f
  unfold et
  rw [affineLocally_iff_forall_isAffineOpen, etale_iff]
  rfl

private lemma etSite_eq : etSite.{u} = Scheme.etaleTopology.{u} := by
  unfold etSite
  rw [et_eq]

-- Crux: monicity lets us compute fiber products over H inside G.
-- Thus one can test the atlas condition entirely on schemes over U.
private lemma overMono {C : Type*} [Category* C] {B X Y D E : C}
    {a : B ⟶ X} {b : B ⟶ Y} {x : X ⟶ D} {y : Y ⟶ D} (i : D ⟶ E) [Mono i] :
    IsPullback a b (x ≫ i) (y ≫ i) ↔ IsPullback a b x y := by
  have sq : IsPullback (𝟙 X) x (x ≫ i) i :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp]⟩
  constructor
  · intro h
    have e : a ≫ x = b ≫ y := (cancel_mono i).mp (by
      rw [Category.assoc, Category.assoc, h.w])
    exact IsPullback.of_right (by rw [Category.comp_id]; exact h) e sq
  · intro h
    simpa only [Category.comp_id] using h.paste_horiz sq

variable {S : Scheme.{u}} {G H : (Over S)ᵒᵖ ⥤ GrpCat.{u}}
  {i : Points H ⟶ Points G} {U : Over S} {p : yoneda.obj U ⟶ Points G}

private lemma inheritDiagonal (i : Points H ⟶ Points G) [Mono i]
    (hd : SchemeDiagonal (Points G)) : SchemeDiagonal (Points H) := by
  intro X Y x y
  obtain ⟨B, a, b, h⟩ := hd X Y (x ≫ i) (y ≫ i)
  exact ⟨B, a, b, (overMono i).mp h⟩

-- Start with a chart W of H and use V = W ×_G U.
private lemma testOfSpace (i : Points H ⟶ Points G) [Mono i]
    (hp : Atlas p) (h : GroupSpace H) : ChartTest i p := by
  obtain ⟨W, w, hw⟩ := h.2.2
  obtain ⟨V, f, d, hV, -⟩ := hp W (w ≫ i)
  refine ⟨V, f, ⟨yoneda.map d ≫ w, ?_⟩, ?_⟩
  · rw [Category.assoc, hV.w]
  intro T t ht
  obtain ⟨y, hy⟩ := ht
  obtain ⟨Z, a, b, hZ, hb⟩ := hw T y
  have outer := (overMono i).mpr hZ
  rw [hy] at outer
  obtain ⟨l, hl, hl'⟩ := hV.flip.exists_lift (yoneda.map a)
    (yoneda.map b ≫ yoneda.map t) (by rw [Category.assoc]; exact outer.w)
  obtain ⟨r, hr⟩ := yoneda.map_surjective l
  subst l
  refine ⟨Z, r, b, ?_, hb⟩
  apply IsPullback.of_map_of_faithful yoneda
  exact IsPullback.of_right (by rw [hl]; exact outer) hl' hV.flip

-- For a test scheme T over H, first form B = U ×_G T and then V ×_U B.
private lemma spaceOfTest [Mono i] (hp : Atlas p) (hd : SchemeDiagonal (Points G))
    (hs : Presheaf.IsSheaf (Scheme.etaleTopology.over S) (Points H))
    (ht : ChartTest i p) : GroupSpace H := by
  obtain ⟨V, f, ⟨v, hv⟩, hf⟩ := ht
  rw [← etSite_eq] at hs
  refine ⟨hs, inheritDiagonal i hd, V, v, ?_⟩
  intro T y
  obtain ⟨B, a, b, hB, he, hj⟩ := hp T (y ≫ i)
  have ha : Belongs i p a :=
    ⟨yoneda.map b ≫ y, by rw [Category.assoc, hB.w]⟩
  obtain ⟨Z, c, d, hZ, hd', hd''⟩ := hf B a ha
  refine ⟨Z, c, d ≫ b, (overMono i).mp ?_, ?_⟩
  · rw [hv, Functor.map_comp]
    exact (hZ.map yoneda).paste_vert hB
  · unfold Cover
    rw [et_eq] at he hd' ⊢
    change Etale (d.left ≫ b.left) ∧ AlgebraicGeometry.Surjective (d.left ≫ b.left)
    exact ⟨by infer_instance, by infer_instance⟩

-- The equalizer gives a chart whose pullback on each relevant test is an identity.
private lemma testOfEquations (h : ByEquations i p) : ChartTest i p := by
  obtain ⟨W, a, b, hab⟩ := h
  refine ⟨equalizer a b, equalizer.ι a b, (hab _ _).mpr (equalizer.condition a b), ?_⟩
  intro T t ht
  refine ⟨T, equalizer.lift t ((hab T t).mp ht), 𝟙 T, ?_, ?_⟩
  · exact IsPullback.of_vert_isIso_mono ⟨by rw [equalizer.lift_ι, Category.id_comp]⟩
  · unfold Cover
    rw [et_eq]
    change Etale (𝟙 T.left) ∧ AlgebraicGeometry.Surjective (𝟙 T.left)
    exact ⟨by infer_instance, by infer_instance⟩

end OMA.P_mo_135525

open OMA.P_mo_135525 in
theorem OMA.solution : type_of% @OMA.S_mo_135525.main := by
  intro R _ _ _ G H j i hi hg hs U p hp
  rw [etSite_eq] at hs
  have h : GroupSpace H ↔ ChartTest i p :=
    ⟨testOfSpace i hp, spaceOfTest hp hg.2.1 hs⟩
  exact ⟨h, fun he => h.mpr (testOfEquations he)⟩
