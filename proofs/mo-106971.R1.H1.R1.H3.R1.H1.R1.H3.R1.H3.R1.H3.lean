import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @bigdegenenergy
open OMA.S_mo_106971 CategoryTheory
open scoped Topology Simplicial Classical

namespace OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3

noncomputable section

abbrev SSetCells (S : SSet.{0}) : Type :=
  Σ k : ℕ, Σ _ : S _⦋k⦌, Delta k

abbrev SSetRel (S : SSet.{0}) (a b : SSetCells S) : Prop :=
  ∃ (m k : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌) (u : S _⦋k⦌) (t : Delta m),
    a = ⟨m, S.map f.op u, t⟩ ∧ b = ⟨k, u, stdSimplex.map f.toOrderHom t⟩

abbrev Real (S : SSet.{0}) : Type := Quot (SSetRel S)

def realMap {A B : SSet.{0}} (φ : A ⟶ B) : C(Real A, Real B) :=
  ⟨Quot.map (fun c => ⟨c.1, φ.app _ c.2.1, c.2.2⟩) (by
    rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
    exact ⟨m, k, f, φ.app _ u, t,
      congrArg (fun x => (⟨m, x, t⟩ : SSetCells B)) (ConcreteCategory.congr_hom (φ.naturality f.op) u),
      rfl⟩),
    continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
      change Continuous fun t : Delta k => (⟨k, φ.app _ u, t⟩ : SSetCells B)
      exact continuous_sigmaMk.comp (continuous_sigmaMk (i := φ.app _ u)))⟩

lemma realMap_id (A : SSet.{0}) (x : Real A) : realMap (𝟙 A) x = x :=
  Quot.inductionOn x fun _ => rfl

lemma realMap_comp {A B C : SSet.{0}} (φ : A ⟶ B) (ψ : B ⟶ C) (x : Real A) :
    realMap (φ ≫ ψ) x = realMap ψ (realMap φ x) :=
  Quot.inductionOn x fun _ => rfl

def realHomeoOfIso {A B : SSet.{0}} (e : A ≅ B) : Real A ≃ₜ Real B where
  toFun := realMap e.hom
  invFun := realMap e.inv
  left_inv x := by rw [← realMap_comp, e.hom_inv_id, realMap_id]
  right_inv y := by rw [← realMap_comp, e.inv_hom_id, realMap_id]
  continuous_toFun := (realMap e.hom).continuous
  continuous_invFun := (realMap e.inv).continuous

abbrev IntDelta (k : ℕ) := {t : Delta k // ∀ i : Fin (k + 1), 0 < t.val i}
abbrev BoundDelta (k : ℕ) := {t : Delta k // ∃ i : Fin (k + 1), t.val i = 0}

lemma map_apply_val {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (t : Delta m) (j : Fin (k + 1)) :
    (stdSimplex.map f t).val j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), t.val i := by
  change FunOnFinite.linearMap ℝ ℝ f t.val j = _
  rw [FunOnFinite.linearMap_apply_apply]

lemma map_injective_apply {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (hf : Function.Injective f)
    (t : Delta m) (i : Fin (m + 1)) :
    (stdSimplex.map f t).val (f i) = t.val i := by
  rw [map_apply_val]
  have hfilt : Finset.univ.filter (fun x => f x = f i) = {i} := by
    ext x; simp [hf.eq_iff]
  rw [hfilt, Finset.sum_singleton]

lemma map_apply_eq_zero_of_notMem_range {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1))
    (t : Delta m) (j : Fin (k + 1)) (hj : j ∉ Set.range f) :
    (stdSimplex.map f t).val j = 0 := by
  rw [map_apply_val]
  have hfilt : Finset.univ.filter (fun x => f x = j) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h; exact hj ⟨x, h⟩
  rw [hfilt, Finset.sum_empty]

lemma map_pos_iff {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (t : Delta m) (j : Fin (k + 1)) :
    0 < (stdSimplex.map f t).val j ↔ ∃ i : Fin (m + 1), f i = j ∧ 0 < t.val i := by
  rw [map_apply_val]
  constructor
  · intro h
    obtain ⟨i, hi, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h)
    rw [Finset.mem_filter] at hi
    exact ⟨i, hi.2, lt_of_le_of_ne (t.property.1 i) (Ne.symm hpos)⟩
  · rintro ⟨i, rfl, hpos⟩
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun x _ => t.property.1 x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))

lemma map_intDelta_of_epi {m k : ℕ} (f : ⦋m⦌ ⟶ ⦋k⦌) [hf : Epi f] (t : IntDelta m) :
    ∀ j : Fin (k + 1), 0 < (stdSimplex.map f.toOrderHom t.val).val j := by
  intro j
  obtain ⟨i, hi⟩ := SimplexCategory.epi_iff_surjective.mp hf j
  exact (map_pos_iff f.toOrderHom t.val j).mpr ⟨i, hi, t.property i⟩

def suppFinset {k : ℕ} (t : Delta k) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun i => 0 < t.val i)

lemma suppFinset_nonempty {k : ℕ} (t : Delta k) : (suppFinset t).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ i : Fin (k + 1), t.val i = 0 := by
    intro i
    have hi : i ∉ suppFinset t := h ▸ Finset.notMem_empty i
    simp only [suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (t.property.1 i)
  have hsum : ∑ i : Fin (k + 1), t.val i = 0 := Finset.sum_eq_zero fun i _ => hzero i
  linarith [t.property.2]

def faceInclusion {k : ℕ} (J : Finset (Fin (k + 1))) (hJ : J.Nonempty) :
    ⦋J.card - 1⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk (J.orderEmbOfFin (Nat.sub_add_cancel hJ.card_pos).symm).toOrderHom

lemma faceInclusion_mono {k : ℕ} (J : Finset (Fin (k + 1))) (hJ : J.Nonempty) :
    Mono (faceInclusion J hJ) := by
  rw [SimplexCategory.mono_iff_injective]
  exact (J.orderEmbOfFin (Nat.sub_add_cancel hJ.card_pos).symm).injective

lemma faceInclusion_injective {k : ℕ} (J : Finset (Fin (k + 1))) (hJ : J.Nonempty) :
    Function.Injective (faceInclusion J hJ).toOrderHom :=
  (J.orderEmbOfFin (Nat.sub_add_cancel hJ.card_pos).symm).injective

lemma range_faceInclusion {k : ℕ} (J : Finset (Fin (k + 1))) (hJ : J.Nonempty) :
    Set.range (faceInclusion J hJ).toOrderHom = (J : Set (Fin (k + 1))) :=
  Finset.range_orderEmbOfFin J (Nat.sub_add_cancel hJ.card_pos).symm

abbrev suppDim {k : ℕ} (t : Delta k) : ℕ := (suppFinset t).card - 1

abbrev suppMap {k : ℕ} (t : Delta k) : ⦋suppDim t⦌ ⟶ ⦋k⦌ :=
  faceInclusion (suppFinset t) (suppFinset_nonempty t)

def suppPt {k : ℕ} (t : Delta k) : IntDelta (suppDim t) :=
  ⟨⟨fun i => t.val ((suppMap t).toOrderHom i),
    ⟨fun i => t.property.1 _, by
      have h1 : ∑ i : Fin (suppDim t + 1), t.val ((suppMap t).toOrderHom i) =
          ∑ j ∈ suppFinset t, t.val j := by
        refine Finset.sum_bij (fun i _ => (suppMap t).toOrderHom i) ?_ ?_ ?_ ?_
        · intro i _
          have : (suppMap t).toOrderHom i ∈ Set.range (suppMap t).toOrderHom := ⟨i, rfl⟩
          rw [range_faceInclusion] at this; exact this
        · intro i₁ _ i₂ _ h
          exact faceInclusion_injective _ _ h
        · intro j hj
          have : j ∈ Set.range (suppMap t).toOrderHom := by
            rw [range_faceInclusion]; exact hj
          obtain ⟨i, hi⟩ := this
          exact ⟨i, Finset.mem_univ i, hi⟩
        · intro _ _; rfl
      rw [h1]
      have h2 : ∑ j ∈ suppFinset t, t.val j = ∑ j : Fin (k + 1), t.val j := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        simp only [suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact le_antisymm hj (t.property.1 j)
      rw [h2, t.property.2]⟩⟩,
    fun i => by
      have : (suppMap t).toOrderHom i ∈ Set.range (suppMap t).toOrderHom := ⟨i, rfl⟩
      rw [range_faceInclusion] at this
      exact (Finset.mem_filter.mp this).2⟩

lemma map_suppMap_suppPt {k : ℕ} (t : Delta k) :
    stdSimplex.map (suppMap t).toOrderHom (suppPt t).val = t := by
  apply Subtype.ext; funext j
  by_cases hj : j ∈ suppFinset t
  · have : j ∈ Set.range (suppMap t).toOrderHom := by
      rw [range_faceInclusion]; exact hj
    obtain ⟨i, rfl⟩ := this
    exact map_injective_apply _ (faceInclusion_injective _ _) _ i
  · have hnot : j ∉ Set.range (suppMap t).toOrderHom := by
      rw [range_faceInclusion]; exact hj
    rw [map_apply_eq_zero_of_notMem_range _ _ _ hnot]
    simp only [suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact (le_antisymm hj (t.property.1 j)).symm

lemma mono_eq_of_range_eq {p₁ p₂ k : ℕ} (ι₁ : ⦋p₁⦌ ⟶ ⦋k⦌) (ι₂ : ⦋p₂⦌ ⟶ ⦋k⦌)
    [Mono ι₁] [Mono ι₂] (hr : Set.range ι₁.toOrderHom = Set.range ι₂.toOrderHom) :
    ∃ h : p₁ = p₂, ι₁ = eqToHom (by rw [h]) ≫ ι₂ := by
  have hinj₁ : Function.Injective ι₁.toOrderHom := SimplexCategory.mono_iff_injective.mp inferInstance
  have hinj₂ : Function.Injective ι₂.toOrderHom := SimplexCategory.mono_iff_injective.mp inferInstance
  have himg : Finset.univ.image ι₁.toOrderHom = Finset.univ.image ι₂.toOrderHom := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp hr j
  have hcard : p₁ + 1 = p₂ + 1 := by
    have c1 := Finset.card_image_of_injective Finset.univ hinj₁
    have c2 := Finset.card_image_of_injective Finset.univ hinj₂
    simp only [Finset.card_univ, Fintype.card_fin] at c1 c2
    rw [← c1, ← c2, himg]
  have hp : p₁ = p₂ := Nat.succ.inj hcard
  subst hp
  refine ⟨rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp]
  have hs₁ : StrictMono ι₁.toOrderHom := ι₁.toOrderHom.monotone.strictMono_of_injective hinj₁
  have hs₂ : StrictMono ι₂.toOrderHom := ι₂.toOrderHom.monotone.strictMono_of_injective hinj₂
  have hfun : (ι₁.toOrderHom : Fin (p₁ + 1) → Fin (k + 1)) = ι₂.toOrderHom :=
    (StrictMono.range_inj hs₁ hs₂).mp hr
  apply SimplexCategory.Hom.ext; ext i
  exact congrArg Fin.val (congrFun hfun i)

abbrev CanonPt (S : SSet.{0}) : Type :=
  Σ m : ℕ, (S.nonDegenerate m) × IntDelta m

def IsCanonRep {S : SSet.{0}} (c : SSetCells S) (z : CanonPt S) : Prop :=
  ∃ (p : ℕ) (ι : ⦋p⦌ ⟶ ⦋c.1⦌) (_ : Mono ι) (t' : IntDelta p)
    (σ : ⦋p⦌ ⟶ ⦋z.1⦌) (_ : Epi σ),
    stdSimplex.map ι.toOrderHom t'.val = c.2.2 ∧
    S.map ι.op c.2.1 = S.map σ.op z.2.1.val ∧
    stdSimplex.map σ.toOrderHom t'.val = z.2.2.val

lemma exists_isCanonRep {S : SSet.{0}} (c : SSetCells S) : ∃ z, IsCanonRep c z := by
  let ι := suppMap c.2.2
  have hι : Mono ι := faceInclusion_mono _ _
  let t' := suppPt c.2.2
  obtain ⟨m, σ, hσ, v, hv⟩ := S.exists_nonDegenerate (S.map ι.op c.2.1)
  exact ⟨⟨m, v, ⟨stdSimplex.map σ.toOrderHom t'.val, @map_intDelta_of_epi _ _ σ hσ t'⟩⟩,
    suppDim c.2.2, ι, hι, t', σ, hσ, map_suppMap_suppPt c.2.2, hv, rfl⟩

lemma isCanonRep_unique {S : SSet.{0}} {c : SSetCells S} {z₁ z₂ : CanonPt S}
    (h₁ : IsCanonRep c z₁) (h₂ : IsCanonRep c z₂) : z₁ = z₂ := by
  rcases z₁ with ⟨m₁, v₁, s₁⟩
  rcases z₂ with ⟨m₂, v₂, s₂⟩
  rcases h₁ with ⟨p₁, ι₁, hι₁, t₁, σ₁, hσ₁, ht₁, hu₁, hs₁⟩
  rcases h₂ with ⟨p₂, ι₂, hι₂, t₂, σ₂, hσ₂, ht₂, hu₂, hs₂⟩
  have hrange : Set.range ι₁.toOrderHom = Set.range ι₂.toOrderHom := by
    ext j
    have r1 : 0 < c.2.2.val j ↔ j ∈ Set.range ι₁.toOrderHom := by
      rw [← ht₁, map_pos_iff]
      exact ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi, t₁.property i⟩⟩
    have r2 : 0 < c.2.2.val j ↔ j ∈ Set.range ι₂.toOrderHom := by
      rw [← ht₂, map_pos_iff]
      exact ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi, t₂.property i⟩⟩
    exact r1.symm.trans r2
  obtain ⟨hp, hι⟩ := @mono_eq_of_range_eq p₁ p₂ c.1 ι₁ ι₂ hι₁ hι₂ hrange
  subst hp
  simp only [eqToHom_refl, Category.id_comp] at hι
  subst hι
  have ht_eq : t₁ = t₂ := by
    apply Subtype.ext; apply Subtype.ext; funext i
    have hinj := SimplexCategory.mono_iff_injective.mp hι₁
    have h := congrArg (fun x : Delta c.1 => x.val (ι₁.toOrderHom i)) (ht₁.trans ht₂.symm)
    simpa only [map_injective_apply _ hinj] using h
  subst ht_eq
  have hm : m₁ = m₂ := @SSet.unique_nonDegenerate_dim S p₁ (S.map ι₁.op c.2.1) m₁ m₂ σ₁ hσ₁ v₁ hu₁ σ₂ hσ₂ v₂ hu₂
  subst hm
  have hv : v₁ = v₂ := @SSet.unique_nonDegenerate_simplex S p₁ (S.map ι₁.op c.2.1) m₁ σ₁ hσ₁ v₁ hu₁ σ₂ v₂ hu₂
  have hσ : σ₁ = σ₂ := @SSet.unique_nonDegenerate_map S p₁ (S.map ι₁.op c.2.1) m₁ σ₁ hσ₁ v₁ hu₁ σ₂ v₂ hu₂
  subst hv; subst hσ
  have hs : s₁ = s₂ := Subtype.ext (hs₁.symm.trans hs₂)
  subst hs
  rfl

def canonCell {S : SSet.{0}} (c : SSetCells S) : CanonPt S :=
  (exists_isCanonRep c).choose

lemma canonCell_spec {S : SSet.{0}} (c : SSetCells S) : IsCanonRep c (canonCell c) :=
  (exists_isCanonRep c).choose_spec

lemma canonCell_eq_of_isCanonRep {S : SSet.{0}} {c : SSetCells S} {z : CanonPt S}
    (h : IsCanonRep c z) : canonCell c = z :=
  isCanonRep_unique (canonCell_spec c) h

lemma canonCell_eq_of_rel {S : SSet.{0}} {a b : SSetCells S} (h : SSetRel S a b) :
    canonCell a = canonCell b := by
  rcases h with ⟨m, k, f, u, t, rfl, rfl⟩
  let pa := suppDim t
  let ιa : ⦋pa⦌ ⟶ ⦋m⦌ := suppMap t
  have hιa : Mono ιa := faceInclusion_mono _ _
  let ta : IntDelta pa := suppPt t
  have hta : stdSimplex.map ιa.toOrderHom ta.val = t := map_suppMap_suppPt t
  let g : ⦋pa⦌ ⟶ ⦋k⦌ := ιa ≫ f
  let pb : ℕ := (Limits.image g).len
  let e : ⦋pa⦌ ⟶ ⦋pb⦌ := Limits.factorThruImage g
  let ιb : ⦋pb⦌ ⟶ ⦋k⦌ := Limits.image.ι g
  have he : Epi e := inferInstance
  have hιb : Mono ιb := inferInstance
  have hfac : e ≫ ιb = g := Limits.image.fac g
  obtain ⟨d, σb, hσb, v, hv⟩ := S.exists_nonDegenerate (S.map ιb.op u)
  let tb : IntDelta pb := ⟨stdSimplex.map e.toOrderHom ta.val, @map_intDelta_of_epi pa pb e he ta⟩
  have htb : stdSimplex.map ιb.toOrderHom tb.val = stdSimplex.map f.toOrderHom t := by
    change stdSimplex.map ιb.toOrderHom (stdSimplex.map e.toOrderHom ta.val) = _
    rw [stdSimplex.map_comp_apply, ← hta, stdSimplex.map_comp_apply]
    have heq : (ιb.toOrderHom : Fin (pb + 1) → Fin (k + 1)) ∘ e.toOrderHom =
        (f.toOrderHom : Fin (m + 1) → Fin (k + 1)) ∘ ιa.toOrderHom := by
      funext i
      exact SimplexCategory.congr_toOrderHom_apply hfac i
    exact congrArg (fun fn => stdSimplex.map fn ta.val) heq
  have hua : S.map ιa.op (S.map f.op u) = S.map (e ≫ σb).op v.val := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    change S.map g.op u = _
    rw [← hfac, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hv,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  have heσb : Epi (e ≫ σb) := @epi_comp _ _ _ _ _ e he σb hσb
  let z : CanonPt S := ⟨d, v, ⟨stdSimplex.map σb.toOrderHom tb.val, @map_intDelta_of_epi pb d σb hσb tb⟩⟩
  have hza : IsCanonRep ⟨m, S.map f.op u, t⟩ z := by
    refine ⟨pa, ιa, hιa, ta, e ≫ σb, heσb, hta, hua, ?_⟩
    change stdSimplex.map (e ≫ σb).toOrderHom ta.val =
      stdSimplex.map σb.toOrderHom (stdSimplex.map e.toOrderHom ta.val)
    rw [stdSimplex.map_comp_apply]; rfl
  have hzb : IsCanonRep ⟨k, u, stdSimplex.map f.toOrderHom t⟩ z :=
    ⟨pb, ιb, hιb, tb, σb, hσb, htb, hv, rfl⟩
  rw [canonCell_eq_of_isCanonRep hza, canonCell_eq_of_isCanonRep hzb]

def canon {S : SSet.{0}} : Real S → CanonPt S :=
  Quot.lift canonCell (fun _ _ h => canonCell_eq_of_rel h)

def ofCanon {S : SSet.{0}} (z : CanonPt S) : Real S :=
  Quot.mk (SSetRel S) ⟨z.1, z.2.1.val, z.2.2.val⟩

lemma ofCanon_canon {S : SSet.{0}} (x : Real S) : ofCanon (canon x) = x := by
  refine Quot.inductionOn x fun c => ?_
  change ofCanon (canonCell c) = Quot.mk (SSetRel S) c
  rcases hcz : canonCell c with ⟨m, v, s⟩
  have hspec : IsCanonRep c ⟨m, v, s⟩ := hcz ▸ canonCell_spec c
  rcases hspec with ⟨p, ι, _, t', σ, _, ht, hu, hs⟩
  dsimp only [ofCanon]
  have step1 : Quot.mk (SSetRel S) ⟨p, S.map σ.op v.val, t'.val⟩ =
      Quot.mk (SSetRel S) ⟨m, v.val, stdSimplex.map σ.toOrderHom t'.val⟩ :=
    Quot.sound ⟨p, m, σ, v.val, t'.val, rfl, rfl⟩
  have step2 : Quot.mk (SSetRel S) ⟨p, S.map ι.op c.2.1, t'.val⟩ =
      Quot.mk (SSetRel S) ⟨c.1, c.2.1, stdSimplex.map ι.toOrderHom t'.val⟩ :=
    Quot.sound ⟨p, c.1, ι, c.2.1, t'.val, rfl, rfl⟩
  rw [← hs, ← step1, ← hu, step2, ht]

lemma canon_ofCanon {S : SSet.{0}} (z : CanonPt S) : canon (ofCanon z) = z := by
  rcases z with ⟨m, v, t⟩
  change canonCell ⟨m, v.val, t.val⟩ = ⟨m, v, t⟩
  exact canonCell_eq_of_isCanonRep
    ⟨m, 𝟙 ⦋m⦌, inferInstance, t, 𝟙 ⦋m⦌, inferInstance,
      by simp [stdSimplex.map_id_apply], by simp, by simp [stdSimplex.map_id_apply]⟩

def canonEquiv (S : SSet.{0}) : Real S ≃ CanonPt S where
  toFun := canon
  invFun := ofCanon
  left_inv := ofCanon_canon
  right_inv := canon_ofCanon

lemma canon_realMap_of_intDelta {A B : SSet.{0}} (φ : A ⟶ B) {m : ℕ}
    (u : A _⦋m⦌) (t : IntDelta m) :
    ∃ (d : ℕ) (σ : ⦋m⦌ ⟶ ⦋d⦌) (_ : Epi σ) (v : B.nonDegenerate d),
      φ.app _ u = B.map σ.op v.val ∧
      canon (realMap φ (Quot.mk (SSetRel A) ⟨m, u, t.val⟩)) =
        ⟨d, v, ⟨stdSimplex.map σ.toOrderHom t.val, @map_intDelta_of_epi m d σ ‹_› t⟩⟩ := by
  obtain ⟨d, σ, hσ, v, hv⟩ := B.exists_nonDegenerate (φ.app _ u)
  refine ⟨d, σ, hσ, v, hv, ?_⟩
  change canonCell ⟨m, φ.app _ u, t.val⟩ = _
  exact canonCell_eq_of_isCanonRep
    ⟨m, 𝟙 ⦋m⦌, inferInstance, t, σ, hσ, by simp [stdSimplex.map_id_apply], by simpa using hv, rfl⟩

lemma canon_realMap_subcomplex {S : SSet.{0}} (A : S.Subcomplex) (x : Real A) :
    canon (realMap A.ι x) =
      ⟨(canon x).1, ⟨(canon x).2.1.val.val, (A.mem_nonDegenerate_iff _).mp (canon x).2.1.property⟩,
        (canon x).2.2⟩ := by
  refine Quot.inductionOn x fun c => ?_
  change canonCell ⟨c.1, c.2.1.val, c.2.2⟩ =
    ⟨(canonCell c).1, ⟨(canonCell c).2.1.val.val, (A.mem_nonDegenerate_iff _).mp (canonCell c).2.1.property⟩,
      (canonCell c).2.2⟩
  have hspec := canonCell_spec c
  generalize canonCell c = z at hspec ⊢
  rcases z with ⟨m, v, s⟩
  rcases hspec with ⟨p, ι, hι, t', σ, hσ, ht, hu, hs⟩
  have hu' : S.map ι.op c.2.1.val = S.map σ.op v.val.val := congrArg Subtype.val hu
  let z' : CanonPt S := ⟨m, ⟨v.val.val, (A.mem_nonDegenerate_iff _).mp v.property⟩, s⟩
  exact canonCell_eq_of_isCanonRep ⟨p, ι, hι, t', σ, hσ, ht, hu', hs⟩

lemma realMap_subcomplex_isClosedEmbedding {S : SSet.{0}} (A : S.Subcomplex) :
    Topology.IsClosedEmbedding (realMap A.ι) := by
  have hinj : Function.Injective (realMap A.ι) := by
    intro x₁ x₂ hx
    apply (canonEquiv A).injective
    have heq := (canon_realMap_subcomplex A x₁).symm.trans
      ((congrArg canon hx).trans (canon_realMap_subcomplex A x₂))
    cases hx1 : canon x₁ with | mk m₁ p₁ =>
    cases hx2 : canon x₂ with | mk m₂ p₂ =>
    rw [hx1, hx2] at heq
    have hm : m₁ = m₂ := congrArg Sigma.fst heq
    subst hm
    have hp := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hv : p₁.1 = p₂.1 := Subtype.ext (Subtype.ext (congrArg (fun q => q.1.val) hp))
    have ht : p₁.2 = p₂.2 := congrArg (fun q => q.2) hp
    change canon x₁ = canon x₂
    rw [hx1, hx2, Prod.ext hv ht]
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (realMap A.ι).continuous hinj ?_
  intro K hK
  rw [isClosed_coinduced, isClosed_sigma_iff]
  intro k
  rw [isClosed_sigma_iff]
  intro u
  change IsClosed ((fun t : Delta k => Quot.mk (SSetRel S) ⟨k, u, t⟩) ⁻¹' ((realMap A.ι) '' K))
  let goodJ : Set (Finset (Fin (k + 1))) :=
    {J | ∃ hJ : J.Nonempty, S.map (faceInclusion J hJ).op u ∈ A.obj _}
  have hpre : (fun t : Delta k => Quot.mk (SSetRel S) ⟨k, u, t⟩) ⁻¹' ((realMap A.ι) '' K) =
      ⋃ J : goodJ,
        let hJ : J.val.Nonempty := J.property.1
        let huJ : S.map (faceInclusion J.val hJ).op u ∈ A.obj _ := J.property.2
        (stdSimplex.map (faceInclusion J.val hJ).toOrderHom) ''
          Set.ofPred (fun s : Delta (J.val.card - 1) =>
            Quot.mk (SSetRel A) ⟨J.val.card - 1, ⟨S.map (faceInclusion J.val hJ).op u, huJ⟩, s⟩ ∈ K) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hxK, hx⟩
      let J := suppFinset t
      have hJ : J.Nonempty := suppFinset_nonempty t
      let ι := faceInclusion J hJ
      let s := suppPt t
      obtain ⟨m, σ, hσ, v, hv⟩ := S.exists_nonDegenerate (S.map ι.op u)
      let zt : CanonPt S := ⟨m, v, ⟨stdSimplex.map σ.toOrderHom s.val, @map_intDelta_of_epi _ _ σ hσ s⟩⟩
      have hct : canon (Quot.mk (SSetRel S) ⟨k, u, t⟩) = zt :=
        canonCell_eq_of_isCanonRep ⟨J.card - 1, ι, faceInclusion_mono J hJ, s, σ, hσ,
          map_suppMap_suppPt t, hv, rfl⟩
      have heq := hct.symm.trans ((congrArg canon hx.symm).trans (canon_realMap_subcomplex A x))
      have hm : m = (canon x).1 := congrArg Sigma.fst heq
      have hv_mem : v.val ∈ A.obj (Opposite.op ⦋m⦌) := by
        cases hcx : canon x with | mk m' p' =>
        rw [hcx] at heq hm
        subst hm
        have hp := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        have hv_eq : v.val = p'.1.val.val := congrArg (fun q => q.1.val) hp
        rw [hv_eq]; exact p'.1.val.property
      have huJ : S.map ι.op u ∈ A.obj _ := by
        rw [hv]; exact A.map σ.op hv_mem
      refine ⟨⟨J, hJ, huJ⟩, s.val, ?_, map_suppMap_suppPt t⟩
      have hrel : realMap A.ι (Quot.mk (SSetRel A) ⟨J.card - 1, ⟨S.map ι.op u, huJ⟩, s.val⟩) =
          Quot.mk (SSetRel S) ⟨k, u, t⟩ := by
        change Quot.mk (SSetRel S) ⟨J.card - 1, S.map ι.op u, s.val⟩ = _
        exact (Quot.sound ⟨J.card - 1, k, ι, u, s.val, rfl, rfl⟩).trans
          (congrArg (fun t' : Delta k => Quot.mk (SSetRel S) ⟨k, u, t'⟩) (map_suppMap_suppPt t))
      have hx_eq : Quot.mk (SSetRel A) ⟨J.card - 1, ⟨S.map ι.op u, huJ⟩, s.val⟩ = x :=
        hinj (hrel.trans hx.symm)
      rwa [hx_eq]
    · rintro ⟨⟨J, hJ, huJ⟩, s, hsK, rfl⟩
      refine ⟨Quot.mk (SSetRel A) ⟨J.card - 1, ⟨S.map (faceInclusion J hJ).op u, huJ⟩, s⟩, hsK, ?_⟩
      exact Quot.sound ⟨J.card - 1, k, faceInclusion J hJ, u, s, rfl, rfl⟩
  rw [hpre]
  refine isClosed_iUnion_of_finite fun J => ?_
  have hK' : IsClosed (Set.ofPred (fun s : Delta (J.val.card - 1) =>
      Quot.mk (SSetRel A) ⟨J.val.card - 1, ⟨S.map (faceInclusion J.val J.property.1).op u, J.property.2⟩, s⟩ ∈ K)) := by
    have hcont : Continuous fun s : Delta (J.val.card - 1) =>
        Quot.mk (SSetRel A) ⟨J.val.card - 1, ⟨S.map (faceInclusion J.val J.property.1).op u, J.property.2⟩, s⟩ :=
      continuous_quot_mk.comp (continuous_sigmaMk.comp
        (continuous_sigmaMk (i := (⟨S.map (faceInclusion J.val J.property.1).op u, J.property.2⟩ : A _⦋J.val.card - 1⦌))))
    exact hK.preimage hcont
  exact (hK'.isCompact.image (stdSimplex.continuous_map _)).isClosed

lemma realMap_mono_isClosedEmbedding {A B : SSet.{0}} (φ : A ⟶ B) [Mono φ] :
    Topology.IsClosedEmbedding (realMap φ) := by
  have heq : (realMap φ : Real A → Real B) =
      (realMap (SSet.Subcomplex.range φ).ι) ∘ (realHomeoOfIso (asIso (SSet.Subcomplex.toRange φ))) := by
    funext x
    change realMap φ x = realMap (SSet.Subcomplex.range φ).ι (realMap (SSet.Subcomplex.toRange φ) x)
    rw [← realMap_comp, SSet.Subcomplex.toRange_ι]
  rw [heq]
  exact (realMap_subcomplex_isClosedEmbedding _).comp (realHomeoOfIso _).isClosedEmbedding

lemma mem_range_realMap_subcomplex_iff {S : SSet.{0}} (A : S.Subcomplex) (x : Real S) :
    x ∈ Set.range (realMap A.ι) ↔ (canon x).2.1.val ∈ A.obj (Opposite.op ⦋(canon x).1⦌) := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [canon_realMap_subcomplex]
    exact (canon y).2.1.val.property
  · intro hx
    rcases hcx : canon x with ⟨m, v, t⟩
    rw [hcx] at hx
    let vA : A.toSSet.nonDegenerate m := ⟨⟨v.val, hx⟩, (A.mem_nonDegenerate_iff _).mpr v.property⟩
    refine ⟨ofCanon ⟨m, vA, t⟩, ?_⟩
    rw [← ofCanon_canon x, hcx]
    rfl

lemma realMap_preimage_iff {M B : SSet.{0}} (q : M ⟶ B) (A : B.Subcomplex) (z : Real M) :
    realMap q z ∈ Set.range (realMap A.ι) ↔ z ∈ Set.range (realMap (A.preimage q).ι) := by
  constructor
  · intro h
    rw [mem_range_realMap_subcomplex_iff]
    rcases hcz : canon z with ⟨m, v, t⟩
    have hz : z = Quot.mk (SSetRel M) ⟨m, v.val, t.val⟩ := by rw [← ofCanon_canon z, hcz]; rfl
    obtain ⟨d, σ, hσ, u, hu, hc⟩ := canon_realMap_of_intDelta q v.val t
    rw [← hz] at hc
    rw [mem_range_realMap_subcomplex_iff, hc] at h
    change q.app _ v.val ∈ A.obj _
    rw [hu]
    exact A.map σ.op h
  · rintro ⟨y, rfl⟩
    refine Quot.inductionOn y fun ⟨m, ⟨u, hu⟩, t⟩ => ?_
    refine ⟨Quot.mk (SSetRel A) ⟨m, ⟨q.app _ u, hu⟩, t⟩, rfl⟩

def realDeltaHomeo (k : ℕ) : Real Δ[k] ≃ₜ Delta k where
  toFun := Quot.lift (fun c => stdSimplex.map (SSet.stdSimplex.asOrderHom c.2.1) c.2.2) (by
    rintro _ _ ⟨m, n, f, u, t, rfl, rfl⟩
    change stdSimplex.map (SSet.stdSimplex.asOrderHom (Δ[k].map f.op u)) t =
      stdSimplex.map (SSet.stdSimplex.asOrderHom u) (stdSimplex.map f.toOrderHom t)
    rw [stdSimplex.map_comp_apply]
    rfl)
  invFun t := Quot.mk (SSetRel Δ[k]) ⟨k, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌), t⟩
  left_inv z := by
    refine Quot.inductionOn z fun ⟨m, u, t⟩ => ?_
    change Quot.mk (SSetRel Δ[k]) ⟨k, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌),
      stdSimplex.map (SSet.stdSimplex.asOrderHom u) t⟩ = Quot.mk (SSetRel Δ[k]) ⟨m, u, t⟩
    let f : ⦋m⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv u
    have hmap : Δ[k].map f.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) = u := by
      apply SSet.stdSimplex.objEquiv.injective
      change f ≫ 𝟙 ⦋k⦌ = SSet.stdSimplex.objEquiv u
      simp [f]
    exact (Quot.sound ⟨m, k, f, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌), t,
      congrArg (fun x => (⟨m, x, t⟩ : SSetCells Δ[k])) hmap.symm, rfl⟩).symm
  right_inv t := by
    change stdSimplex.map (SSet.stdSimplex.asOrderHom (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))) t = t
    exact stdSimplex.map_id_apply t
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u =>
    stdSimplex.continuous_map (SSet.stdSimplex.asOrderHom u))
  continuous_invFun := continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_sigmaMk (i := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))))

lemma realDeltaHomeo_symm_apply_boundary (k : ℕ) (t : Delta k) :
    (realDeltaHomeo k).symm t ∈ Set.range (realMap (∂Δ[k]).ι) ↔ ∃ i : Fin (k + 1), t.val i = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have hEq := congrArg (realDeltaHomeo k) hx
    rw [(realDeltaHomeo k).apply_symm_apply] at hEq
    rw [← hEq]
    refine Quot.inductionOn x fun ⟨m, ⟨u, hu⟩, s⟩ => ?_
    change ∃ i : Fin (k + 1), (stdSimplex.map (SSet.stdSimplex.asOrderHom u) s).val i = 0
    have hns : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom u) := hu
    dsimp only [Function.Surjective] at hns
    push Not at hns
    obtain ⟨j, hj⟩ := hns
    exact ⟨j, map_apply_eq_zero_of_notMem_range _ s j (fun ⟨i, hi⟩ => hj i hi)⟩
  · rintro ⟨j, hj⟩
    let J := suppFinset t
    have hJ : J.Nonempty := suppFinset_nonempty t
    let ι := faceInclusion J hJ
    let s := suppPt t
    have hjnot : j ∉ Set.range ι.toOrderHom := by
      rw [range_faceInclusion, Finset.mem_coe]
      simp [J, suppFinset, hj]
    let u : Δ[k] _⦋J.card - 1⦌ := SSet.stdSimplex.objEquiv.symm ι
    have hu : u ∈ (∂Δ[k]).obj (Opposite.op ⦋J.card - 1⦌) := by
      change ¬ Function.Surjective (SSet.stdSimplex.asOrderHom u)
      intro hsurj
      exact hjnot (hsurj j)
    refine ⟨Quot.mk (SSetRel (∂Δ[k])) ⟨J.card - 1, ⟨u, hu⟩, s.val⟩, ?_⟩
    apply (realDeltaHomeo k).injective
    rw [(realDeltaHomeo k).apply_symm_apply]
    exact map_suppMap_suppPt t

def realBoundaryHomeo (k : ℕ) : Real (∂Δ[k]) ≃ₜ BoundDelta k := by
  have hemb : Topology.IsClosedEmbedding ((realDeltaHomeo k) ∘ (realMap (∂Δ[k]).ι)) :=
    (realDeltaHomeo k).isClosedEmbedding.comp (realMap_subcomplex_isClosedEmbedding _)
  let f : Real (∂Δ[k]) → BoundDelta k := fun x =>
    ⟨realDeltaHomeo k (realMap (∂Δ[k]).ι x), by
      rw [← realDeltaHomeo_symm_apply_boundary, (realDeltaHomeo k).symm_apply_apply]
      exact ⟨x, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x₁ x₂ h => hemb.injective (congrArg Subtype.val h), fun ⟨t, ht⟩ => ?_⟩
    obtain ⟨x, hx⟩ := (realDeltaHomeo_symm_apply_boundary k t).mpr ht
    refine ⟨x, Subtype.ext ?_⟩
    have := congrArg (realDeltaHomeo k) hx
    rwa [(realDeltaHomeo k).apply_symm_apply] at this
  have hsub_ind : Topology.IsInducing (Subtype.val : BoundDelta k → Delta k) := ⟨rfl⟩
  have hf_ind : Topology.IsInducing f := hsub_ind.of_comp_iff.mp hemb.isInducing
  exact (Equiv.ofBijective f hf_bij).toHomeomorphOfIsInducing hf_ind

lemma realBoundaryHomeo_val (k : ℕ) (x : Real (∂Δ[k])) :
    (realBoundaryHomeo k x).val = realDeltaHomeo k (realMap (∂Δ[k]).ι x) := rfl

lemma realMap_boundary_symm (k : ℕ) (t : BoundDelta k) :
    realMap (∂Δ[k]).ι ((realBoundaryHomeo k).symm t) = (realDeltaHomeo k).symm t.val := by
  apply (realDeltaHomeo k).injective
  rw [(realDeltaHomeo k).apply_symm_apply, ← realBoundaryHomeo_val, (realBoundaryHomeo k).apply_symm_apply]

instance compactSpace_real_of_finite (X : SSet.{0}) [X.Finite] : CompactSpace (Real X) := by
  let f : (Σ s : X.N, Delta s.dim) → Real X := fun ⟨s, t⟩ =>
    Quot.mk (SSetRel X) ⟨s.dim, s.simplex, t⟩
  have hf_cont : Continuous f :=
    continuous_sigma fun s => continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_sigmaMk (i := s.simplex)))
  have hf_surj : Function.Surjective f := fun x => by
    rcases hcx : canon x with ⟨m, v, t⟩
    refine ⟨⟨SSet.N.mk v.val v.property, t.val⟩, ?_⟩
    change ofCanon ⟨m, v, t⟩ = x
    rw [← hcx, ofCanon_canon]
  haveI : CompactSpace (Σ s : X.N, Delta s.dim) := inferInstance
  exact isCompact_univ_iff.mp (hf_surj.range_eq ▸ isCompact_range hf_cont)

-- Part 2: Monotone map uniqueness on IntDelta, Eilenberg-Zilber product homeomorphism, pullback homeomorphism

lemma cumsum_stdSimplex_map {r d : ℕ} (f : Fin (r + 1) →o Fin (d + 1)) (w : Delta r)
    (j : Fin (d + 1)) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin (d + 1) => b ≤ j), (stdSimplex.map f w).val b =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (r + 1) => f a ≤ j), w.val a := by
  simp_rw [map_apply_val]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun a : Fin (r + 1) => f a ≤ j))
    (t := Finset.univ.filter (fun b : Fin (d + 1) => b ≤ j)) (g := fun a => f a)
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact ⟨fun h => ⟨h.symm ▸ hb, h⟩, fun h => h.2⟩

lemma orderHom_eq_of_stdSimplex_map_eq {r d : ℕ} (f g : Fin (r + 1) →o Fin (d + 1))
    (w : IntDelta r) (h : stdSimplex.map f w.val = stdSimplex.map g w.val) : f = g := by
  have hle : ∀ (j : Fin (d + 1)) (a : Fin (r + 1)), f a ≤ j ↔ g a ≤ j := by
    intro j
    have hsum : ∑ a ∈ Finset.univ.filter (fun a => f a ≤ j), w.val.val a =
        ∑ a ∈ Finset.univ.filter (fun a => g a ≤ j), w.val.val a := by
      rw [← cumsum_stdSimplex_map f w.val j, ← cumsum_stdSimplex_map g w.val j, h]
    let Sf := Finset.univ.filter (fun a : Fin (r + 1) => f a ≤ j)
    let Sg := Finset.univ.filter (fun a : Fin (r + 1) => g a ≤ j)
    have hsub : Sf ⊆ Sg ∨ Sg ⊆ Sf := by
      by_cases h1 : ∀ a ∈ Sf, a ∈ Sg
      · exact Or.inl h1
      · push Not at h1
        obtain ⟨a₀, ha₀f, ha₀g⟩ := h1
        right
        intro a ha
        simp only [Sf, Sg, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀f ha₀g ha ⊢
        have hlt : a < a₀ := by
          by_contra hge
          push Not at hge
          exact ha₀g ((g.monotone hge).trans ha)
        exact (f.monotone hlt.le).trans ha₀f
    have hSfSg : Sf = Sg := by
      rcases hsub with hsub | hsub
      · by_contra hne
        have hss : Sf ⊂ Sg := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        obtain ⟨a, haSg, haSf⟩ := Finset.exists_of_ssubset hss
        have hadd := Finset.sum_sdiff hsub (f := fun x => w.val.val x)
        have hpos : 0 < ∑ x ∈ Sg \ Sf, w.val.val x :=
          lt_of_lt_of_le (w.property a)
            (Finset.single_le_sum (fun x _ => w.val.property.1 x) (Finset.mem_sdiff.mpr ⟨haSg, haSf⟩))
        linarith
      · by_contra hne
        have hss : Sg ⊂ Sf := ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩
        obtain ⟨a, haSf, haSg⟩ := Finset.exists_of_ssubset hss
        have hadd := Finset.sum_sdiff hsub (f := fun x => w.val.val x)
        have hpos : 0 < ∑ x ∈ Sf \ Sg, w.val.val x :=
          lt_of_lt_of_le (w.property a)
            (Finset.single_le_sum (fun x _ => w.val.property.1 x) (Finset.mem_sdiff.mpr ⟨haSf, haSg⟩))
        linarith
    intro a
    have := Finset.ext_iff.mp hSfSg a
    simpa only [Sf, Sg, Finset.mem_filter, Finset.mem_univ, true_and] using this
  ext a
  apply le_antisymm
  · exact (hle (g a) a).mpr le_rfl
  · exact (hle (f a) a).mp le_rfl

lemma prod_exists_simplex {X Y : SSet.{0}} {m : ℕ} (u : X _⦋m⦌) (v : Y _⦋m⦌) :
    ∃ w : (X ⨯ Y) _⦋m⦌,
      (Limits.prod.fst : X ⨯ Y ⟶ X).app _ w = u ∧
      (Limits.prod.snd : X ⨯ Y ⟶ Y).app _ w = v := by
  let sw : Δ[m] ⟶ X ⨯ Y := Limits.prod.lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm v)
  refine ⟨SSet.yonedaEquiv sw, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp]; dsimp only [sw]; rw [Limits.prod.lift_fst]; exact SSet.yonedaEquiv.apply_symm_apply u
  · rw [← SSet.yonedaEquiv_comp]; dsimp only [sw]; rw [Limits.prod.lift_snd]; exact SSet.yonedaEquiv.apply_symm_apply v

lemma prod_simplex_ext {X Y : SSet.{0}} {m : ℕ} {w₁ w₂ : (X ⨯ Y) _⦋m⦌}
    (h1 : (Limits.prod.fst : X ⨯ Y ⟶ X).app _ w₁ = (Limits.prod.fst : X ⨯ Y ⟶ X).app _ w₂)
    (h2 : (Limits.prod.snd : X ⨯ Y ⟶ Y).app _ w₁ = (Limits.prod.snd : X ⨯ Y ⟶ Y).app _ w₂) :
    w₁ = w₂ := by
  apply SSet.yonedaEquiv.symm.injective
  apply Limits.prod.hom_ext
  · apply SSet.yonedaEquiv.injective; simpa [SSet.yonedaEquiv_comp] using h1
  · apply SSet.yonedaEquiv.injective; simpa [SSet.yonedaEquiv_comp] using h2

lemma pullback_exists_simplex {M X B : SSet.{0}} (q : M ⟶ B) (φ : X ⟶ B)
    {m : ℕ} (u : M _⦋m⦌) (v : X _⦋m⦌) (h : q.app _ u = φ.app _ v) :
    ∃ w : (Limits.pullback q φ) _⦋m⦌,
      (Limits.pullback.fst q φ).app _ w = u ∧ (Limits.pullback.snd q φ).app _ w = v := by
  let su : Δ[m] ⟶ M := SSet.yonedaEquiv.symm u
  let sv : Δ[m] ⟶ X := SSet.yonedaEquiv.symm v
  have hcomm : su ≫ q = sv ≫ φ := by
    apply SSet.yonedaEquiv.injective
    simpa [su, sv, SSet.yonedaEquiv_comp] using h
  let sw : Δ[m] ⟶ Limits.pullback q φ := Limits.pullback.lift su sv hcomm
  refine ⟨SSet.yonedaEquiv sw, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp]; dsimp only [sw, su]; rw [Limits.pullback.lift_fst]; exact SSet.yonedaEquiv.apply_symm_apply u
  · rw [← SSet.yonedaEquiv_comp]; dsimp only [sw, sv]; rw [Limits.pullback.lift_snd]; exact SSet.yonedaEquiv.apply_symm_apply v

lemma pullback_simplex_ext {M X B : SSet.{0}} (q : M ⟶ B) (φ : X ⟶ B)
    {m : ℕ} {w₁ w₂ : (Limits.pullback q φ) _⦋m⦌}
    (h1 : (Limits.pullback.fst q φ).app _ w₁ = (Limits.pullback.fst q φ).app _ w₂)
    (h2 : (Limits.pullback.snd q φ).app _ w₁ = (Limits.pullback.snd q φ).app _ w₂) :
    w₁ = w₂ := by
  apply SSet.yonedaEquiv.symm.injective
  apply Limits.pullback.hom_ext
  · apply SSet.yonedaEquiv.injective; simpa [SSet.yonedaEquiv_comp] using h1
  · apply SSet.yonedaEquiv.injective; simpa [SSet.yonedaEquiv_comp] using h2

def cumsum {k : ℕ} (t : Delta k) (i : Fin (k + 1)) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) => a ≤ i), t.val a

lemma cumsum_strictMono {k : ℕ} (t : IntDelta k) : StrictMono (cumsum t.val) := by
  intro i j hij
  dsimp only [cumsum]
  have hsub : Finset.univ.filter (fun a : Fin (k + 1) => a ≤ i) ⊆
      Finset.univ.filter (fun a : Fin (k + 1) => a ≤ j) := by
    intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.trans hij.le
  have hadd := Finset.sum_sdiff hsub (f := fun a => t.val.val a)
  have hpos : 0 < ∑ a ∈ (Finset.univ.filter (fun a : Fin (k + 1) => a ≤ j)) \
      (Finset.univ.filter (fun a : Fin (k + 1) => a ≤ i)), t.val.val a := by
    refine lt_of_lt_of_le (t.property j) (Finset.single_le_sum (fun a _ => t.val.property.1 a) ?_)
    simp [not_le.mpr hij]
  linarith

lemma cumsum_last {k : ℕ} (t : Delta k) : cumsum t (Fin.last k) = 1 := by
  dsimp only [cumsum]
  have hf : Finset.univ.filter (fun a : Fin (k + 1) => a ≤ Fin.last k) = Finset.univ := by
    ext a; simp [Fin.le_last]
  rw [hf, t.property.2]

lemma cumsum_pos {k : ℕ} (t : IntDelta k) (i : Fin (k + 1)) : 0 < cumsum t.val i := by
  dsimp only [cumsum]
  exact lt_of_lt_of_le (t.property i)
    (Finset.single_le_sum (fun a _ => t.val.property.1 a) (by simp))

lemma cumsum_succ {k : ℕ} (t : Delta k) (i : Fin k) :
    cumsum t i.succ = cumsum t i.castSucc + t.val i.succ := by
  dsimp only [cumsum]
  have hset : Finset.univ.filter (fun a : Fin (k + 1) => a ≤ i.succ) =
      insert i.succ (Finset.univ.filter (fun a : Fin (k + 1) => a ≤ i.castSucc)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_iff_val_le_val,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert]
  · ring
  · simp [Fin.le_iff_val_le_val]

lemma cumsum_zero {k : ℕ} (t : Delta k) : cumsum t 0 = t.val 0 := by
  dsimp only [cumsum]
  have hset : Finset.univ.filter (fun a : Fin (k + 1) => a ≤ (0 : Fin (k + 1))) = {0} := by
    ext a; simp [Fin.le_zero_iff]
  rw [hset, Finset.sum_singleton]

lemma eq_of_cumsum_eq {k : ℕ} {t₁ t₂ : Delta k} (h : ∀ i, cumsum t₁ i = cumsum t₂ i) : t₁ = t₂ := by
  apply Subtype.ext; funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have := h 0; rwa [cumsum_zero, cumsum_zero] at this
  · have h1 := h j.succ
    have h2 := h j.castSucc
    rw [cumsum_succ, cumsum_succ] at h1
    linarith

def realProdMap (X Y : SSet.{0}) : C(Real (X ⨯ Y), Real X × Real Y) :=
  (realMap Limits.prod.fst).prodMk (realMap Limits.prod.snd)

lemma realProdMap_bijective (X Y : SSet.{0}) : Function.Bijective (realProdMap X Y) := by
  constructor
  · intro z₁ z₂ hz
    have hfst : realMap Limits.prod.fst z₁ = realMap Limits.prod.fst z₂ := congrArg Prod.fst hz
    have hsnd : realMap Limits.prod.snd z₁ = realMap Limits.prod.snd z₂ := congrArg Prod.snd hz
    apply (canonEquiv (X ⨯ Y)).injective
    rcases hz1 : canon z₁ with ⟨r₁, x₁, w₁⟩
    rcases hz2 : canon z₂ with ⟨r₂, x₂, w₂⟩
    have hz1_eq : z₁ = Quot.mk (SSetRel (X ⨯ Y)) ⟨r₁, x₁.val, w₁.val⟩ := by
      rw [← ofCanon_canon z₁, hz1]; rfl
    have hz2_eq : z₂ = Quot.mk (SSetRel (X ⨯ Y)) ⟨r₂, x₂.val, w₂.val⟩ := by
      rw [← ofCanon_canon z₂, hz2]; rfl
    obtain ⟨p₁, α₁, hα₁, u₁, hu₁, hcf₁⟩ := canon_realMap_of_intDelta (Limits.prod.fst : X ⨯ Y ⟶ X) x₁.val w₁
    obtain ⟨q₁, β₁, hβ₁, v₁, hv₁, hcs₁⟩ := canon_realMap_of_intDelta (Limits.prod.snd : X ⨯ Y ⟶ Y) x₁.val w₁
    obtain ⟨p₂, α₂, hα₂, u₂, hu₂, hcf₂⟩ := canon_realMap_of_intDelta (Limits.prod.fst : X ⨯ Y ⟶ X) x₂.val w₂
    obtain ⟨q₂, β₂, hβ₂, v₂, hv₂, hcs₂⟩ := canon_realMap_of_intDelta (Limits.prod.snd : X ⨯ Y ⟶ Y) x₂.val w₂
    rw [← hz1_eq] at hcf₁ hcs₁
    rw [← hz2_eq] at hcf₂ hcs₂
    have heqf : (⟨p₁, u₁, ⟨stdSimplex.map α₁.toOrderHom w₁.val, @map_intDelta_of_epi _ _ α₁ hα₁ w₁⟩⟩ : CanonPt X) =
        ⟨p₂, u₂, ⟨stdSimplex.map α₂.toOrderHom w₂.val, @map_intDelta_of_epi _ _ α₂ hα₂ w₂⟩⟩ :=
      hcf₁.symm.trans ((congrArg canon hfst).trans hcf₂)
    have heqs : (⟨q₁, v₁, ⟨stdSimplex.map β₁.toOrderHom w₁.val, @map_intDelta_of_epi _ _ β₁ hβ₁ w₁⟩⟩ : CanonPt Y) =
        ⟨q₂, v₂, ⟨stdSimplex.map β₂.toOrderHom w₂.val, @map_intDelta_of_epi _ _ β₂ hβ₂ w₂⟩⟩ :=
      hcs₁.symm.trans ((congrArg canon hsnd).trans hcs₂)
    have hp : p₁ = p₂ := congrArg Sigma.fst heqf
    have hq : q₁ = q₂ := congrArg Sigma.fst heqs
    subst hp; subst hq
    have hpf := eq_of_heq (Sigma.mk.inj_iff.mp heqf).2
    have hps := eq_of_heq (Sigma.mk.inj_iff.mp heqs).2
    have hu_eq : u₁ = u₂ := congrArg Prod.fst hpf
    have hv_eq : v₁ = v₂ := congrArg Prod.fst hps
    have ht_eq : stdSimplex.map α₁.toOrderHom w₁.val = stdSimplex.map α₂.toOrderHom w₂.val :=
      congrArg (fun p => p.2.val) hpf
    have hs_eq : stdSimplex.map β₁.toOrderHom w₁.val = stdSimplex.map β₂.toOrderHom w₂.val :=
      congrArg (fun p => p.2.val) hps
    subst hu_eq; subst hv_eq
    let t : Delta p₁ := stdSimplex.map α₁.toOrderHom w₁.val
    let s : Delta q₁ := stdSimplex.map β₁.toOrderHom w₁.val
    have hrange_eq : ∀ {r : ℕ} (x : (X ⨯ Y).nonDegenerate r) (w : IntDelta r)
        (α : ⦋r⦌ ⟶ ⦋p₁⦌) (_ : Epi α) (β : ⦋r⦌ ⟶ ⦋q₁⦌) (_ : Epi β),
        (Limits.prod.fst : X ⨯ Y ⟶ X).app _ x.val = X.map α.op u₁.val →
        (Limits.prod.snd : X ⨯ Y ⟶ Y).app _ x.val = Y.map β.op v₁.val →
        stdSimplex.map α.toOrderHom w.val = t →
        stdSimplex.map β.toOrderHom w.val = s →
        Finset.univ.image (cumsum w.val) =
          Finset.univ.image (cumsum t) ∪ Finset.univ.image (cumsum s) := by
      intro r x w α hα β hβ hxf hxs hwt hws
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨ℓ, rfl⟩
        by_cases hlast : ℓ = Fin.last r
        · left; refine ⟨Fin.last p₁, ?_⟩; rw [hlast, cumsum_last, cumsum_last]
        · have hlt : ℓ.val < r := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ℓ.isLt) (fun h => hlast (Fin.ext h))
          let ℓ' : Fin r := ⟨ℓ.val, hlt⟩
          have hℓ_eq : ℓ = ℓ'.castSucc := Fin.ext rfl
          have hne : α.toOrderHom ℓ'.castSucc ≠ α.toOrderHom ℓ'.succ ∨
              β.toOrderHom ℓ'.castSucc ≠ β.toOrderHom ℓ'.succ := by
            by_contra hboth
            push Not at hboth
            rcases hboth with ⟨ha_eq, hb_eq⟩
            cases r with
            | zero => exact Nat.not_lt_zero _ hlt
            | succ r' =>
              let α' : ⦋r'⦌ ⟶ ⦋p₁⦌ := SimplexCategory.δ ℓ'.succ ≫ α
              let β' : ⦋r'⦌ ⟶ ⦋q₁⦌ := SimplexCategory.δ ℓ'.succ ≫ β
              have hfac_aux : ∀ {d : ℕ} (f : ⦋r' + 1⦌ ⟶ ⦋d⦌),
                  f.toOrderHom ℓ'.castSucc = f.toOrderHom ℓ'.succ →
                  SimplexCategory.σ ℓ' ≫ (SimplexCategory.δ ℓ'.succ ≫ f) = f := by
                intro d f hfeq
                apply SimplexCategory.Hom.ext; ext a
                change (f.toOrderHom (ℓ'.succ.succAbove (ℓ'.predAbove a))).val = (f.toOrderHom a).val
                by_cases h1 : a ≤ ℓ'.castSucc
                · rw [Fin.predAbove_of_le_castSucc _ _ h1,
                    Fin.succAbove_castPred_of_lt _ _ (lt_of_le_of_lt h1 (Fin.castSucc_lt_succ (i := ℓ')))]
                · push Not at h1
                  by_cases h2 : a = ℓ'.succ
                  · subst h2
                    rw [Fin.predAbove_succ_self,
                      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := ℓ')), hfeq]
                  · have hgt : ℓ'.succ < a := lt_of_le_of_ne
                      (Fin.le_def.mpr (by rw [Fin.val_succ]; exact Nat.succ_le_of_lt (Fin.lt_def.mp h1)))
                      (Ne.symm h2)
                    rw [Fin.predAbove_of_castSucc_lt _ _ h1, Fin.succAbove_pred_of_lt _ _ hgt]
              have hα_fac : SimplexCategory.σ ℓ' ≫ α' = α := hfac_aux α ha_eq
              have hβ_fac : SimplexCategory.σ ℓ' ≫ β' = β := hfac_aux β hb_eq
              obtain ⟨y, hy1, hy2⟩ := prod_exists_simplex (X.map α'.op u₁.val) (Y.map β'.op v₁.val)
              have hxdeg : (X ⨯ Y).map (SimplexCategory.σ ℓ').op y = x.val := by
                apply prod_simplex_ext
                · rw [← ConcreteCategory.comp_apply, (Limits.prod.fst : X ⨯ Y ⟶ X).naturality, ConcreteCategory.comp_apply, hy1,
                    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hα_fac, hxf]
                · rw [← ConcreteCategory.comp_apply, (Limits.prod.snd : X ⨯ Y ⟶ Y).naturality, ConcreteCategory.comp_apply, hy2,
                    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hβ_fac, hxs]
              exact x.property ⟨r', Nat.lt_succ_self r', SimplexCategory.σ ℓ', y, hxdeg⟩
          rcases hne with ha_ne | hb_ne
          · left
            refine ⟨α.toOrderHom ℓ, ?_⟩
            rw [← hwt]; dsimp only [cumsum]; rw [cumsum_stdSimplex_map]
            congr 1; ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ha
              by_contra hgt; push Not at hgt
              have hge : ℓ'.succ ≤ a := by
                rw [hℓ_eq] at hgt
                exact Fin.le_def.mpr (by rw [Fin.val_succ]; exact Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
              have h1 : α.toOrderHom ℓ'.castSucc ≤ α.toOrderHom ℓ'.succ := α.toOrderHom.monotone (Fin.castSucc_lt_succ (i := ℓ')).le
              have h2 : α.toOrderHom ℓ'.succ ≤ α.toOrderHom a := α.toOrderHom.monotone hge
              rw [hℓ_eq] at ha
              exact ha_ne (le_antisymm h1 (h2.trans ha))
            · intro ha; exact α.toOrderHom.monotone ha
          · right
            refine ⟨β.toOrderHom ℓ, ?_⟩
            rw [← hws]; dsimp only [cumsum]; rw [cumsum_stdSimplex_map]
            congr 1; ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ha
              by_contra hgt; push Not at hgt
              have hge : ℓ'.succ ≤ a := by
                rw [hℓ_eq] at hgt
                exact Fin.le_def.mpr (by rw [Fin.val_succ]; exact Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
              have h1 : β.toOrderHom ℓ'.castSucc ≤ β.toOrderHom ℓ'.succ := β.toOrderHom.monotone (Fin.castSucc_lt_succ (i := ℓ')).le
              have h2 : β.toOrderHom ℓ'.succ ≤ β.toOrderHom a := β.toOrderHom.monotone hge
              rw [hℓ_eq] at ha
              exact hb_ne (le_antisymm h1 (h2.trans ha))
            · intro ha; exact β.toOrderHom.monotone ha
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · have hsurj := SimplexCategory.epi_iff_surjective.mp hα
          let S_i := Finset.univ.filter (fun a : Fin (r + 1) => α.toOrderHom a ≤ i)
          have hne : S_i.Nonempty := by
            obtain ⟨a, ha⟩ := hsurj i
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.le⟩⟩
          let ℓ := S_i.max' hne
          refine ⟨ℓ, ?_⟩
          rw [← hwt]; dsimp only [cumsum]; rw [cumsum_stdSimplex_map]
          congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ha
            exact (α.toOrderHom.monotone ha).trans (Finset.mem_filter.mp (Finset.max'_mem S_i hne)).2
          · intro ha
            exact Finset.le_max' S_i a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
        · have hsurj := SimplexCategory.epi_iff_surjective.mp hβ
          let S_j := Finset.univ.filter (fun a : Fin (r + 1) => β.toOrderHom a ≤ j)
          have hne : S_j.Nonempty := by
            obtain ⟨a, ha⟩ := hsurj j
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.le⟩⟩
          let ℓ := S_j.max' hne
          refine ⟨ℓ, ?_⟩
          rw [← hws]; dsimp only [cumsum]; rw [cumsum_stdSimplex_map]
          congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ha
            exact (β.toOrderHom.monotone ha).trans (Finset.mem_filter.mp (Finset.max'_mem S_j hne)).2
          · intro ha
            exact Finset.le_max' S_j a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
    have h1 := hrange_eq x₁ w₁ α₁ hα₁ β₁ hβ₁ hu₁ hv₁ rfl rfl
    have h2 := hrange_eq x₂ w₂ α₂ hα₂ β₂ hβ₂ hu₂ hv₂ ht_eq.symm hs_eq.symm
    have himg : Finset.univ.image (cumsum w₁.val) = Finset.univ.image (cumsum w₂.val) := h1.trans h2.symm
    have hr : r₁ = r₂ := by
      have c1 := Finset.card_image_of_injective Finset.univ (cumsum_strictMono w₁).injective
      have c2 := Finset.card_image_of_injective Finset.univ (cumsum_strictMono w₂).injective
      simp only [Finset.card_univ, Fintype.card_fin] at c1 c2
      exact Nat.succ.inj (c1.symm.trans ((congrArg Finset.card himg).trans c2))
    subst hr
    have hcs_eq : cumsum w₁.val = cumsum w₂.val := by
      refine (StrictMono.range_inj (cumsum_strictMono w₁) (cumsum_strictMono w₂)).mp ?_
      ext y
      have := Finset.ext_iff.mp himg y
      simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using this
    have hw_eq : w₁ = w₂ := Subtype.ext (eq_of_cumsum_eq (congrFun hcs_eq))
    subst hw_eq
    have hα_eq : α₁ = α₂ := by
      apply SimplexCategory.Hom.ext
      exact orderHom_eq_of_stdSimplex_map_eq α₁.toOrderHom α₂.toOrderHom w₁ ht_eq
    have hβ_eq : β₁ = β₂ := by
      apply SimplexCategory.Hom.ext
      exact orderHom_eq_of_stdSimplex_map_eq β₁.toOrderHom β₂.toOrderHom w₁ hs_eq
    subst hα_eq; subst hβ_eq
    have hx_eq : x₁ = x₂ := Subtype.ext (prod_simplex_ext (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm))
    subst hx_eq
    change canon z₁ = canon z₂
    rw [hz1, hz2]
  · rintro ⟨a, b⟩
    rcases hca : canon a with ⟨p, u, t⟩
    rcases hcb : canon b with ⟨q, v, s⟩
    let C : Finset ℝ := Finset.univ.image (cumsum t.val) ∪ Finset.univ.image (cumsum s.val)
    have hCne : C.Nonempty := ⟨1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last p, Finset.mem_univ _, cumsum_last t.val⟩)⟩
    let r : ℕ := C.card - 1
    have hrc : C.card = r + 1 := (Nat.sub_add_cancel hCne.card_pos).symm
    let emb : Fin (r + 1) ↪o ℝ := C.orderEmbOfFin hrc
    have hemb_mem : ∀ ℓ : Fin (r + 1), emb ℓ ∈ C := fun ℓ => Finset.orderEmbOfFin_mem C hrc ℓ
    have hemb_pos : ∀ ℓ : Fin (r + 1), 0 < emb ℓ := fun ℓ => by
      rcases Finset.mem_union.mp (hemb_mem ℓ) with h | h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; rw [← hi]; exact cumsum_pos t i
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; rw [← hj]; exact cumsum_pos s j
    have hemb_le_one : ∀ ℓ : Fin (r + 1), emb ℓ ≤ 1 := fun ℓ => by
      rcases Finset.mem_union.mp (hemb_mem ℓ) with h | h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        rw [← hi, ← cumsum_last t.val]; exact (cumsum_strictMono t).monotone (Fin.le_last i)
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        rw [← hj, ← cumsum_last s.val]; exact (cumsum_strictMono s).monotone (Fin.le_last j)
    have hemb_last : emb (Fin.last r) = 1 := by
      apply le_antisymm (hemb_le_one _)
      have h1mem : (1 : ℝ) ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last p, Finset.mem_univ _, cumsum_last t.val⟩)
      obtain ⟨ℓ, hℓ⟩ := h1mem
      rw [← hℓ]
      exact emb.monotone (Fin.le_last ℓ)
    let wFun : Fin (r + 1) → ℝ := fun ℓ =>
      Fin.cases (emb 0) (fun j => emb j.succ - emb j.castSucc) ℓ
    have hw_pos : ∀ ℓ : Fin (r + 1), 0 < wFun ℓ := fun ℓ => by
      refine Fin.cases ?_ (fun j => ?_) ℓ
      · simpa [wFun] using hemb_pos 0
      · simp only [wFun, Fin.cases_succ, sub_pos]
        exact emb.strictMono (Fin.castSucc_lt_succ (i := j))
    have hw_cumsum : ∀ ℓ : Fin (r + 1),
        ∑ a ∈ Finset.univ.filter (fun a : Fin (r + 1) => a ≤ ℓ), wFun a = emb ℓ := by
      intro ℓ
      induction ℓ using Fin.induction with
      | zero =>
        have hset : Finset.univ.filter (fun a : Fin (r + 1) => a ≤ (0 : Fin (r + 1))) = {0} := by
          ext a; simp [Fin.le_zero_iff]
        rw [hset, Finset.sum_singleton]; rfl
      | succ j ih =>
        have hset : Finset.univ.filter (fun a : Fin (r + 1) => a ≤ j.succ) =
            insert j.succ (Finset.univ.filter (fun a : Fin (r + 1) => a ≤ j.castSucc)) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
          omega
        rw [hset, Finset.sum_insert (by simp [Fin.le_iff_val_le_val]), ih]
        simp only [wFun, Fin.cases_succ]; ring
    have hw_sum : ∑ ℓ : Fin (r + 1), wFun ℓ = 1 := by
      have hf : Finset.univ.filter (fun a : Fin (r + 1) => a ≤ Fin.last r) = Finset.univ := by
        ext a; simp [Fin.le_last]
      rw [← hf, hw_cumsum, hemb_last]
    let w : IntDelta r := ⟨⟨wFun, fun ℓ => (hw_pos ℓ).le, hw_sum⟩, hw_pos⟩
    have hα_ex : ∀ ℓ : Fin (r + 1), (Finset.univ.filter (fun i : Fin (p + 1) => emb ℓ ≤ cumsum t.val i)).Nonempty :=
      fun ℓ => ⟨Fin.last p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [cumsum_last]; exact hemb_le_one ℓ⟩⟩
    let αFun : Fin (r + 1) → Fin (p + 1) := fun ℓ =>
      (Finset.univ.filter (fun i : Fin (p + 1) => emb ℓ ≤ cumsum t.val i)).min' (hα_ex ℓ)
    have hα_le_iff : ∀ (ℓ : Fin (r + 1)) (i : Fin (p + 1)), αFun ℓ ≤ i ↔ emb ℓ ≤ cumsum t.val i := by
      intro ℓ i
      constructor
      · intro h
        exact (Finset.mem_filter.mp (Finset.min'_mem _ (hα_ex ℓ))).2.trans ((cumsum_strictMono t).monotone h)
      · intro h
        exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    let α : ⦋r⦌ ⟶ ⦋p⦌ := SimplexCategory.Hom.mk ⟨αFun, fun ℓ₁ ℓ₂ h =>
      (hα_le_iff ℓ₁ (αFun ℓ₂)).mpr ((emb.monotone h).trans ((hα_le_iff ℓ₂ (αFun ℓ₂)).mp le_rfl))⟩
    have hβ_ex : ∀ ℓ : Fin (r + 1), (Finset.univ.filter (fun j : Fin (q + 1) => emb ℓ ≤ cumsum s.val j)).Nonempty :=
      fun ℓ => ⟨Fin.last q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [cumsum_last]; exact hemb_le_one ℓ⟩⟩
    let βFun : Fin (r + 1) → Fin (q + 1) := fun ℓ =>
      (Finset.univ.filter (fun j : Fin (q + 1) => emb ℓ ≤ cumsum s.val j)).min' (hβ_ex ℓ)
    have hβ_le_iff : ∀ (ℓ : Fin (r + 1)) (j : Fin (q + 1)), βFun ℓ ≤ j ↔ emb ℓ ≤ cumsum s.val j := by
      intro ℓ j
      constructor
      · intro h
        exact (Finset.mem_filter.mp (Finset.min'_mem _ (hβ_ex ℓ))).2.trans ((cumsum_strictMono s).monotone h)
      · intro h
        exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    let β : ⦋r⦌ ⟶ ⦋q⦌ := SimplexCategory.Hom.mk ⟨βFun, fun ℓ₁ ℓ₂ h =>
      (hβ_le_iff ℓ₁ (βFun ℓ₂)).mpr ((emb.monotone h).trans ((hβ_le_iff ℓ₂ (βFun ℓ₂)).mp le_rfl))⟩
    have hmap_α : stdSimplex.map α.toOrderHom w.val = t.val := by
      apply eq_of_cumsum_eq; intro i
      rw [cumsum, cumsum_stdSimplex_map]
      have hmem : cumsum t.val i ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      obtain ⟨ℓ, hℓ⟩ := hmem
      have hfilt : Finset.univ.filter (fun a : Fin (r + 1) => α.toOrderHom a ≤ i) =
          Finset.univ.filter (fun a : Fin (r + 1) => a ≤ ℓ) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change αFun a ≤ i ↔ a ≤ ℓ
        rw [hα_le_iff, ← hℓ, emb.le_iff_le]
      rw [hfilt]
      exact (hw_cumsum ℓ).trans hℓ
    have hmap_β : stdSimplex.map β.toOrderHom w.val = s.val := by
      apply eq_of_cumsum_eq; intro j
      rw [cumsum, cumsum_stdSimplex_map]
      have hmem : cumsum s.val j ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      obtain ⟨ℓ, hℓ⟩ := hmem
      have hfilt : Finset.univ.filter (fun a : Fin (r + 1) => β.toOrderHom a ≤ j) =
          Finset.univ.filter (fun a : Fin (r + 1) => a ≤ ℓ) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change βFun a ≤ j ↔ a ≤ ℓ
        rw [hβ_le_iff, ← hℓ, emb.le_iff_le]
      rw [hfilt]
      exact (hw_cumsum ℓ).trans hℓ
    obtain ⟨xy, hxy1, hxy2⟩ := prod_exists_simplex (X.map α.op u.val) (Y.map β.op v.val)
    refine ⟨Quot.mk (SSetRel (X ⨯ Y)) ⟨r, xy, w.val⟩, Prod.ext ?_ ?_⟩
    · change Quot.mk (SSetRel X) ⟨r, (Limits.prod.fst : X ⨯ Y ⟶ X).app _ xy, w.val⟩ = a
      rw [hxy1, ← ofCanon_canon a, hca]
      exact (Quot.sound ⟨r, p, α, u.val, w.val, rfl, rfl⟩).trans
        (congrArg (fun t' : Delta p => Quot.mk (SSetRel X) ⟨p, u.val, t'⟩) hmap_α)
    · change Quot.mk (SSetRel Y) ⟨r, (Limits.prod.snd : X ⨯ Y ⟶ Y).app _ xy, w.val⟩ = b
      rw [hxy2, ← ofCanon_canon b, hcb]
      exact (Quot.sound ⟨r, q, β, v.val, w.val, rfl, rfl⟩).trans
        (congrArg (fun s' : Delta q => Quot.mk (SSetRel Y) ⟨q, v.val, s'⟩) hmap_β)

def prodIsoTensor (X Y : SSet.{0}) : X ⨯ Y ≅ MonoidalCategory.tensorObj X Y where
  hom := CartesianMonoidalCategory.lift Limits.prod.fst Limits.prod.snd
  inv := Limits.prod.lift (CartesianMonoidalCategory.fst X Y) (CartesianMonoidalCategory.snd X Y)
  hom_inv_id := Limits.prod.hom_ext
    (by rw [Category.assoc, Limits.prod.lift_fst]; simp)
    (by rw [Category.assoc, Limits.prod.lift_snd]; simp)
  inv_hom_id := CartesianMonoidalCategory.hom_ext _ _
    (by simp [Limits.prod.lift_fst])
    (by simp [Limits.prod.lift_snd])

instance finite_prod_sset (X Y : SSet.{0}) [X.Finite] [Y.Finite] : (X ⨯ Y).Finite :=
  SSet.finite_of_iso (prodIsoTensor X Y).symm

instance t2Space_realDelta (k : ℕ) : T2Space (Real Δ[k]) :=
  (realDeltaHomeo k).isEmbedding.t2Space

instance t2Space_realBoundary (k : ℕ) : T2Space (Real (∂Δ[k])) :=
  (realBoundaryHomeo k).isEmbedding.t2Space

def realProdHomeoDelta (X : SSet.{0}) [X.Finite] [T2Space (Real X)] (m : ℕ) :
    Real (X ⨯ Δ[m]) ≃ₜ Real X × Real Δ[m] :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (realProdMap X Δ[m]) (realProdMap_bijective X Δ[m]))
    (realProdMap X Δ[m]).continuous

lemma continuous_prod_sigma {A : Type*} [TopologicalSpace A] {ι : Type*}
    {B : ι → Type*} [∀ i, TopologicalSpace (B i)] {C : Type*} [TopologicalSpace C]
    (f : A × (Σ i, B i) → C) (hf : ∀ i, Continuous fun p : A × B i => f (p.1, ⟨i, p.2⟩)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, ⟨i, b⟩⟩
  rw [ContinuousAt, tendsto_nhds]
  intro U hU hmemU
  have hnhds : (fun p : A × B i => f (p.1, ⟨i, p.2⟩)) ⁻¹' U ∈ 𝓝 (a, b) :=
    (hU.preimage (hf i)).mem_nhds hmemU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨S, hS, T, hT, hST⟩ := hnhds
  obtain ⟨S', hS'_sub, hS'_open, ha_S'⟩ := mem_nhds_iff.mp hS
  obtain ⟨T', hT'_sub, hT'_open, hb_T'⟩ := mem_nhds_iff.mp hT
  have hSig_open : IsOpen (Sigma.mk i '' T' : Set (Σ j, B j)) := by
    rw [isOpen_sigma_iff]
    intro j
    by_cases hji : j = i
    · subst j
      have heq : Sigma.mk i ⁻¹' (Sigma.mk i '' T') = T' := by
        ext x; exact ⟨fun ⟨x', hx', h⟩ => (eq_of_heq (Sigma.mk.inj_iff.mp h).2) ▸ hx', fun hx => ⟨x, hx, rfl⟩⟩
      rw [heq]; exact hT'_open
    · have heq : Sigma.mk j ⁻¹' (Sigma.mk i '' T') = ∅ := by
        ext x; exact ⟨fun ⟨_, _, h⟩ => hji (Sigma.mk.inj_iff.mp h).1.symm, False.elim⟩
      rw [heq]; exact isOpen_empty
  refine Filter.mem_of_superset ((hS'_open.prod hSig_open).mem_nhds ⟨ha_S', ⟨b, hb_T', rfl⟩⟩) ?_
  rintro ⟨a', ⟨j, b'⟩⟩ ⟨ha', ⟨b'', hb'', hEq⟩⟩
  have hji : j = i := (Sigma.mk.inj_iff.mp hEq).1.symm
  subst j
  have hb_eq : b' = b'' := (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2).symm
  subst b'
  exact @hST (a', b'') ⟨hS'_sub ha', hT'_sub hb''⟩

def realProdHomeo (X Y : SSet.{0}) [X.Finite] [T2Space (Real X)] :
    Real (X ⨯ Y) ≃ₜ Real X × Real Y := by
  let e : Real (X ⨯ Y) ≃ Real X × Real Y :=
    Equiv.ofBijective (realProdMap X Y) (realProdMap_bijective X Y)
  have hsymm_cont : Continuous e.symm := by
    haveI : LocallyCompactSpace (Real X) := inferInstance
    refine Topology.IsQuotientMap.continuous_lift_prod_right isQuotientMap_quot_mk ?_
    refine continuous_prod_sigma _ fun m => ?_
    refine continuous_prod_sigma _ fun u => ?_
    let ψ : C(Real X × Delta m, Real (X ⨯ Y)) :=
      (realMap (Limits.prod.map (𝟙 X) (SSet.yonedaEquiv.symm u))).comp
        ((⟨(realProdHomeoDelta X m).symm, (realProdHomeoDelta X m).symm.continuous⟩ :
          C(Real X × Real Δ[m], Real (X ⨯ Δ[m]))).comp
          (ContinuousMap.prodMap (ContinuousMap.id _)
            ⟨(realDeltaHomeo m).symm, (realDeltaHomeo m).symm.continuous⟩))
    have heq : (fun p : Real X × Delta m => e.symm (p.1, Quot.mk (SSetRel Y) ⟨m, u, p.2⟩)) = ψ := by
      funext ⟨x, t⟩
      apply e.injective
      rw [e.apply_symm_apply]
      change (x, Quot.mk (SSetRel Y) ⟨m, u, t⟩) =
        realProdMap X Y (realMap (Limits.prod.map (𝟙 X) (SSet.yonedaEquiv.symm u))
          ((realProdHomeoDelta X m).symm (x, (realDeltaHomeo m).symm t)))
      let z := (realProdHomeoDelta X m).symm (x, (realDeltaHomeo m).symm t)
      have hz : realProdMap X Δ[m] z = (x, (realDeltaHomeo m).symm t) :=
        (realProdHomeoDelta X m).apply_symm_apply _
      apply Prod.ext
      · change x = realMap Limits.prod.fst (realMap (Limits.prod.map (𝟙 X) (SSet.yonedaEquiv.symm u)) z)
        rw [← realMap_comp, Limits.prod.map_fst, realMap_comp, realMap_id]
        exact (congrArg Prod.fst hz).symm
      · change Quot.mk (SSetRel Y) ⟨m, u, t⟩ =
          realMap Limits.prod.snd (realMap (Limits.prod.map (𝟙 X) (SSet.yonedaEquiv.symm u)) z)
        rw [← realMap_comp, Limits.prod.map_snd, realMap_comp]
        have hs : realMap Limits.prod.snd z = (realDeltaHomeo m).symm t := congrArg Prod.snd hz
        rw [hs]
        change Quot.mk (SSetRel Y) ⟨m, u, t⟩ =
          Quot.mk (SSetRel Y) ⟨m, (SSet.yonedaEquiv.symm u).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)), t⟩
        congr 2
        have h1 : (SSet.yonedaEquiv.symm u).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) =
            Y.map (𝟙 ⦋m⦌).op u := SSet.yonedaEquiv_symm_app_objEquiv_symm u (𝟙 ⦋m⦌)
        rw [h1]; simp
    rw [heq]
    exact ψ.continuous
  exact
    { toEquiv := e
      continuous_toFun := (realProdMap X Y).continuous
      continuous_invFun := hsymm_cont }

lemma realProdHomeo_apply (X Y : SSet.{0}) [X.Finite] [T2Space (Real X)] (z : Real (X ⨯ Y)) :
    realProdHomeo X Y z = (realMap Limits.prod.fst z, realMap Limits.prod.snd z) := rfl

def realPullbackHomeo {M X A : SSet.{0}} [X.Finite] [T2Space (Real X)] (q : M ⟶ A) (φ : X ⟶ A) :
    Real (Limits.pullback q φ) ≃ₜ {p : Real X × Real M // realMap φ p.1 = realMap q p.2} := by
  let ι : Limits.pullback q φ ⟶ X ⨯ M :=
    Limits.prod.lift (Limits.pullback.snd q φ) (Limits.pullback.fst q φ)
  have hι_mono : Mono ι := ⟨fun {Z} f g h => by
    apply Limits.pullback.hom_ext
    · have h1 := congrArg (· ≫ Limits.prod.snd) h
      dsimp only [ι] at h1
      rw [Category.assoc, Category.assoc, Limits.prod.lift_snd] at h1
      exact h1
    · have h1 := congrArg (· ≫ Limits.prod.fst) h
      dsimp only [ι] at h1
      rw [Category.assoc, Category.assoc, Limits.prod.lift_fst] at h1
      exact h1⟩
  have hcomp_emb : Topology.IsClosedEmbedding ((realProdHomeo X M) ∘ (realMap ι)) :=
    (realProdHomeo X M).isClosedEmbedding.comp (realMap_mono_isClosedEmbedding ι)
  have hcomp_eq : ∀ z : Real (Limits.pullback q φ),
      (realProdHomeo X M) (realMap ι z) =
        (realMap (Limits.pullback.snd q φ) z, realMap (Limits.pullback.fst q φ) z) := by
    intro z
    rw [realProdHomeo_apply, ← realMap_comp, ← realMap_comp]
    dsimp only [ι]
    rw [Limits.prod.lift_fst, Limits.prod.lift_snd]
  let f : Real (Limits.pullback q φ) → {p : Real X × Real M // realMap φ p.1 = realMap q p.2} :=
    fun z => ⟨(realMap (Limits.pullback.snd q φ) z, realMap (Limits.pullback.fst q φ) z), by
      rw [← realMap_comp, ← realMap_comp, Limits.pullback.condition]⟩
  have hf_val : Subtype.val ∘ f = (realProdHomeo X M) ∘ (realMap ι) := by
    funext z; exact (hcomp_eq z).symm
  have hsub_ind : Topology.IsInducing
      (Subtype.val : {p : Real X × Real M // realMap φ p.1 = realMap q p.2} → Real X × Real M) := ⟨rfl⟩
  have hf_ind : Topology.IsInducing f :=
    hsub_ind.of_comp_iff.mp (hf_val.symm ▸ hcomp_emb.isInducing)
  have hf_inj : Function.Injective f := fun z₁ z₂ h =>
    hcomp_emb.injective (by rw [← hf_val]; exact congrArg Subtype.val h)
  have hf_surj : Function.Surjective f := by
    rintro ⟨⟨u, y⟩, huy⟩
    let w : Real (X ⨯ M) := (realProdHomeo X M).symm (u, y)
    have hw_prod : realProdHomeo X M w = (u, y) := (realProdHomeo X M).apply_symm_apply (u, y)
    rcases hcw : canon w with ⟨r, xy, t⟩
    have hw_eq : w = Quot.mk (SSetRel (X ⨯ M)) ⟨r, xy.val, t.val⟩ := by
      rw [← ofCanon_canon w, hcw]; rfl
    let xr : X _⦋r⦌ := (Limits.prod.fst : X ⨯ M ⟶ X).app _ xy.val
    let mr : M _⦋r⦌ := (Limits.prod.snd : X ⨯ M ⟶ M).app _ xy.val
    have hu_eq : u = Quot.mk (SSetRel X) ⟨r, xr, t.val⟩ := by
      have h : (realProdHomeo X M w).1 = u := congrArg Prod.fst hw_prod
      rw [← h, realProdHomeo_apply, hw_eq]; rfl
    have hy_eq : y = Quot.mk (SSetRel M) ⟨r, mr, t.val⟩ := by
      have h : (realProdHomeo X M w).2 = y := congrArg Prod.snd hw_prod
      rw [← h, realProdHomeo_apply, hw_eq]; rfl
    obtain ⟨d₁, γ, hγ, a₁, ha₁, hc1⟩ := canon_realMap_of_intDelta φ xr t
    obtain ⟨d₂, δ, hδ, a₂, ha₂, hc2⟩ := canon_realMap_of_intDelta q mr t
    rw [← hu_eq] at hc1
    rw [← hy_eq] at hc2
    have heq : (⟨d₁, a₁, ⟨stdSimplex.map γ.toOrderHom t.val, @map_intDelta_of_epi _ _ γ hγ t⟩⟩ : CanonPt A) =
        ⟨d₂, a₂, ⟨stdSimplex.map δ.toOrderHom t.val, @map_intDelta_of_epi _ _ δ hδ t⟩⟩ :=
      hc1.symm.trans ((congrArg canon huy).trans hc2)
    have hd : d₁ = d₂ := congrArg Sigma.fst heq
    subst hd
    have hp := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have ha_eq : a₁ = a₂ := congrArg Prod.fst hp
    have ht_eq : stdSimplex.map γ.toOrderHom t.val = stdSimplex.map δ.toOrderHom t.val :=
      congrArg (fun p => p.2.val) hp
    subst ha_eq
    have hγδ : γ = δ := by
      apply SimplexCategory.Hom.ext
      exact orderHom_eq_of_stdSimplex_map_eq γ.toOrderHom δ.toOrderHom t ht_eq
    subst hγδ
    have hqm : q.app _ mr = φ.app _ xr := ha₂.trans ha₁.symm
    obtain ⟨zr, hzr1, hzr2⟩ := pullback_exists_simplex q φ mr xr hqm
    refine ⟨Quot.mk (SSetRel (Limits.pullback q φ)) ⟨r, zr, t.val⟩, Subtype.ext ?_⟩
    change (realMap (Limits.pullback.snd q φ) _, realMap (Limits.pullback.fst q φ) _) = (u, y)
    rw [← hcomp_eq]
    have hιz : realMap ι (Quot.mk (SSetRel (Limits.pullback q φ)) ⟨r, zr, t.val⟩) = w := by
      rw [hw_eq]
      change Quot.mk (SSetRel (X ⨯ M)) ⟨r, ι.app _ zr, t.val⟩ = _
      have hzr : ι.app (Opposite.op ⦋r⦌) zr = xy.val := by
        apply prod_simplex_ext
        · change (ι ≫ Limits.prod.fst).app (Opposite.op ⦋r⦌) zr = xr
          rw [show ι ≫ Limits.prod.fst = Limits.pullback.snd q φ from Limits.prod.lift_fst _ _, hzr2]
        · change (ι ≫ Limits.prod.snd).app (Opposite.op ⦋r⦌) zr = mr
          rw [show ι ≫ Limits.prod.snd = Limits.pullback.fst q φ from Limits.prod.lift_snd _ _, hzr1]
      rw [hzr]
    rw [hιz, hw_prod]
  exact (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).toHomeomorphOfIsInducing hf_ind

lemma realPullbackHomeo_val {M X A : SSet.{0}} [X.Finite] [T2Space (Real X)] (q : M ⟶ A) (φ : X ⟶ A)
    (z : Real (Limits.pullback q φ)) :
    (realPullbackHomeo q φ z).val =
      (realMap (Limits.pullback.snd q φ) z, realMap (Limits.pullback.fst q φ) z) := rfl

-- Part 3: Collar homeomorphism on Delta (n + 1)

lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.inf' hs (fun i => f i a)) := by
  refine Finset.Nonempty.cons_induction ?_ ?_ hs hf
  · intro i hf
    simpa only [Finset.inf'_singleton] using hf i (Finset.mem_singleton_self i)
  · intro i s hi hs ih hf
    have h1 : Continuous (f i) := hf i (Finset.mem_cons_self i s)
    have h2 : Continuous (fun a => s.inf' hs (fun j => f j a)) :=
      ih fun j hj => hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun a => (Finset.cons i s hi).inf' (Finset.cons_nonempty hi) (fun j => f j a)) =
        fun a => min (f i a) (s.inf' hs (fun j => f j a)) :=
      funext fun a => Finset.inf'_cons (H := hs) (f := fun j => f j a)
    exact heq ▸ h1.min h2

def bary (n : ℕ) : Delta (n + 1) :=
  ⟨fun _ => 1 / ((n : ℝ) + 2), fun _ => by positivity, by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp; ring⟩

def minCoord (n : ℕ) (t : Delta (n + 1)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => t.val i)

lemma continuous_minCoord (n : ℕ) : Continuous (minCoord n) :=
  continuous_finset_inf' Finset.univ_nonempty fun i _ =>
    (continuous_apply i).comp continuous_subtype_val

lemma minCoord_nonneg (n : ℕ) (t : Delta (n + 1)) : 0 ≤ minCoord n t :=
  Finset.le_inf' Finset.univ_nonempty _ fun i _ => t.property.1 i

lemma minCoord_le (n : ℕ) (t : Delta (n + 1)) (i : Fin (n + 2)) : minCoord n t ≤ t.val i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_eq_minCoord (n : ℕ) (t : Delta (n + 1)) : ∃ i : Fin (n + 2), t.val i = minCoord n t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => t.val i)
  exact ⟨i, hi.symm⟩

lemma mul_minCoord_le_one (n : ℕ) (t : Delta (n + 1)) : ((n : ℝ) + 2) * minCoord n t ≤ 1 := by
  have hsum : ∑ _i : Fin (n + 2), minCoord n t ≤ ∑ i : Fin (n + 2), t.val i :=
    Finset.sum_le_sum fun i _ => minCoord_le n t i
  rw [t.property.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

lemma mul_minCoord_eq_one_iff (n : ℕ) (t : Delta (n + 1)) :
    ((n : ℝ) + 2) * minCoord n t = 1 ↔ t = bary n := by
  constructor
  · intro h
    have hsum0 : ∑ i : Fin (n + 2), (t.val i - minCoord n t) = 0 := by
      rw [Finset.sum_sub_distrib, t.property.2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; linarith
    have hall : ∀ i : Fin (n + 2), t.val i - minCoord n t = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (minCoord_le n t j))).mp hsum0 i
        (Finset.mem_univ i)
    apply Subtype.ext; funext i
    have hm : minCoord n t = 1 / ((n : ℝ) + 2) := by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      field_simp; linarith
    have := hall i
    change t.val i = 1 / ((n : ℝ) + 2)
    linarith
  · rintro rfl
    have hm : minCoord n (bary n) = 1 / ((n : ℝ) + 2) := by
      apply le_antisymm
      · exact minCoord_le n (bary n) 0
      · exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ => le_rfl
    rw [hm]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp

lemma minCoord_eq_zero_iff (n : ℕ) (t : Delta (n + 1)) :
    minCoord n t = 0 ↔ ∃ i : Fin (n + 2), t.val i = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_minCoord n t
    exact ⟨i, hi.trans h⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (hi ▸ minCoord_le n t i) (minCoord_nonneg n t)

lemma bound_ne_bary (n : ℕ) (u : BoundDelta (n + 1)) : u.val ≠ bary n := by
  intro h
  obtain ⟨i, hi⟩ := u.property
  have h1 : (bary n).val i = 0 := by rw [← h]; exact hi
  have h2 : (0 : ℝ) < (bary n).val i := by dsimp [bary]; positivity
  linarith

def collarHomeo (n : ℕ) :
    {t : Delta (n + 1) // t ≠ bary n} ≃ₜ BoundDelta (n + 1) × Set.Ico (0 : ℝ) 1 where
  toFun t :=
    let s : ℝ := ((n : ℝ) + 2) * minCoord n t.val
    have hs0 : 0 ≤ s := mul_nonneg (by positivity) (minCoord_nonneg n t.val)
    have hs1 : s < 1 := lt_of_le_of_ne (mul_minCoord_le_one n t.val)
      (fun h => t.property ((mul_minCoord_eq_one_iff n t.val).mp h))
    have h1ms : 0 < 1 - s := sub_pos.mpr hs1
    let uVal : Fin (n + 2) → ℝ := fun i => (t.val.val i - minCoord n t.val) / (1 - s)
    have hu_nn : ∀ i, 0 ≤ uVal i := fun i =>
      div_nonneg (sub_nonneg.mpr (minCoord_le n t.val i)) h1ms.le
    have hu_sum : ∑ i : Fin (n + 2), uVal i = 1 := by
      simp only [uVal, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, t.val.property.2,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hne : (1 - s) ≠ 0 := ne_of_gt h1ms
      dsimp only [s] at hne ⊢
      exact mul_inv_cancel₀ hne
    have hu_bd : ∃ i : Fin (n + 2), uVal i = 0 := by
      obtain ⟨i, hi⟩ := exists_eq_minCoord n t.val
      exact ⟨i, by simp [uVal, hi]⟩
    (⟨⟨uVal, hu_nn, hu_sum⟩, hu_bd⟩, ⟨s, hs0, hs1⟩)
  invFun p :=
    let u := p.1
    let s := p.2.val
    have hs0 : 0 ≤ s := p.2.property.1
    have hs1 : s < 1 := p.2.property.2
    let tVal : Fin (n + 2) → ℝ := fun i => (1 - s) * u.val.val i + s / ((n : ℝ) + 2)
    have ht_nn : ∀ i, 0 ≤ tVal i := fun i =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr hs1.le) (u.val.property.1 i)) (by positivity)
    have ht_sum : ∑ i : Fin (n + 2), tVal i = 1 := by
      simp only [tVal, Finset.sum_add_distrib, ← Finset.mul_sum, u.val.property.2, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      field_simp; ring
    have ht_ne : (⟨tVal, ht_nn, ht_sum⟩ : Delta (n + 1)) ≠ bary n := by
      intro h
      obtain ⟨i, hi⟩ := u.property
      have h1 := congrArg (fun x : Delta (n + 1) => x.val i) h
      change (1 - s) * u.val.val i + s / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) at h1
      rw [hi, mul_zero, zero_add] at h1
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hs_eq : s = 1 := by
        have := (div_left_inj' (ne_of_gt hpos)).mp h1
        exact this
      linarith
    ⟨⟨tVal, ht_nn, ht_sum⟩, ht_ne⟩
  left_inv t := by
    apply Subtype.ext; apply Subtype.ext; funext i
    dsimp only
    set s := ((n : ℝ) + 2) * minCoord n t.val
    have hs1 : s < 1 := lt_of_le_of_ne (mul_minCoord_le_one n t.val)
      (fun h => t.property ((mul_minCoord_eq_one_iff n t.val).mp h))
    have h1ms : (1 - s) ≠ 0 := ne_of_gt (sub_pos.mpr hs1)
    have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
    dsimp only [s] at h1ms ⊢
    field_simp
    ring
  right_inv p := by
    rcases p with ⟨u, ⟨s, hs0, hs1⟩⟩
    let t : Delta (n + 1) :=
      ⟨fun i => (1 - s) * u.val.val i + s / ((n : ℝ) + 2),
        fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hs1.le) (u.val.property.1 i)) (by positivity),
        by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, u.val.property.2, mul_one,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
          rw [show ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 by ring]; field_simp; ring⟩
    have hm : minCoord n t = s / ((n : ℝ) + 2) := by
      apply le_antisymm
      · obtain ⟨i, hi⟩ := u.property
        have := minCoord_le n t i
        change minCoord n t ≤ (1 - s) * u.val.val i + s / ((n : ℝ) + 2) at this
        simpa [hi] using this
      · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ => ?_
        have : 0 ≤ (1 - s) * u.val.val i := mul_nonneg (sub_nonneg.mpr hs1.le) (u.val.property.1 i)
        change s / ((n : ℝ) + 2) ≤ (1 - s) * u.val.val i + s / ((n : ℝ) + 2)
        linarith
    have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h1ms : (1 - s) ≠ 0 := ne_of_gt (sub_pos.mpr hs1)
    apply Prod.ext
    · apply Subtype.ext; apply Subtype.ext; funext i
      change ((1 - s) * u.val.val i + s / ((n : ℝ) + 2) - minCoord n t) /
          (1 - ((n : ℝ) + 2) * minCoord n t) = u.val.val i
      rw [hm]
      field_simp; ring
    · apply Subtype.ext
      change ((n : ℝ) + 2) * minCoord n t = s
      rw [hm]
      field_simp
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
      have hnum : Continuous fun t : {t : Delta (n + 1) // t ≠ bary n} =>
          t.val.val i - minCoord n t.val :=
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).sub
          ((continuous_minCoord n).comp continuous_subtype_val)
      have hden : Continuous fun t : {t : Delta (n + 1) // t ≠ bary n} =>
          1 - ((n : ℝ) + 2) * minCoord n t.val :=
        continuous_const.sub (continuous_const.mul ((continuous_minCoord n).comp continuous_subtype_val))
      refine hnum.div hden fun t => ne_of_gt (sub_pos.mpr ?_)
      exact lt_of_le_of_ne (mul_minCoord_le_one n t.val)
        (fun h => t.property ((mul_minCoord_eq_one_iff n t.val).mp h))
    · exact Continuous.subtype_mk
        (continuous_const.mul ((continuous_minCoord n).comp continuous_subtype_val)) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    have h1 : Continuous fun p : BoundDelta (n + 1) × Set.Ico (0 : ℝ) 1 =>
        (1 - p.2.val) * p.1.val.val i :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
    have h2 : Continuous fun p : BoundDelta (n + 1) × Set.Ico (0 : ℝ) 1 =>
        p.2.val / ((n : ℝ) + 2) :=
      (continuous_subtype_val.comp continuous_snd).div_const _
    exact h1.add h2

lemma collarHomeo_bound (n : ℕ) (u : BoundDelta (n + 1)) :
    collarHomeo n ⟨u.val, bound_ne_bary n u⟩ = (u, ⟨0, le_rfl, zero_lt_one⟩) := by
  have hm : minCoord n u.val = 0 := (minCoord_eq_zero_iff n u.val).mpr u.property
  apply Prod.ext
  · apply Subtype.ext; apply Subtype.ext; funext i
    change (u.val.val i - minCoord n u.val) / (1 - ((n : ℝ) + 2) * minCoord n u.val) = u.val.val i
    simp [hm]
  · apply Subtype.ext
    change ((n : ℝ) + 2) * minCoord n u.val = 0
    simp [hm]

lemma collarHomeo_snd_eq_zero_iff (n : ℕ) (t : {t : Delta (n + 1) // t ≠ bary n}) :
    (collarHomeo n t).2.val = 0 ↔ ∃ i : Fin (n + 2), t.val.val i = 0 := by
  change ((n : ℝ) + 2) * minCoord n t.val = 0 ↔ _
  have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hpos, minCoord_eq_zero_iff]

lemma isOpen_intDelta (n : ℕ) :
    IsOpen (Set.ofPred (fun t : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t.val i)) := by
  have heq : Set.ofPred (fun t : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t.val i) =
      ⋂ i : Fin (n + 2), Set.ofPred (fun t : Delta (n + 1) => 0 < t.val i) := by
    ext t; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

-- Part 4: Quotient map restriction to open sets and cell attachment induction

lemma isQuotientMap_of_surj_isOpen_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hsurj : Function.Surjective f) (hopen : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U)) :
    Topology.IsQuotientMap f :=
  ⟨Topology.isCoinducing_iff.mpr fun U => (hopen U).symm, hsurj⟩

lemma isQuotientMap_restrict_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsQuotientMap f) {V : Set Y} (hV : IsOpen V) :
    Topology.IsQuotientMap (fun x : {x : X // f x ∈ V} => (⟨f x.val, x.property⟩ : V)) := by
  refine isQuotientMap_of_surj_isOpen_iff ?_ ?_
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf.surjective y
    exact ⟨⟨x, hy⟩, rfl⟩
  · intro U
    constructor
    · intro hU
      exact hU.preimage ((hf.continuous.comp continuous_subtype_val).subtype_mk _)
    · intro hpre
      have hVopen : IsOpen (f ⁻¹' V) := hV.preimage hf.continuous
      let U' : Set Y := Subtype.val '' U
      have hU'_pre : f ⁻¹' U' = Subtype.val '' ((fun x : {x : X // f x ∈ V} => (⟨f x.val, x.property⟩ : V)) ⁻¹' U) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, U', Subtype.exists]
        constructor
        · rintro ⟨y, hyV, hyU, hfx⟩
          refine ⟨x, hfx ▸ hyV, ?_, rfl⟩
          convert hyU
          exact hfx.symm
        · rintro ⟨x', hx'V, hx'U, rfl⟩
          exact ⟨f x', hx'V, hx'U, rfl⟩
      have hU'_open : IsOpen U' := by
        rw [← hf.isOpen_preimage, hU'_pre]
        exact hVopen.isOpenMap_subtype_val _ hpre
      have hEq : U = Subtype.val ⁻¹' U' := by
        ext ⟨y, hy⟩
        simp [U']
      rw [hEq]
      exact hU'_open.preimage continuous_subtype_val

lemma pullback_iso_subcomplex {M B : SSet.{0}} (q : M ⟶ B) (A : B.Subcomplex) :
    let MA := A.preimage q
    let qA : (MA : SSet.{0}) ⟶ (A : SSet.{0}) :=
      { app := fun m => TypeCat.ofHom fun x => ⟨q.app m x.val, x.property⟩
        naturality := fun _ _ f => by
          ext ⟨x, hx⟩; apply Subtype.ext; exact ConcreteCategory.congr_hom (q.naturality f) x }
    ∀ (k : ℕ) (s : Δ[k] ⟶ (A : SSet.{0})),
      (∀ (k' : ℕ) (s' : Δ[k'] ⟶ B),
        ∃ (F : SSet.{0}) (e : Limits.pullback q s' ≅ Δ[k'] ⨯ F),
          e.hom ≫ Limits.prod.fst = Limits.pullback.snd q s') →
      ∃ (F : SSet.{0}) (e : Limits.pullback qA s ≅ Δ[k] ⨯ F),
        e.hom ≫ Limits.prod.fst = Limits.pullback.snd qA s := by
  intro MA qA k s hq
  have hcomm_sq : qA ≫ A.ι = MA.ι ≫ q := by ext m ⟨x, hx⟩; rfl
  obtain ⟨F, e, he⟩ := hq k (s ≫ A.ι)
  let toPB : Limits.pullback qA s ⟶ Limits.pullback q (s ≫ A.ι) :=
    Limits.pullback.lift (Limits.pullback.fst qA s ≫ MA.ι) (Limits.pullback.snd qA s) (by
      rw [Category.assoc, ← hcomm_sq, ← Category.assoc, Limits.pullback.condition, Category.assoc])
  have hcond_app : ∀ (m : SimplexCategoryᵒᵖ) (u : (Limits.pullback q (s ≫ A.ι)).obj m),
      q.app m ((Limits.pullback.fst q (s ≫ A.ι)).app m u) =
        (s.app m ((Limits.pullback.snd q (s ≫ A.ι)).app m u)).val := fun m u =>
    ConcreteCategory.congr_hom
      (congrArg (fun f : Limits.pullback q (s ≫ A.ι) ⟶ B => f.app m)
        (Limits.pullback.condition (f := q) (g := s ≫ A.ι))) u
  let toMA : Limits.pullback q (s ≫ A.ι) ⟶ (MA : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun u => ⟨(Limits.pullback.fst q (s ≫ A.ι)).app m u, by
        change q.app m ((Limits.pullback.fst q (s ≫ A.ι)).app m u) ∈ A.obj m
        rw [hcond_app m u]
        exact (s.app m ((Limits.pullback.snd q (s ≫ A.ι)).app m u)).property⟩
      naturality := fun _ _ f => by
        ext u; apply Subtype.ext
        exact ConcreteCategory.congr_hom ((Limits.pullback.fst q (s ≫ A.ι)).naturality f) u }
  let fromPB : Limits.pullback q (s ≫ A.ι) ⟶ Limits.pullback qA s :=
    Limits.pullback.lift toMA (Limits.pullback.snd q (s ≫ A.ι)) (by
      ext m u; apply Subtype.ext; exact hcond_app m u)
  have htoMA_ι : toMA ≫ MA.ι = Limits.pullback.fst q (s ≫ A.ι) := by ext m u; rfl
  let isoPB : Limits.pullback qA s ≅ Limits.pullback q (s ≫ A.ι) :=
    { hom := toPB
      inv := fromPB
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · dsimp only [toPB, fromPB]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_fst]
          apply (cancel_mono MA.ι).mp
          rw [Category.assoc, htoMA_ι, Limits.pullback.lift_fst]
        · dsimp only [toPB, fromPB]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · dsimp only [toPB, fromPB]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_fst, ← Category.assoc,
            Limits.pullback.lift_fst, htoMA_ι]
        · dsimp only [toPB, fromPB]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd] }
  refine ⟨F, isoPB.trans e, ?_⟩
  simp only [Iso.trans_hom, Category.assoc, he, isoPB, toPB, Limits.pullback.lift_snd]

-- Modular cell-attachment structure and helpers to keep every proof term small and fast

abbrev subcomplexPreimageMap {M B : SSet.{0}} (q : M ⟶ B) (A : B.Subcomplex) :
    (A.preimage q : SSet.{0}) ⟶ (A : SSet.{0}) :=
  { app := fun m => TypeCat.ofHom fun x => ⟨q.app m x.val, x.property⟩
    naturality := fun _ _ f => by
      ext ⟨x, hx⟩; apply Subtype.ext; exact ConcreteCategory.congr_hom (q.naturality f) x }

lemma subcomplexPreimageMap_comm {M B : SSet.{0}} (q : M ⟶ B) (A : B.Subcomplex) :
    subcomplexPreimageMap q A ≫ A.ι = (A.preimage q).ι ≫ q := by
  ext m ⟨x, hx⟩; rfl

abbrev σTopMap {B : SSet.{0}} {k : ℕ} (σ : Δ[k] ⟶ B) : C(Delta k, Real B) :=
  (realMap σ).comp ⟨(realDeltaHomeo k).symm, (realDeltaHomeo k).symm.continuous⟩

abbrev φTopMap {B : SSet.{0}} {A : B.Subcomplex} {k : ℕ} (φ : (∂Δ[k] : SSet.{0}) ⟶ (A : SSet.{0})) :
    C(BoundDelta k, Real A) :=
  (realMap φ).comp ⟨(realBoundaryHomeo k).symm, (realBoundaryHomeo k).symm.continuous⟩

structure CellAttach (M B : SSet.{0}) (q : M ⟶ B) (k : ℕ) where
  A : B.Subcomplex
  σ : Δ[k] ⟶ B
  φ : (∂Δ[k] : SSet.{0}) ⟶ (A : SSet.{0})
  hφ_comm : φ ≫ A.ι = (∂Δ[k]).ι ≫ σ
  hT2A : T2Space (Real A)
  hLocA : ∀ b : Real A,
    ∃ (V : Set (Real A)) (_ : IsOpen V) (_ : b ∈ V)
      (Z : Type) (_ : TopologicalSpace Z)
      (e : {e : Real (A.preimage q) // realMap (subcomplexPreimageMap q A) e ∈ V} ≃ₜ V × Z),
      ∀ x, (e x).1.val = realMap (subcomplexPreimageMap q A) x.val
  hπB_quot : Topology.IsQuotientMap (Sum.elim (realMap A.ι) (σTopMap σ))
  hσTop_bound : ∀ u : BoundDelta k, σTopMap σ u.val = realMap A.ι (φTopMap φ u)
  hσTop_mem_A_iff : ∀ t : Delta k,
    σTopMap σ t ∈ Set.range (realMap A.ι) ↔ ∃ i : Fin (k + 1), t.val i = 0
  hσTop_inj_int : ∀ t₁ t₂ : IntDelta k,
    σTopMap σ t₁.val = σTopMap σ t₂.val → t₁ = t₂
  hπM_quot : Topology.IsQuotientMap (Sum.elim (realMap (A.preimage q).ι) (realMap (Limits.pullback.fst q σ)))
  hpΔ_comm : ∀ z : Real (Limits.pullback q σ),
    realMap q (realMap (Limits.pullback.fst q σ) z) =
      σTopMap σ (realDeltaHomeo k (realMap (Limits.pullback.snd q σ) z))
  hpΔ_mem_MA_iff : ∀ z : Real (Limits.pullback q σ),
    realMap (Limits.pullback.fst q σ) z ∈ Set.range (realMap (A.preimage q).ι) ↔
      ∃ i : Fin (k + 1), (realDeltaHomeo k (realMap (Limits.pullback.snd q σ) z)).val i = 0
  hpΔ_inj_int : ∀ z₁ z₂ : Real (Limits.pullback q σ),
    (∀ i : Fin (k + 1), 0 < (realDeltaHomeo k (realMap (Limits.pullback.snd q σ) z₁)).val i) →
    realMap (Limits.pullback.fst q σ) z₁ = realMap (Limits.pullback.fst q σ) z₂ → z₁ = z₂
  F : SSet.{0}
  eΔ : Real (Limits.pullback q σ) ≃ₜ Delta k × Real F
  heΔ_fst_eq : ∀ z : Real (Limits.pullback q σ),
    (eΔ z).1 = realDeltaHomeo k (realMap (Limits.pullback.snd q σ) z)

namespace CellAttach

variable {M B : SSet.{0}} {q : M ⟶ B} {k : ℕ} (d : CellAttach M B q k)

abbrev MA : M.Subcomplex := d.A.preimage q
abbrev qA : (d.MA : SSet.{0}) ⟶ (d.A : SSet.{0}) := subcomplexPreimageMap q d.A
lemma hqA_comm : d.qA ≫ d.A.ι = d.MA.ι ≫ q := subcomplexPreimageMap_comm q d.A

abbrev σTop : C(Delta k, Real B) := σTopMap d.σ

abbrev φTop : C(BoundDelta k, Real d.A) := φTopMap d.φ

abbrev πB : Real d.A ⊕ Delta k → Real B := Sum.elim (realMap d.A.ι) d.σTop
abbrev MΔ : SSet.{0} := Limits.pullback q d.σ
abbrev pΔ : d.MΔ ⟶ M := Limits.pullback.fst q d.σ
abbrev qΔ : d.MΔ ⟶ Δ[k] := Limits.pullback.snd q d.σ
abbrev πM : Real d.MA ⊕ Real d.MΔ → Real M := Sum.elim (realMap d.MA.ι) (realMap d.pΔ)

end CellAttach

-- Collar open set helpers for k = n + 1
section CollarOpen

variable {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1))

def collarSet (UA : Set (Real d.A)) (r : ℝ) : Set (Delta (n + 1)) :=
  {t | ∃ h : t ≠ bary n, (collarHomeo n ⟨t, h⟩).1 ∈ d.φTop ⁻¹' UA ∧ (collarHomeo n ⟨t, h⟩).2.val < r}

def extOpen (UA : Set (Real d.A)) (r : ℝ) : Set (Real B) :=
  (realMap d.A.ι '' UA) ∪ (d.σTop '' collarSet d UA r)

lemma collarSet_isOpen (UA : Set (Real d.A)) (r : ℝ) (hUA : IsOpen UA) :
    IsOpen (collarSet d UA r) := by
  have hne_open : IsOpen (Set.ofPred (fun t : Delta (n + 1) => t ≠ bary n)) := isOpen_ne
  let S : Set {t : Delta (n + 1) // t ≠ bary n} :=
    collarHomeo n ⁻¹' ((d.φTop ⁻¹' UA) ×ˢ Set.ofPred (fun s : Set.Ico (0 : ℝ) 1 => s.val < r))
  have hS_open : IsOpen S :=
    ((hUA.preimage d.φTop.continuous).prod (isOpen_lt continuous_subtype_val continuous_const)).preimage
      (collarHomeo n).continuous
  have heq : collarSet d UA r = Subtype.val '' S := by
    ext t
    simp only [collarSet, S, Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage, Set.mem_prod]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨⟨t, h⟩, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨t', h⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨h, h1, h2⟩
  rw [heq]
  exact hne_open.isOpenMap_subtype_val _ hS_open

lemma extOpen_preA (UA : Set (Real d.A)) (r : ℝ) (hr : 0 < r) :
    realMap d.A.ι ⁻¹' extOpen d UA r = UA := by
  ext a
  simp only [Set.mem_preimage, extOpen, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨a', ha', heq⟩ | ⟨t, ⟨h, h1, _⟩, ht⟩)
    · rwa [← (realMap_subcomplex_isClosedEmbedding d.A).injective heq]
    · obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t).mp ⟨a, ht.symm⟩
      let u : BoundDelta (n + 1) := ⟨t, i, hi⟩
      have h1' : u ∈ d.φTop ⁻¹' UA := by
        have heq_sub : (⟨t, h⟩ : {t : Delta (n + 1) // t ≠ bary n}) = ⟨u.val, bound_ne_bary n u⟩ := rfl
        rw [heq_sub, collarHomeo_bound] at h1
        exact h1
      have ha_eq : d.φTop u = a :=
        (realMap_subcomplex_isClosedEmbedding d.A).injective ((d.hσTop_bound u).symm.trans ht)
      rw [← ha_eq]; exact h1'
  · intro ha; exact Or.inl ⟨a, ha, rfl⟩

lemma extOpen_preΔ (UA : Set (Real d.A)) (r : ℝ) (hr : 0 < r) :
    d.σTop ⁻¹' extOpen d UA r = collarSet d UA r := by
  ext t
  simp only [Set.mem_preimage, extOpen, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨a, ha, hta⟩ | ⟨t', ht', htt'⟩)
    · obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t).mp ⟨a, hta⟩
      let u : BoundDelta (n + 1) := ⟨t, i, hi⟩
      have ha_eq : a = d.φTop u :=
        (realMap_subcomplex_isClosedEmbedding d.A).injective (hta.trans (d.hσTop_bound u))
      refine ⟨bound_ne_bary n u, ?_, ?_⟩
      · change (collarHomeo n ⟨u.val, bound_ne_bary n u⟩).1 ∈ d.φTop ⁻¹' UA
        rw [collarHomeo_bound]; change d.φTop u ∈ UA; rw [← ha_eq]; exact ha
      · change (collarHomeo n ⟨u.val, bound_ne_bary n u⟩).2.val < r
        rw [collarHomeo_bound]; exact hr
    · by_cases htbd : ∃ i : Fin (n + 2), t.val i = 0
      · let u : BoundDelta (n + 1) := ⟨t, htbd⟩
        have hmemA : d.σTop t' ∈ Set.range (realMap d.A.ι) := ⟨d.φTop u, (d.hσTop_bound u).symm.trans htt'.symm⟩
        obtain ⟨i', hi'⟩ := (d.hσTop_mem_A_iff t').mp hmemA
        let u' : BoundDelta (n + 1) := ⟨t', i', hi'⟩
        have hφeq : d.φTop u = d.φTop u' :=
          (realMap_subcomplex_isClosedEmbedding d.A).injective
            ((d.hσTop_bound u).symm.trans (htt'.symm.trans (d.hσTop_bound u')))
        rcases ht' with ⟨h', h1', _⟩
        have hu'_mem : d.φTop u' ∈ UA := by
          have heq_sub : (⟨t', h'⟩ : {t : Delta (n + 1) // t ≠ bary n}) = ⟨u'.val, bound_ne_bary n u'⟩ := rfl
          rw [heq_sub, collarHomeo_bound] at h1'; exact h1'
        refine ⟨bound_ne_bary n u, ?_, ?_⟩
        · change (collarHomeo n ⟨u.val, bound_ne_bary n u⟩).1 ∈ d.φTop ⁻¹' UA
          rw [collarHomeo_bound]; change d.φTop u ∈ UA; rw [hφeq]; exact hu'_mem
        · change (collarHomeo n ⟨u.val, bound_ne_bary n u⟩).2.val < r
          rw [collarHomeo_bound]; exact hr
      · push Not at htbd
        have ht_int : ∀ i, 0 < t.val i := fun i => lt_of_le_of_ne (t.property.1 i) (Ne.symm (htbd i))
        have ht'_int : ∀ i, 0 < t'.val i := by
          by_contra h
          push Not at h; obtain ⟨i, hi⟩ := h
          have h0 : t'.val i = 0 := le_antisymm hi (t'.property.1 i)
          obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t).mp (htt' ▸ (d.hσTop_mem_A_iff t').mpr ⟨i, h0⟩)
          linarith [ht_int j]
        have heq_t : t' = t := congrArg Subtype.val (d.hσTop_inj_int ⟨t', ht'_int⟩ ⟨t, ht_int⟩ htt')
        rwa [← heq_t]
  · intro ht; exact Or.inr ⟨t, ht, rfl⟩

lemma extOpen_isOpen (UA : Set (Real d.A)) (r : ℝ) (hUA : IsOpen UA) (hr : 0 < r) :
    IsOpen (extOpen d UA r) := by
  rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
  exact ⟨(extOpen_preA d UA r hr).symm ▸ hUA,
         (extOpen_preΔ d UA r hr).symm ▸ collarSet_isOpen d UA r hUA⟩

end CollarOpen

-- Step A: k = 0 case
lemma cell_step_zero {M B : SSet.{0}} {q : M ⟶ B} (d : CellAttach M B q 0) :
    T2Space (Real B) ∧
    ∀ b : Real B,
      ∃ (V : Set (Real B)) (_ : IsOpen V) (_ : b ∈ V)
        (Z : Type) (_ : TopologicalSpace Z)
        (e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z),
        ∀ x, (e x).1.val = realMap q x.val := by
  letI : T2Space (Real d.A) := d.hT2A
  have hdisj : ∀ (a : Real d.A) (t : Delta 0), realMap d.A.ι a ≠ d.σTop t := by
    intro a t h
    have hmem : d.σTop t ∈ Set.range (realMap d.A.ι) := ⟨a, h⟩
    obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t).mp hmem
    have hsum : t.val 0 = 1 := (Fin.sum_univ_one (fun i : Fin 1 => t.val i)).symm.trans t.property.2
    have hi0 : i = 0 := Fin.ext (by omega)
    rw [hi0] at hi
    linarith
  have hopenA : IsOpen (Set.range (realMap d.A.ι)) := by
    rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
    constructor
    · have heq : Sum.inl ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' Set.range (realMap d.A.ι)) = Set.univ :=
        Set.eq_univ_of_forall fun a => ⟨a, rfl⟩
      rw [heq]; exact isOpen_univ
    · have heq : Sum.inr ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' Set.range (realMap d.A.ι)) = ∅ := by
        ext t; exact ⟨fun ⟨a, ha⟩ => hdisj a t ha, False.elim⟩
      rw [heq]; exact isOpen_empty
  have hopenΔ : IsOpen (Set.range d.σTop) := by
    rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
    constructor
    · have heq : Sum.inl ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' Set.range d.σTop) = ∅ := by
        ext a; exact ⟨fun ⟨t, ht⟩ => hdisj a t ht.symm, False.elim⟩
      rw [heq]; exact isOpen_empty
    · have heq : Sum.inr ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' Set.range d.σTop) = Set.univ :=
        Set.eq_univ_of_forall fun t => ⟨t, rfl⟩
      rw [heq]; exact isOpen_univ
  have hT2B : T2Space (Real B) := ⟨fun x y hxy => by
    by_cases hx : x ∈ Set.range (realMap d.A.ι)
    · by_cases hy : y ∈ Set.range (realMap d.A.ι)
      · obtain ⟨ax, rfl⟩ := hx; obtain ⟨ay, rfl⟩ := hy
        have hne : ax ≠ ay := fun h => hxy (congrArg (realMap d.A.ι) h)
        obtain ⟨Ux, Uy, hUx, hUy, hax, hay, hdis⟩ := t2_separation hne
        refine ⟨realMap d.A.ι '' Ux, realMap d.A.ι '' Uy, ?_, ?_, ⟨ax, hax, rfl⟩, ⟨ay, hay, rfl⟩, ?_⟩
        · rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
          refine ⟨?_, ?_⟩
          · have heq : Sum.inl ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' (realMap d.A.ι '' Ux)) = Ux := by
              ext a; exact ⟨fun ⟨a', ha', h⟩ => (realMap_subcomplex_isClosedEmbedding d.A).injective h ▸ ha',
                fun ha => ⟨a, ha, rfl⟩⟩
            rw [heq]; exact hUx
          · have heq : Sum.inr ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' (realMap d.A.ι '' Ux)) = ∅ := by
              ext t; exact ⟨fun ⟨a, _, ha⟩ => hdisj a t ha, False.elim⟩
            rw [heq]; exact isOpen_empty
        · rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
          refine ⟨?_, ?_⟩
          · have heq : Sum.inl ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' (realMap d.A.ι '' Uy)) = Uy := by
              ext a; exact ⟨fun ⟨a', ha', h⟩ => (realMap_subcomplex_isClosedEmbedding d.A).injective h ▸ ha',
                fun ha => ⟨a, ha, rfl⟩⟩
            rw [heq]; exact hUy
          · have heq : Sum.inr ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' (realMap d.A.ι '' Uy)) = ∅ := by
              ext t; exact ⟨fun ⟨a, _, ha⟩ => hdisj a t ha, False.elim⟩
            rw [heq]; exact isOpen_empty
        · exact Set.disjoint_image_of_injective (realMap_subcomplex_isClosedEmbedding d.A).injective hdis
      · obtain ⟨s, rfl⟩ := d.hπB_quot.surjective y
        cases s with
        | inl a => exact False.elim (hy ⟨a, rfl⟩)
        | inr t =>
          refine ⟨Set.range (realMap d.A.ι), Set.range d.σTop, hopenA, hopenΔ, hx, ⟨t, rfl⟩, ?_⟩
          rw [Set.disjoint_iff]; rintro _ ⟨⟨a, rfl⟩, ⟨t', ht'⟩⟩; exact hdisj a t' ht'.symm
    · obtain ⟨s, rfl⟩ := d.hπB_quot.surjective x
      cases s with
      | inl a => exact False.elim (hx ⟨a, rfl⟩)
      | inr t =>
        by_cases hy : y ∈ Set.range (realMap d.A.ι)
        · refine ⟨Set.range d.σTop, Set.range (realMap d.A.ι), hopenΔ, hopenA, ⟨t, rfl⟩, hy, ?_⟩
          rw [Set.disjoint_iff]; rintro _ ⟨⟨t', rfl⟩, ⟨a, ha⟩⟩; exact hdisj a t' ha
        · obtain ⟨sy, rfl⟩ := d.hπB_quot.surjective y
          cases sy with
          | inl a => exact False.elim (hy ⟨a, rfl⟩)
          | inr t' => exact False.elim (hxy (congrArg d.σTop (Subsingleton.elim t t')))⟩
  refine ⟨hT2B, fun b => ?_⟩
  by_cases hb : b ∈ Set.range (realMap d.A.ι)
  · obtain ⟨a, rfl⟩ := hb
    obtain ⟨VA, hVA_open, ha_mem, Z, hZ, eA, heA_proj⟩ := d.hLocA a
    letI : TopologicalSpace Z := hZ
    let V : Set (Real B) := realMap d.A.ι '' VA
    have hV_open : IsOpen V := by
      rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
      refine ⟨?_, ?_⟩
      · have heq : Sum.inl ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' V) = VA := by
          ext a'; exact ⟨fun ⟨a'', ha'', h⟩ => (realMap_subcomplex_isClosedEmbedding d.A).injective h ▸ ha'',
            fun ha' => ⟨a', ha', rfl⟩⟩
        rw [heq]; exact hVA_open
      · have heq : Sum.inr ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' V) = ∅ := by
          ext t; exact ⟨fun ⟨a', _, ha'⟩ => hdisj a' t ha', False.elim⟩
        rw [heq]; exact isOpen_empty
    have hιA_emb := realMap_subcomplex_isClosedEmbedding d.A
    have hιMA_emb := realMap_subcomplex_isClosedEmbedding d.MA
    let eV : VA ≃ₜ V :=
      (Equiv.ofBijective (fun x : VA => (⟨realMap d.A.ι x.val, ⟨x.val, x.property, rfl⟩⟩ : V))
        ⟨fun x₁ x₂ h => Subtype.ext (hιA_emb.injective (congrArg Subtype.val h)),
         fun ⟨_, a', ha', rfl⟩ => ⟨⟨a', ha'⟩, rfl⟩⟩).toHomeomorphOfIsInducing
        ((Topology.IsInducing.subtypeVal.of_comp_iff).mp (hιA_emb.isInducing.comp Topology.IsInducing.subtypeVal))
    have hmem_W : ∀ x : {e : Real M // realMap q e ∈ V},
        ∃ y : {y : Real d.MA // realMap d.qA y ∈ VA}, realMap d.MA.ι y.val = x.val := by
      rintro ⟨x, a', ha', ha'eq⟩
      have hx_pre : x ∈ Set.range (realMap d.MA.ι) :=
        (realMap_preimage_iff q d.A x).mp ⟨a', ha'eq⟩
      obtain ⟨y, hy⟩ := hx_pre
      have hqy : realMap d.qA y = a' := hιA_emb.injective (by
        rw [← realMap_comp, d.hqA_comm, realMap_comp, hy, ha'eq])
      exact ⟨⟨y, hqy.symm ▸ ha'⟩, hy⟩
    let eW : {y : Real d.MA // realMap d.qA y ∈ VA} ≃ₜ {e : Real M // realMap q e ∈ V} :=
      (Equiv.ofBijective (fun y : {y : Real d.MA // realMap d.qA y ∈ VA} =>
        (⟨realMap d.MA.ι y.val, ⟨realMap d.qA y.val, y.property, by
          rw [← realMap_comp, d.hqA_comm, realMap_comp]⟩⟩ : {e : Real M // realMap q e ∈ V}))
        ⟨fun y₁ y₂ h => Subtype.ext (hιMA_emb.injective (congrArg Subtype.val h)),
         fun x => by obtain ⟨y, hy⟩ := hmem_W x; exact ⟨y, Subtype.ext hy⟩⟩).toHomeomorphOfIsInducing
        ((Topology.IsInducing.subtypeVal.of_comp_iff).mp (hιMA_emb.isInducing.comp Topology.IsInducing.subtypeVal))
    let e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z :=
      eW.symm.trans (eA.trans (Homeomorph.prodCongr eV (Homeomorph.refl Z)))
    refine ⟨V, hV_open, ⟨a, ha_mem, rfl⟩, Z, hZ, e, fun x => ?_⟩
    obtain ⟨y, hy⟩ := hmem_W x
    have hsym : eW.symm x = y := eW.symm_apply_eq.mpr (Subtype.ext hy.symm)
    change realMap d.A.ι (eA (eW.symm x)).1.val = realMap q x.val
    rw [hsym, heA_proj, ← realMap_comp, d.hqA_comm, realMap_comp, hy]
  · obtain ⟨s, rfl⟩ := d.hπB_quot.surjective b
    cases s with
    | inl a => exact False.elim (hb ⟨a, rfl⟩)
    | inr t0 =>
      let V : Set (Real B) := Set.range d.σTop
      have hW_mem : ∀ z : Real d.MΔ, realMap q (realMap d.pΔ z) ∈ V := fun z =>
        ⟨realDeltaHomeo 0 (realMap d.qΔ z), (d.hpΔ_comm z).symm⟩
      have hMΔ_bij : Function.Bijective (fun z : Real d.MΔ =>
          (⟨realMap d.pΔ z, hW_mem z⟩ : {e : Real M // realMap q e ∈ V})) := by
        constructor
        · intro z₁ z₂ h
          refine d.hpΔ_inj_int z₁ z₂ (fun i => ?_) (congrArg Subtype.val h)
          have hsum : (realDeltaHomeo 0 (realMap d.qΔ z₁)).val 0 = 1 :=
            (Fin.sum_univ_one (fun j : Fin 1 => (realDeltaHomeo 0 (realMap d.qΔ z₁)).val j)).symm.trans
              (realDeltaHomeo 0 (realMap d.qΔ z₁)).property.2
          have hi0 : i = 0 := Fin.ext (by omega)
          rw [hi0, hsum]; exact zero_lt_one
        · rintro ⟨x, t', ht'⟩
          obtain ⟨s, rfl⟩ := d.hπM_quot.surjective x
          cases s with
          | inl y =>
            exfalso
            have h1 : realMap q (realMap d.MA.ι y) = realMap d.A.ι (realMap d.qA y) := by
              rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
            exact hdisj (realMap d.qA y) t' (h1.symm.trans ht'.symm)
          | inr z => exact ⟨z, rfl⟩
      have hMΔ_quot : Topology.IsQuotientMap (fun z : Real d.MΔ =>
          (⟨realMap d.pΔ z, hW_mem z⟩ : {e : Real M // realMap q e ∈ V})) := by
        let g : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} → Real d.MΔ := fun s =>
          match s with
          | ⟨Sum.inl y, hy⟩ =>
            False.elim (by
              obtain ⟨t', ht'⟩ := hy
              have h1 : realMap q (realMap d.MA.ι y) = realMap d.A.ι (realMap d.qA y) := by
                rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
              exact hdisj (realMap d.qA y) t' (h1.symm.trans ht'.symm))
          | ⟨Sum.inr z, _⟩ => z
        have hg_cont : Continuous g := by
          refine continuous_def.mpr fun U hU => ?_
          have hpre : g ⁻¹' U = Subtype.val ⁻¹' (Sum.inr '' U) := by
            ext ⟨s, hs⟩
            cases s with
            | inl y =>
              exfalso; obtain ⟨t', ht'⟩ := hs
              have h1 : realMap q (realMap d.MA.ι y) = realMap d.A.ι (realMap d.qA y) := by
                rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
              exact hdisj (realMap d.qA y) t' (h1.symm.trans ht'.symm)
            | inr z =>
              change z ∈ U ↔ Sum.inr z ∈ Sum.inr '' U
              exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨z', hz', hEq⟩ => Sum.inr.inj hEq ▸ hz'⟩
          rw [hpre]
          have h1_open : IsOpen (Sum.inl ⁻¹' (Sum.inr '' U : Set (Real d.MA ⊕ Real d.MΔ))) := by
            have heq : Sum.inl ⁻¹' (Sum.inr '' U : Set (Real d.MA ⊕ Real d.MΔ)) = ∅ := by
              ext y; exact ⟨fun ⟨_, _, h⟩ => (by cases h), False.elim⟩
            rw [heq]; exact isOpen_empty
          have h2_open : IsOpen (Sum.inr ⁻¹' (Sum.inr '' U : Set (Real d.MA ⊕ Real d.MΔ))) := by
            have heq : Sum.inr ⁻¹' (Sum.inr '' U : Set (Real d.MA ⊕ Real d.MΔ)) = U := by
              ext z; exact ⟨fun ⟨z', hz', h⟩ => Sum.inr.inj h ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩
            rw [heq]; exact hU
          exact (isOpen_sum_iff.mpr ⟨h1_open, h2_open⟩).preimage continuous_subtype_val
        refine isQuotientMap_of_surj_isOpen_iff hMΔ_bij.2 fun U => ⟨fun hU =>
          hU.preimage (((realMap d.pΔ).continuous).subtype_mk hW_mem), fun hpre => ?_⟩
        exact (isQuotientMap_restrict_open d.hπM_quot (hopenΔ.preimage (realMap q).continuous)).isOpen_preimage.mp (by
          have hEq2 : (fun x : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} =>
              (⟨d.πM x.val, x.property⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹' U =
              g ⁻¹' ((fun z : Real d.MΔ => (⟨realMap d.pΔ z, hW_mem z⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹' U) := by
            ext ⟨s, hs⟩
            cases s with
            | inl y =>
              exfalso; obtain ⟨t', ht'⟩ := hs
              have h1 : realMap q (realMap d.MA.ι y) = realMap d.A.ι (realMap d.qA y) := by
                rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
              exact hdisj (realMap d.qA y) t' (h1.symm.trans ht'.symm)
            | inr z => rfl
          have hopen : IsOpen ((fun x : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} =>
              (⟨d.πM x.val, x.property⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹' U) := by
            rw [hEq2]
            exact hpre.preimage hg_cont
          exact hopen)
      let eW : Real d.MΔ ≃ₜ {e : Real M // realMap q e ∈ V} :=
        { toEquiv := Equiv.ofBijective _ hMΔ_bij
          continuous_toFun := (realMap d.pΔ).continuous.subtype_mk hW_mem
          continuous_invFun := by
            rw [continuous_def]
            intro U hU
            rw [← hMΔ_quot.isOpen_preimage]
            have heq : (fun z : Real d.MΔ => (⟨realMap d.pΔ z, hW_mem z⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹'
                ((Equiv.ofBijective _ hMΔ_bij).symm ⁻¹' U) = U := by
              ext z
              change (Equiv.ofBijective _ hMΔ_bij).symm (Equiv.ofBijective _ hMΔ_bij z) ∈ U ↔ z ∈ U
              rw [Equiv.symm_apply_apply]
            exact heq.symm ▸ hU }
      let eV : Delta 0 ≃ₜ V :=
        { toFun := fun t => ⟨d.σTop t, t, rfl⟩
          invFun := fun _ => t0
          left_inv := fun t => Subsingleton.elim t0 t
          right_inv := fun ⟨v, t', ht'⟩ => Subtype.ext (by change d.σTop t0 = v; rw [← ht', Subsingleton.elim t0 t'])
          continuous_toFun := d.σTop.continuous.subtype_mk (fun t => ⟨t, rfl⟩)
          continuous_invFun := continuous_const }
      let e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Real d.F :=
        eW.symm.trans (d.eΔ.trans (Homeomorph.prodCongr eV (Homeomorph.refl _)))
      refine ⟨V, hopenΔ, ⟨t0, rfl⟩, Real d.F, inferInstance, e, fun x => ?_⟩
      obtain ⟨z, hz⟩ := hMΔ_bij.2 x
      have hsym : eW.symm x = z := eW.symm_apply_eq.mpr hz.symm
      change d.σTop (d.eΔ (eW.symm x)).1 = realMap q x.val
      rw [hsym, d.heΔ_fst_eq, ← d.hpΔ_comm]
      exact congrArg (realMap q) (congrArg Subtype.val hz)

-- Step B: T2Space (Real B) for k = n + 1
lemma cell_step_succ_t2 {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1)) :
    T2Space (Real B) := by
  letI : T2Space (Real d.A) := d.hT2A
  refine ⟨fun x y hxy => ?_⟩
  by_cases hx : x ∈ Set.range (realMap d.A.ι)
  · by_cases hy : y ∈ Set.range (realMap d.A.ι)
    · obtain ⟨ax, rfl⟩ := hx; obtain ⟨ay, rfl⟩ := hy
      have hne : ax ≠ ay := fun h => hxy (congrArg (realMap d.A.ι) h)
      obtain ⟨Ux, Uy, hUx, hUy, hax, hay, hdis⟩ := t2_separation hne
      refine ⟨extOpen d Ux 1, extOpen d Uy 1, extOpen_isOpen d Ux 1 hUx zero_lt_one,
        extOpen_isOpen d Uy 1 hUy zero_lt_one, Or.inl ⟨ax, hax, rfl⟩, Or.inl ⟨ay, hay, rfl⟩, ?_⟩
      rw [Set.disjoint_iff]
      rintro z ⟨hzx, hzy⟩
      obtain ⟨s, rfl⟩ := d.hπB_quot.surjective z
      cases s with
      | inl a =>
        have h1 : a ∈ Ux := by rw [← extOpen_preA d Ux 1 zero_lt_one]; exact hzx
        have h2 : a ∈ Uy := by rw [← extOpen_preA d Uy 1 zero_lt_one]; exact hzy
        exact Set.disjoint_left.mp hdis h1 h2
      | inr t =>
        have h1 : t ∈ collarSet d Ux 1 := by rw [← extOpen_preΔ d Ux 1 zero_lt_one]; exact hzx
        have h2 : t ∈ collarSet d Uy 1 := by rw [← extOpen_preΔ d Uy 1 zero_lt_one]; exact hzy
        exact Set.disjoint_left.mp hdis h1.2.1 h2.2.1
    · obtain ⟨s, rfl⟩ := d.hπB_quot.surjective y
      cases s with
      | inl a => exact False.elim (hy ⟨a, rfl⟩)
      | inr t =>
        have ht_pos : 0 < ((n : ℝ) + 2) * minCoord n t := by
          have h1 : minCoord n t ≠ 0 := fun h0 =>
            hy ((d.hσTop_mem_A_iff t).mpr ((minCoord_eq_zero_iff n t).mp h0))
          exact mul_pos (by positivity) (lt_of_le_of_ne (minCoord_nonneg n t) (Ne.symm h1))
        let r : ℝ := (((n : ℝ) + 2) * minCoord n t) / 2
        have hr_pos : 0 < r := half_pos ht_pos
        have hr_lt : r < ((n : ℝ) + 2) * minCoord n t := half_lt_self ht_pos
        let Uy : Set (Real B) := d.σTop '' Set.ofPred (fun t' : Delta (n + 1) => r < ((n : ℝ) + 2) * minCoord n t')
        have hUy_open : IsOpen Uy := by
          rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
          refine ⟨?_, ?_⟩
          · convert isOpen_empty; ext a
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Uy, Set.mem_image]
            rintro ⟨t', ht', ha⟩
            obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t').mp ⟨a, ha.symm⟩
            have h0 : minCoord n t' = 0 := (minCoord_eq_zero_iff n t').mpr ⟨i, hi⟩
            change r < ((n : ℝ) + 2) * minCoord n t' at ht'
            rw [h0, mul_zero] at ht'; linarith
          · have hpre : d.σTop ⁻¹' Uy = Set.ofPred (fun t' : Delta (n + 1) => r < ((n : ℝ) + 2) * minCoord n t') := by
              ext t'
              simp only [Set.mem_preimage, Uy, Set.mem_image, Set.mem_setOf_eq]
              constructor
              · rintro ⟨t'', ht'', heq⟩
                have ht''_int : ∀ i, 0 < t''.val i := fun i => by
                  have h1 : 0 < minCoord n t'' := by
                    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                    nlinarith
                  exact lt_of_lt_of_le h1 (minCoord_le n t'' i)
                have ht'_int : ∀ i, 0 < t'.val i := by
                  by_contra h; push Not at h; obtain ⟨i, hi⟩ := h
                  have h0 : t'.val i = 0 := le_antisymm hi (t'.property.1 i)
                  obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t'').mp (heq ▸ (d.hσTop_mem_A_iff t').mpr ⟨i, h0⟩)
                  linarith [ht''_int j]
                have hEq : t'' = t' := congrArg Subtype.val (d.hσTop_inj_int ⟨t'', ht''_int⟩ ⟨t', ht'_int⟩ heq)
                rwa [← hEq]
              · intro h; exact ⟨t', h, rfl⟩
            exact hpre.symm ▸ isOpen_lt continuous_const (continuous_const.mul (continuous_minCoord n))
        refine ⟨extOpen d Set.univ r, Uy, extOpen_isOpen d Set.univ r isOpen_univ hr_pos,
          hUy_open, Or.inl (by obtain ⟨a, rfl⟩ := hx; exact ⟨a, trivial, rfl⟩), ⟨t, hr_lt, rfl⟩, ?_⟩
        rw [Set.disjoint_iff]
        rintro z ⟨hz1, ⟨t', ht', rfl⟩⟩
        have h2 : t' ∈ collarSet d Set.univ r := by rw [← extOpen_preΔ d Set.univ r hr_pos]; exact hz1
        have h3 : ((n : ℝ) + 2) * minCoord n t' < r := h2.2.2
        change r < ((n : ℝ) + 2) * minCoord n t' at ht'
        linarith
  · obtain ⟨s, rfl⟩ := d.hπB_quot.surjective x
    cases s with
    | inl a => exact False.elim (hx ⟨a, rfl⟩)
    | inr tx =>
      by_cases hy : y ∈ Set.range (realMap d.A.ι)
      · have ht_pos : 0 < ((n : ℝ) + 2) * minCoord n tx := by
          have h1 : minCoord n tx ≠ 0 := fun h0 =>
            hx ((d.hσTop_mem_A_iff tx).mpr ((minCoord_eq_zero_iff n tx).mp h0))
          exact mul_pos (by positivity) (lt_of_le_of_ne (minCoord_nonneg n tx) (Ne.symm h1))
        let r : ℝ := (((n : ℝ) + 2) * minCoord n tx) / 2
        have hr_pos : 0 < r := half_pos ht_pos
        have hr_lt : r < ((n : ℝ) + 2) * minCoord n tx := half_lt_self ht_pos
        let Ux : Set (Real B) := d.σTop '' Set.ofPred (fun t' : Delta (n + 1) => r < ((n : ℝ) + 2) * minCoord n t')
        have hUx_open : IsOpen Ux := by
          rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
          refine ⟨?_, ?_⟩
          · convert isOpen_empty; ext a
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Ux, Set.mem_image]
            rintro ⟨t', ht', ha⟩
            obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t').mp ⟨a, ha.symm⟩
            have h0 : minCoord n t' = 0 := (minCoord_eq_zero_iff n t').mpr ⟨i, hi⟩
            change r < ((n : ℝ) + 2) * minCoord n t' at ht'
            rw [h0, mul_zero] at ht'; linarith
          · have hpre : d.σTop ⁻¹' Ux = Set.ofPred (fun t' : Delta (n + 1) => r < ((n : ℝ) + 2) * minCoord n t') := by
              ext t'
              simp only [Set.mem_preimage, Ux, Set.mem_image, Set.mem_setOf_eq]
              constructor
              · rintro ⟨t'', ht'', heq⟩
                have ht''_int : ∀ i, 0 < t''.val i := fun i => by
                  have h1 : 0 < minCoord n t'' := by
                    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                    nlinarith
                  exact lt_of_lt_of_le h1 (minCoord_le n t'' i)
                have ht'_int : ∀ i, 0 < t'.val i := by
                  by_contra h; push Not at h; obtain ⟨i, hi⟩ := h
                  have h0 : t'.val i = 0 := le_antisymm hi (t'.property.1 i)
                  obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t'').mp (heq ▸ (d.hσTop_mem_A_iff t').mpr ⟨i, h0⟩)
                  linarith [ht''_int j]
                have hEq : t'' = t' := congrArg Subtype.val (d.hσTop_inj_int ⟨t'', ht''_int⟩ ⟨t', ht'_int⟩ heq)
                rwa [← hEq]
              · intro h; exact ⟨t', h, rfl⟩
            exact hpre.symm ▸ isOpen_lt continuous_const (continuous_const.mul (continuous_minCoord n))
        refine ⟨Ux, extOpen d Set.univ r, hUx_open, extOpen_isOpen d Set.univ r isOpen_univ hr_pos,
          ⟨tx, hr_lt, rfl⟩, Or.inl (by obtain ⟨a, rfl⟩ := hy; exact ⟨a, trivial, rfl⟩), ?_⟩
        rw [Set.disjoint_iff]
        rintro z ⟨⟨t', ht', rfl⟩, hz2⟩
        have h2 : t' ∈ collarSet d Set.univ r := by rw [← extOpen_preΔ d Set.univ r hr_pos]; exact hz2
        have h3 : ((n : ℝ) + 2) * minCoord n t' < r := h2.2.2
        change r < ((n : ℝ) + 2) * minCoord n t' at ht'
        linarith
      · obtain ⟨sy, rfl⟩ := d.hπB_quot.surjective y
        cases sy with
        | inl a => exact False.elim (hy ⟨a, rfl⟩)
        | inr ty =>
          have htx_int : ∀ i, 0 < tx.val i := fun i =>
            lt_of_le_of_ne (tx.property.1 i) (fun h => hx ((d.hσTop_mem_A_iff tx).mpr ⟨i, h.symm⟩))
          have hty_int : ∀ i, 0 < ty.val i := fun i =>
            lt_of_le_of_ne (ty.property.1 i) (fun h => hy ((d.hσTop_mem_A_iff ty).mpr ⟨i, h.symm⟩))
          have hne_t : (⟨tx, htx_int⟩ : IntDelta (n + 1)) ≠ ⟨ty, hty_int⟩ :=
            fun h => hxy (congrArg (fun p : IntDelta (n + 1) => d.σTop p.val) h)
          obtain ⟨Ux0, Uy0, hUx0, hUy0, htx0, hty0, hdis0⟩ := t2_separation hne_t
          have hIntOpen : IsOpen (Set.ofPred (fun t : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t.val i)) :=
            isOpen_intDelta n
          let UxD : Set (Delta (n + 1)) := Subtype.val '' Ux0
          let UyD : Set (Delta (n + 1)) := Subtype.val '' Uy0
          have hopen_img : ∀ (S : Set (IntDelta (n + 1))), IsOpen S → IsOpen (d.σTop '' (Subtype.val '' S)) := by
            intro S hS
            rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
            refine ⟨?_, ?_⟩
            · convert isOpen_empty; ext a
              simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Set.mem_image]
              rintro ⟨t', ⟨⟨t'', ht''⟩, _, rfl⟩, ha⟩
              obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t'').mp ⟨a, ha.symm⟩
              linarith [ht'' i]
            · have hpre : d.σTop ⁻¹' (d.σTop '' (Subtype.val '' S)) = Subtype.val '' S := by
                ext t'
                simp only [Set.mem_preimage, Set.mem_image]
                constructor
                · rintro ⟨_, ⟨⟨t'', ht''_int⟩, ht''S, rfl⟩, heq⟩
                  have ht'_int : ∀ i, 0 < t'.val i := by
                    by_contra h; push Not at h; obtain ⟨i, hi⟩ := h
                    have h0 : t'.val i = 0 := le_antisymm hi (t'.property.1 i)
                    obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t'').mp (heq ▸ (d.hσTop_mem_A_iff t').mpr ⟨i, h0⟩)
                    linarith [ht''_int j]
                  have hEq := d.hσTop_inj_int ⟨t'', ht''_int⟩ ⟨t', ht'_int⟩ heq
                  exact ⟨⟨t', ht'_int⟩, hEq ▸ ht''S, rfl⟩
                · rintro ⟨⟨t'', ht''_int⟩, ht''S, rfl⟩
                  exact ⟨t'', ⟨⟨t'', ht''_int⟩, ht''S, rfl⟩, rfl⟩
              exact hpre.symm ▸ hIntOpen.isOpenMap_subtype_val _ hS
          refine ⟨d.σTop '' UxD, d.σTop '' UyD, hopen_img Ux0 hUx0, hopen_img Uy0 hUy0,
            ⟨tx, ⟨⟨tx, htx_int⟩, htx0, rfl⟩, rfl⟩, ⟨ty, ⟨⟨ty, hty_int⟩, hty0, rfl⟩, rfl⟩, ?_⟩
          rw [Set.disjoint_iff]
          rintro _ ⟨⟨_, ⟨tx', htx'0, rfl⟩, rfl⟩, ⟨_, ⟨ty', hty'0, rfl⟩, heq⟩⟩
          have hEq := d.hσTop_inj_int ty' tx' heq
          exact Set.disjoint_left.mp hdis0 (hEq.symm ▸ htx'0) hty'0

-- Step C1: Boundary transition homeomorphism ψ : Ubd × Real d.F ≃ₜ Ubd × Z
lemma build_transition_psi {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1))
    (VA : Set (Real d.A)) (Z : Type) [TopologicalSpace Z]
    (eA : {e : Real d.MA // realMap d.qA e ∈ VA} ≃ₜ VA × Z)
    (heA_proj : ∀ x, (eA x).1.val = realMap d.qA x.val) :
    ∃ ψ : (d.φTop ⁻¹' VA) × Real d.F ≃ₜ (d.φTop ⁻¹' VA) × Z,
      (∀ u f, (ψ (u, f)).1 = u) ∧
      (∀ (u : d.φTop ⁻¹' VA) (f : Real d.F),
        realMap d.pΔ (d.eΔ.symm (u.val.val, f)) =
          realMap d.MA.ι (eA.symm (⟨d.φTop u.val, u.property⟩, (ψ (u, f)).2)).val) ∧
      (∀ (u : d.φTop ⁻¹' VA) (w : Z),
        realMap d.pΔ (d.eΔ.symm (u.val.val, (ψ.symm (u, w)).2)) =
          realMap d.MA.ι (eA.symm (⟨d.φTop u.val, u.property⟩, w)).val) := by
  let Ubd : Set (BoundDelta (n + 1)) := d.φTop ⁻¹' VA
  let Mbd : SSet.{0} := Limits.pullback d.qA d.φ
  let h1 : Real Mbd ≃ₜ {p : Real (∂Δ[n + 1]) × Real d.MA // realMap d.φ p.1 = realMap d.qA p.2} :=
    realPullbackHomeo d.qA d.φ
  let toPBΔ : Mbd ⟶ Limits.pullback d.qΔ (∂Δ[n + 1]).ι :=
    Limits.pullback.lift
      (Limits.pullback.lift (Limits.pullback.fst d.qA d.φ ≫ d.MA.ι)
        (Limits.pullback.snd d.qA d.φ ≫ (∂Δ[n + 1]).ι) (by
          rw [Category.assoc, ← d.hqA_comm, ← Category.assoc, Limits.pullback.condition,
            Category.assoc, d.hφ_comm, Category.assoc]))
      (Limits.pullback.snd d.qA d.φ) (by exact Limits.pullback.lift_snd _ _ _)
  have hcond_PBΔ : ∀ (m : SimplexCategoryᵒᵖ) (u : (Limits.pullback d.qΔ (∂Δ[n + 1]).ι).obj m),
      q.app m ((Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ).app m u) =
        (d.φ.app m ((Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι).app m u)).val := fun m u => by
    have h1' : (Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ) ≫ q =
        Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι ≫ d.φ ≫ d.A.ι := by
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, Limits.pullback.condition,
        Category.assoc, d.hφ_comm]
    exact ConcreteCategory.congr_hom (congrArg (fun f : _ ⟶ B => f.app m) h1') u
  let toMA_PBΔ : Limits.pullback d.qΔ (∂Δ[n + 1]).ι ⟶ (d.MA : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun u =>
        ⟨(Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ).app m u, by
          change q.app m _ ∈ d.A.obj m
          rw [hcond_PBΔ m u]
          exact (d.φ.app m ((Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι).app m u)).property⟩
      naturality := fun _ _ f => by
        ext u; apply Subtype.ext
        exact ConcreteCategory.congr_hom ((Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ).naturality f) u }
  have htoMA_PBΔ_ι : toMA_PBΔ ≫ d.MA.ι = Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ := by ext m u; rfl
  let fromPBΔ : Limits.pullback d.qΔ (∂Δ[n + 1]).ι ⟶ Mbd :=
    Limits.pullback.lift toMA_PBΔ (Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι) (by
      apply (cancel_mono d.A.ι).mp
      ext m u
      have hc : (toMA_PBΔ ≫ d.qA ≫ d.A.ι).app m u =
          q.app m ((Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ).app m u) := by
        rw [d.hqA_comm, ← Category.assoc, htoMA_PBΔ_ι]; rfl
      exact hc.trans (hcond_PBΔ m u))
  let isoMbd : Mbd ≅ Limits.pullback d.qΔ (∂Δ[n + 1]).ι :=
    { hom := toPBΔ
      inv := fromPBΔ
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · dsimp only [toPBΔ, fromPBΔ]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_fst]
          apply (cancel_mono d.MA.ι).mp
          rw [Category.assoc, htoMA_PBΔ_ι]
          dsimp only [CellAttach.pΔ]
          rw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst]
        · dsimp only [toPBΔ, fromPBΔ]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · apply Limits.pullback.hom_ext
          · dsimp only [toPBΔ, fromPBΔ, CellAttach.pΔ]
            rw [Category.assoc, Category.assoc, Category.id_comp, Limits.pullback.lift_fst_assoc,
              Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc]
            exact htoMA_PBΔ_ι
          · dsimp only [toPBΔ, fromPBΔ, CellAttach.qΔ]
            rw [Category.assoc, Category.assoc, Category.id_comp, Limits.pullback.lift_fst_assoc,
              Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc]
            exact Limits.pullback.condition.symm
        · dsimp only [toPBΔ, fromPBΔ]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd] }
  let h2_pb : Real (Limits.pullback d.qΔ (∂Δ[n + 1]).ι) ≃ₜ
      {p : Real (∂Δ[n + 1]) × Real d.MΔ // realMap (∂Δ[n + 1]).ι p.1 = realMap d.qΔ p.2} :=
    realPullbackHomeo d.qΔ (∂Δ[n + 1]).ι
  let h2_prod : {p : Real (∂Δ[n + 1]) × Real d.MΔ // realMap (∂Δ[n + 1]).ι p.1 = realMap d.qΔ p.2} ≃ₜ
      BoundDelta (n + 1) × Real d.F :=
    { toFun := fun p => (realBoundaryHomeo (n + 1) p.val.1, (d.eΔ p.val.2).2)
      invFun := fun p => ⟨((realBoundaryHomeo (n + 1)).symm p.1, d.eΔ.symm (p.1.val, p.2)), by
        rw [realMap_boundary_symm]
        apply (realDeltaHomeo (n + 1)).injective
        rw [(realDeltaHomeo (n + 1)).apply_symm_apply, ← d.heΔ_fst_eq, d.eΔ.apply_symm_apply]⟩
      left_inv := fun ⟨⟨u, m⟩, hum⟩ => by
        apply Subtype.ext; apply Prod.ext
        · exact (realBoundaryHomeo (n + 1)).symm_apply_apply u
        · apply d.eΔ.injective
          rw [d.eΔ.apply_symm_apply]
          apply Prod.ext
          · rw [realBoundaryHomeo_val, hum, d.heΔ_fst_eq]
          · rfl
      right_inv := fun ⟨u, f⟩ => by
        apply Prod.ext
        · exact (realBoundaryHomeo (n + 1)).apply_symm_apply u
        · exact congrArg (fun p : Delta (n + 1) × Real d.F => p.2) (d.eΔ.apply_symm_apply (u.val, f))
      continuous_toFun := ((realBoundaryHomeo (n + 1)).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp (d.eΔ.continuous.comp (continuous_snd.comp continuous_subtype_val)))
      continuous_invFun := Continuous.subtype_mk
        (((realBoundaryHomeo (n + 1)).symm.continuous.comp continuous_fst).prodMk
          (d.eΔ.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        (fun p => by
          dsimp only [Function.comp_apply]
          rw [realMap_boundary_symm]
          apply (realDeltaHomeo (n + 1)).injective
          rw [(realDeltaHomeo (n + 1)).apply_symm_apply, ← d.heΔ_fst_eq, d.eΔ.apply_symm_apply]) }
  let h2 : Real Mbd ≃ₜ BoundDelta (n + 1) × Real d.F :=
    (realHomeoOfIso isoMbd).trans (h2_pb.trans h2_prod)
  have hh12_fst : ∀ z : Real Mbd, (h2 z).1 = realBoundaryHomeo (n + 1) (h1 z).val.1 := fun z => by
    change realBoundaryHomeo (n + 1) (realMap (Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι) (realMap toPBΔ z)) =
      realBoundaryHomeo (n + 1) (realMap (Limits.pullback.snd d.qA d.φ) z)
    rw [← realMap_comp]
    congr 1
    have h : toPBΔ ≫ Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι = Limits.pullback.snd d.qA d.φ :=
      Limits.pullback.lift_snd _ _ _
    rw [h]
  have hh12_glue : ∀ (u : BoundDelta (n + 1)) (f : Real d.F),
      realMap d.pΔ (d.eΔ.symm (u.val, f)) = realMap d.MA.ι (h1 (h2.symm (u, f))).val.2 := by
    intro u f
    let z : Real Mbd := h2.symm (u, f)
    have hz2 : h2 z = (u, f) := h2.apply_symm_apply (u, f)
    have hfst_z : realMap (Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι) (realMap toPBΔ z) = d.eΔ.symm (u.val, f) := by
      have hpb_eq := congrArg h2_prod.symm hz2
      have hpb_eq2 : h2_pb (realMap toPBΔ z) = h2_prod.symm (u, f) := by
        simpa [h2, realHomeoOfIso] using hpb_eq
      exact congrArg (fun p => p.val.2) hpb_eq2
    have hh1_snd : (h1 z).val.2 = realMap (Limits.pullback.fst d.qA d.φ) z := rfl
    change realMap d.pΔ (d.eΔ.symm (u.val, f)) = realMap d.MA.ι (h1 z).val.2
    rw [← hfst_z, hh1_snd, ← realMap_comp, ← realMap_comp, ← realMap_comp]
    congr 1
    dsimp only [toPBΔ, CellAttach.pΔ]
    rw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst]
  have hψ_mem : ∀ p : Ubd × Real d.F, realMap d.qA (h1 (h2.symm (p.1.val, p.2))).val.2 ∈ VA := fun p => by
    rw [← (h1 (h2.symm (p.1.val, p.2))).property]
    have hu : (h1 (h2.symm (p.1.val, p.2))).val.1 = (realBoundaryHomeo (n + 1)).symm p.1.val := by
      apply (realBoundaryHomeo (n + 1)).injective
      rw [(realBoundaryHomeo (n + 1)).apply_symm_apply, ← hh12_fst, h2.apply_symm_apply]
    rw [hu]; exact p.1.property
  have hψ_inv_eq : ∀ p : Ubd × Z,
      realMap d.φ ((realBoundaryHomeo (n + 1)).symm p.1.val) =
        realMap d.qA (eA.symm (⟨d.φTop p.1.val, p.1.property⟩, p.2)).val := fun p => by
    have hproj := heA_proj (eA.symm (⟨d.φTop p.1.val, p.1.property⟩, p.2))
    rw [eA.apply_symm_apply] at hproj
    exact hproj
  let ψ : Ubd × Real d.F ≃ₜ Ubd × Z :=
    { toFun := fun p =>
        (p.1, (eA ⟨(h1 (h2.symm (p.1.val, p.2))).val.2, hψ_mem p⟩).2)
      invFun := fun p =>
        (p.1, (h2 (h1.symm ⟨((realBoundaryHomeo (n + 1)).symm p.1.val,
          (eA.symm (⟨d.φTop p.1.val, p.1.property⟩, p.2)).val), hψ_inv_eq p⟩)).2)
      left_inv := fun ⟨u, f⟩ => by
        apply Prod.ext
        · rfl
        dsimp only
        set z := h2.symm (u.val, f)
        have hu : (h1 z).val.1 = (realBoundaryHomeo (n + 1)).symm u.val := by
          apply (realBoundaryHomeo (n + 1)).injective
          rw [(realBoundaryHomeo (n + 1)).apply_symm_apply, ← hh12_fst, h2.apply_symm_apply]
        have heA_eq : eA ⟨(h1 z).val.2, hψ_mem (u, f)⟩ =
            (⟨d.φTop u.val, u.property⟩, (eA ⟨(h1 z).val.2, hψ_mem (u, f)⟩).2) := by
          apply Prod.ext
          · apply Subtype.ext
            rw [heA_proj, ← (h1 z).property, hu]; rfl
          · rfl
        have hmA_eq : (eA.symm (⟨d.φTop u.val, u.property⟩,
            (eA ⟨(h1 z).val.2, hψ_mem (u, f)⟩).2)).val = (h1 z).val.2 := by
          rw [← heA_eq, eA.symm_apply_apply]
        have hz_eq : h1.symm ⟨((realBoundaryHomeo (n + 1)).symm u.val,
            (eA.symm (⟨d.φTop u.val, u.property⟩, (eA ⟨(h1 z).val.2, hψ_mem (u, f)⟩).2)).val),
            hψ_inv_eq (u, (eA ⟨(h1 z).val.2, hψ_mem (u, f)⟩).2)⟩ = z := by
          apply h1.injective
          rw [h1.apply_symm_apply]
          exact Subtype.ext (Prod.ext hu.symm hmA_eq)
        rw [hz_eq, h2.apply_symm_apply]
      right_inv := fun ⟨u, w⟩ => by
        apply Prod.ext
        · rfl
        dsimp only
        set mA := eA.symm (⟨d.φTop u.val, u.property⟩, w)
        set z := h1.symm ⟨((realBoundaryHomeo (n + 1)).symm u.val, mA.val), hψ_inv_eq (u, w)⟩
        have hz2_fst : (h2 z).1 = u.val := by
          rw [hh12_fst, h1.apply_symm_apply]
          exact (realBoundaryHomeo (n + 1)).apply_symm_apply u.val
        have hz_back : h2.symm (u.val, (h2 z).2) = z := by
          rw [← hz2_fst, Prod.mk.eta, h2.symm_apply_apply]
        have hmA_back : (h1 (h2.symm (u.val, (h2 z).2))).val.2 = mA.val := by
          rw [hz_back, h1.apply_symm_apply]
        have hsub : (⟨(h1 (h2.symm (u.val, (h2 z).2))).val.2, hψ_mem (u, (h2 z).2)⟩ :
            {x : Real d.MA // realMap d.qA x ∈ VA}) = mA :=
          Subtype.ext hmA_back
        rw [hsub, eA.apply_symm_apply]
      continuous_toFun := by
        refine continuous_fst.prodMk ?_
        have hz_cont : Continuous fun p : Ubd × Real d.F => h2.symm (p.1.val, p.2) :=
          h2.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        have hm_cont : Continuous fun p : Ubd × Real d.F => (h1 (h2.symm (p.1.val, p.2))).val.2 :=
          continuous_snd.comp (continuous_subtype_val.comp (h1.continuous.comp hz_cont))
        exact continuous_snd.comp (eA.continuous.comp (hm_cont.subtype_mk hψ_mem))
      continuous_invFun := by
        refine continuous_fst.prodMk ?_
        have hmA_cont : Continuous fun p : Ubd × Z =>
            (eA.symm (⟨d.φTop p.1.val, p.1.property⟩, p.2)).val :=
          continuous_subtype_val.comp (eA.symm.continuous.comp
            (((d.φTop.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
              (fun p => p.1.property)).prodMk continuous_snd))
        have hz_cont : Continuous fun p : Ubd × Z =>
            h1.symm ⟨((realBoundaryHomeo (n + 1)).symm p.1.val,
              (eA.symm (⟨d.φTop p.1.val, p.1.property⟩, p.2)).val), hψ_inv_eq p⟩ :=
          h1.symm.continuous.comp (Continuous.subtype_mk
            (((realBoundaryHomeo (n + 1)).symm.continuous.comp
              (continuous_subtype_val.comp continuous_fst)).prodMk hmA_cont) hψ_inv_eq)
        exact continuous_snd.comp (h2.continuous.comp hz_cont) }
  have hψ_glue : ∀ (u : Ubd) (f : Real d.F),
      realMap d.pΔ (d.eΔ.symm (u.val.val, f)) =
        realMap d.MA.ι (eA.symm (⟨d.φTop u.val, u.property⟩, (ψ (u, f)).2)).val := by
    intro u f
    rw [hh12_glue u.val f]
    congr 1
    let z := h2.symm (u.val, f)
    have hu : (h1 z).val.1 = (realBoundaryHomeo (n + 1)).symm u.val := by
      apply (realBoundaryHomeo (n + 1)).injective
      rw [(realBoundaryHomeo (n + 1)).apply_symm_apply, ← hh12_fst, h2.apply_symm_apply]
    have hmem : realMap d.qA (h1 z).val.2 ∈ VA := by
      rw [← (h1 z).property, hu]; exact u.property
    have heA_eq : eA ⟨(h1 z).val.2, hmem⟩ = (⟨d.φTop u.val, u.property⟩, (ψ (u, f)).2) := by
      apply Prod.ext
      · apply Subtype.ext; rw [heA_proj, ← (h1 z).property, hu]; rfl
      · rfl
    rw [← heA_eq, eA.symm_apply_apply]
  have hψ_inv_glue : ∀ (u : Ubd) (w : Z),
      realMap d.pΔ (d.eΔ.symm (u.val.val, (ψ.symm (u, w)).2)) =
        realMap d.MA.ι (eA.symm (⟨d.φTop u.val, u.property⟩, w)).val := by
    intro u w
    have h := hψ_glue u (ψ.symm (u, w)).2
    have hback : (ψ (u, (ψ.symm (u, w)).2)).2 = w := by
      have h1' : (u, (ψ.symm (u, w)).2) = ψ.symm (u, w) := Prod.ext rfl rfl
      rw [h1', ψ.apply_symm_apply]
    rwa [hback] at h
  exact ⟨ψ, fun _ _ => rfl, hψ_glue, hψ_inv_glue⟩

-- Step C2: Collar gluing local trivialization at b = realMap d.A.ι a for k = n + 1
lemma cell_step_succ_collar {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1))
    (a : Real d.A) :
    ∃ (V : Set (Real B)) (_ : IsOpen V) (_ : realMap d.A.ι a ∈ V)
      (Z : Type) (_ : TopologicalSpace Z)
      (e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z),
      ∀ x, (e x).1.val = realMap q x.val := by
  letI : T2Space (Real d.A) := d.hT2A
  obtain ⟨VA, hVA_open, ha_mem, Z, hZ, eA, heA_proj⟩ := d.hLocA a
  letI : TopologicalSpace Z := hZ
  let Ubd : Set (BoundDelta (n + 1)) := d.φTop ⁻¹' VA
  have hUbd_open : IsOpen Ubd := hVA_open.preimage d.φTop.continuous
  obtain ⟨ψ, hψ_fst, hψ_glue, hψ_inv_glue⟩ := build_transition_psi d VA Z eA heA_proj
  let V : Set (Real B) := extOpen d VA 1
  have hV_open : IsOpen V := extOpen_isOpen d VA 1 hVA_open zero_lt_one
  let CU : Set (Delta (n + 1)) := collarSet d VA 1
  have hCU_open : IsOpen CU := collarSet_isOpen d VA 1 hVA_open
  let colU (t : CU) : Ubd := ⟨(collarHomeo n ⟨t.val, t.property.1⟩).1, t.property.2.1⟩
  have hcolU_cont : Continuous colU :=
    Continuous.subtype_mk
      (continuous_fst.comp ((collarHomeo n).continuous.comp
        (continuous_subtype_val.subtype_mk fun t : CU => t.property.1))) _
  let eCol : CU × Real d.F ≃ₜ CU × Z :=
    { toFun := fun p => (p.1, (ψ (colU p.1, p.2)).2)
      invFun := fun p => (p.1, (ψ.symm (colU p.1, p.2)).2)
      left_inv := fun ⟨t, f⟩ => by
        apply Prod.ext
        · rfl
        have h1' : (colU t, (ψ (colU t, f)).2) = ψ (colU t, f) := Prod.ext (hψ_fst _ _).symm rfl
        change (ψ.symm (colU t, (ψ (colU t, f)).2)).2 = f
        rw [h1', ψ.symm_apply_apply]
      right_inv := fun ⟨t, w⟩ => by
        apply Prod.ext
        · rfl
        have h1' : (colU t, (ψ.symm (colU t, w)).2) = ψ.symm (colU t, w) := by
          apply Prod.ext
          · have := hψ_fst (ψ.symm (colU t, w)).1 (ψ.symm (colU t, w)).2
            rw [Prod.mk.eta, ψ.apply_symm_apply] at this
            exact this
          · rfl
        change (ψ (colU t, (ψ.symm (colU t, w)).2)).2 = w
        rw [h1', ψ.apply_symm_apply]
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.comp (ψ.continuous.comp ((hcolU_cont.comp continuous_fst).prodMk continuous_snd)))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.comp (ψ.symm.continuous.comp ((hcolU_cont.comp continuous_fst).prodMk continuous_snd))) }
  let W := {x : Real M // realMap q x ∈ V}
  let W_A := {y : Real d.MA // realMap d.qA y ∈ VA}
  let W_Δ := {z : Real d.MΔ // (d.eΔ z).1 ∈ CU}
  have hπM_W_A : ∀ y : W_A, realMap q (realMap d.MA.ι y.val) ∈ V := fun y => by
    rw [← realMap_comp, ← d.hqA_comm, realMap_comp]; exact Or.inl ⟨realMap d.qA y.val, y.property, rfl⟩
  have hπM_W_Δ : ∀ z : W_Δ, realMap q (realMap d.pΔ z.val) ∈ V := fun z => by
    rw [d.hpΔ_comm, ← d.heΔ_fst_eq]; exact Or.inr ⟨(d.eΔ z.val).1, z.property, rfl⟩
  let eA_Z (y : W_A) : Z := (eA y).2
  let eΔ_Z (z : W_Δ) : Z := (eCol (⟨(d.eΔ z.val).1, z.property⟩, (d.eΔ z.val).2)).2
  have he_agree : ∀ (y : W_A) (z : W_Δ), realMap d.MA.ι y.val = realMap d.pΔ z.val → eA_Z y = eΔ_Z z := by
    intro y z hyz
    have hz_bd : ∃ i : Fin (n + 2), (d.eΔ z.val).1.val i = 0 := by
      rw [d.heΔ_fst_eq]; exact (d.hpΔ_mem_MA_iff z.val).mp ⟨y.val, hyz⟩
    let u : BoundDelta (n + 1) := ⟨(d.eΔ z.val).1, hz_bd⟩
    have hu_mem : u ∈ Ubd := by
      have h := z.property.2.1
      have heq_sub : (⟨u.val, z.property.1⟩ : {t : Delta (n + 1) // t ≠ bary n}) =
          ⟨u.val, bound_ne_bary n u⟩ := rfl
      rw [heq_sub, collarHomeo_bound] at h; exact h
    have hu_col : colU ⟨(d.eΔ z.val).1, z.property⟩ = ⟨u, hu_mem⟩ := by
      apply Subtype.ext
      have heq_sub : (⟨u.val, z.property.1⟩ : {t : Delta (n + 1) // t ≠ bary n}) =
          ⟨u.val, bound_ne_bary n u⟩ := rfl
      change (collarHomeo n ⟨u.val, z.property.1⟩).1 = u
      rw [heq_sub, collarHomeo_bound]
    have hglue := hψ_glue ⟨u, hu_mem⟩ (d.eΔ z.val).2
    have hz_eq : d.eΔ.symm (u.val, (d.eΔ z.val).2) = z.val := by
      change d.eΔ.symm (d.eΔ z.val) = z.val; exact d.eΔ.symm_apply_apply z.val
    rw [hz_eq, ← hyz] at hglue
    have hy_eq : y = eA.symm (⟨d.φTop u, hu_mem⟩, (ψ (⟨u, hu_mem⟩, (d.eΔ z.val).2)).2) :=
      Subtype.ext ((realMap_subcomplex_isClosedEmbedding d.MA).injective hglue)
    change (eA y).2 = (ψ (colU ⟨(d.eΔ z.val).1, z.property⟩, (d.eΔ z.val).2)).2
    rw [hy_eq, eA.apply_symm_apply, hu_col]
  have hW_surj : ∀ x : W,
      (∃ y : W_A, realMap d.MA.ι y.val = x.val) ∨ (∃ z : W_Δ, realMap d.pΔ z.val = x.val) := by
    intro x
    obtain ⟨s, hs⟩ := d.hπM_quot.surjective x.val
    cases s with
    | inl y =>
      dsimp only [Sum.elim] at hs
      left
      have hyVA : realMap d.qA y ∈ VA := by
        have hmem : realMap d.A.ι (realMap d.qA y) ∈ V := by
          rw [← realMap_comp, d.hqA_comm, realMap_comp, hs]; exact x.property
        rw [← extOpen_preA d VA 1 zero_lt_one]; exact hmem
      exact ⟨⟨y, hyVA⟩, hs⟩
    | inr z =>
      dsimp only [Sum.elim] at hs
      right
      have hzCU : (d.eΔ z).1 ∈ CU := by
        have hmem : d.σTop (d.eΔ z).1 ∈ V := by
          rw [d.heΔ_fst_eq, ← d.hpΔ_comm, hs]; exact x.property
        dsimp only [CU]
        rw [← extOpen_preΔ d VA 1 zero_lt_one]; exact hmem
      exact ⟨⟨z, hzCU⟩, hs⟩
  let eZ (x : W) : Z :=
    if h : ∃ y : W_A, realMap d.MA.ι y.val = x.val then eA_Z h.choose
    else eΔ_Z ((hW_surj x).resolve_left h).choose
  have heZ_A : ∀ y : W_A, eZ ⟨realMap d.MA.ι y.val, hπM_W_A y⟩ = eA_Z y := by
    intro y
    have hex : ∃ y' : W_A, realMap d.MA.ι y'.val = realMap d.MA.ι y.val := ⟨y, rfl⟩
    simp only [eZ, dif_pos hex]
    have hy_eq : hex.choose = y := Subtype.ext ((realMap_subcomplex_isClosedEmbedding d.MA).injective hex.choose_spec)
    rw [hy_eq]
  have heZ_Δ : ∀ z : W_Δ, eZ ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩ = eΔ_Z z := by
    intro z
    by_cases hex : ∃ y : W_A, realMap d.MA.ι y.val = realMap d.pΔ z.val
    · simp only [eZ, dif_pos hex]
      exact he_agree hex.choose z hex.choose_spec
    · simp only [eZ, dif_neg hex]
      have hz_int : ∀ i : Fin (n + 2), 0 < (realDeltaHomeo (n + 1) (realMap d.qΔ z.val)).val i := by
        intro i
        by_contra hle; push Not at hle
        have h0 : (realDeltaHomeo (n + 1) (realMap d.qΔ z.val)).val i = 0 :=
          le_antisymm hle ((realDeltaHomeo (n + 1) (realMap d.qΔ z.val)).property.1 i)
        obtain ⟨y, hy⟩ := (d.hpΔ_mem_MA_iff z.val).mpr ⟨i, h0⟩
        have hyVA : realMap d.qA y ∈ VA := by
          rw [← extOpen_preA d VA 1 zero_lt_one]
          change realMap d.A.ι (realMap d.qA y) ∈ V
          rw [← realMap_comp, d.hqA_comm, realMap_comp, hy]
          exact hπM_W_Δ z
        exact hex ⟨⟨y, hyVA⟩, hy⟩
      have hz_eq : ((hW_surj ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩).resolve_left hex).choose = z := by
        set z' := ((hW_surj ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩).resolve_left hex).choose
        have hspec : realMap d.pΔ z'.val = realMap d.pΔ z.val :=
          ((hW_surj ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩).resolve_left hex).choose_spec
        have hqeq : d.σTop (realDeltaHomeo (n + 1) (realMap d.qΔ z'.val)) =
            d.σTop (realDeltaHomeo (n + 1) (realMap d.qΔ z.val)) := by
          rw [← d.hpΔ_comm, ← d.hpΔ_comm, hspec]
        have hz'_int : ∀ i : Fin (n + 2), 0 < (realDeltaHomeo (n + 1) (realMap d.qΔ z'.val)).val i := fun i => by
          by_contra hle; push Not at hle
          have h0 : (realDeltaHomeo (n + 1) (realMap d.qΔ z'.val)).val i = 0 :=
            le_antisymm hle ((realDeltaHomeo (n + 1) (realMap d.qΔ z'.val)).property.1 i)
          obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff _).mp (hqeq ▸ (d.hσTop_mem_A_iff _).mpr ⟨i, h0⟩)
          linarith [hz_int j]
        exact Subtype.ext (d.hpΔ_inj_int z'.val z.val hz'_int hspec)
      rw [hz_eq]
  let eFun : W → V × Z := fun x => (⟨realMap q x.val, x.property⟩, eZ x)
  have heFun_cont : Continuous eFun := by
    refine Continuous.prodMk (((realMap q).continuous.comp continuous_subtype_val).subtype_mk _) ?_
    have hW_open : IsOpen (realMap q ⁻¹' V) := hV_open.preimage (realMap q).continuous
    have hqW := isQuotientMap_restrict_open d.hπM_quot hW_open
    rw [hqW.continuous_iff]
    let eSumFun : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} → W_A ⊕ W_Δ := fun s =>
      match s with
      | ⟨Sum.inl y, hy⟩ => Sum.inl ⟨y, by
          rw [← extOpen_preA d VA 1 zero_lt_one]
          change realMap d.A.ι (realMap d.qA y) ∈ V
          rw [← realMap_comp, d.hqA_comm, realMap_comp]; exact hy⟩
      | ⟨Sum.inr z, hz⟩ => Sum.inr ⟨z, by
          dsimp only [CU]
          rw [← extOpen_preΔ d VA 1 zero_lt_one]
          change d.σTop (d.eΔ z).1 ∈ V
          rw [d.heΔ_fst_eq, ← d.hpΔ_comm]; exact hz⟩
    have heSum_cont : Continuous eSumFun := by
      rw [continuous_def]
      intro U hU
      rw [isOpen_sum_iff] at hU
      have hU1 : IsOpen (Subtype.val '' (Sum.inl ⁻¹' U) : Set (Real d.MA)) :=
        (hVA_open.preimage (realMap d.qA).continuous).isOpenMap_subtype_val _ hU.1
      have hU2 : IsOpen (Subtype.val '' (Sum.inr ⁻¹' U) : Set (Real d.MΔ)) :=
        (hCU_open.preimage (continuous_fst.comp d.eΔ.continuous)).isOpenMap_subtype_val _ hU.2
      let S : Set (Real d.MA ⊕ Real d.MΔ) :=
        (Sum.inl '' (Subtype.val '' (Sum.inl ⁻¹' U))) ∪ (Sum.inr '' (Subtype.val '' (Sum.inr ⁻¹' U)))
      have hS_open : IsOpen S := by
        rw [isOpen_sum_iff]
        constructor
        · convert hU1; ext y; simp [S]
        · convert hU2; ext z; simp [S]
      have hpre : eSumFun ⁻¹' U = Subtype.val ⁻¹' S := by
        ext ⟨s, hs⟩
        cases s with
        | inl y =>
          simp only [Set.mem_preimage, eSumFun, S, Set.mem_union, Set.mem_image,
            Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false, exists_eq_right]
          constructor
          · intro hyU; exact ⟨⟨y, _⟩, hyU, rfl⟩
          · rintro ⟨y', hy'U, hy'eq⟩
            have hsub : (⟨y, by
                rw [← extOpen_preA d VA 1 zero_lt_one]
                change realMap d.A.ι (realMap d.qA y) ∈ V
                rw [← realMap_comp, d.hqA_comm, realMap_comp]; exact hs⟩ : W_A) = y' :=
              Subtype.ext hy'eq.symm
            rwa [hsub]
        | inr z =>
          simp only [Set.mem_preimage, eSumFun, S, Set.mem_union, Set.mem_image,
            Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or, exists_eq_right]
          constructor
          · intro hzU; exact ⟨⟨z, _⟩, hzU, rfl⟩
          · rintro ⟨z', hz'U, hz'eq⟩
            have hsub : (⟨z, by
                dsimp only [CU]
                rw [← extOpen_preΔ d VA 1 zero_lt_one]
                change d.σTop (d.eΔ z).1 ∈ V
                rw [d.heΔ_fst_eq, ← d.hpΔ_comm]; exact hs⟩ : W_Δ) = z' :=
              Subtype.ext hz'eq.symm
            rwa [hsub]
      rw [hpre]
      exact hS_open.preimage continuous_subtype_val
    have hcomp_eq : (eZ ∘ fun x : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} =>
        (⟨d.πM x.val, x.property⟩ : W)) = (Sum.elim eA_Z eΔ_Z) ∘ eSumFun := by
      funext ⟨s, hs⟩
      cases s with
      | inl y =>
        dsimp only [Function.comp_apply, eSumFun, CellAttach.πM, Sum.elim]
        exact heZ_A ⟨y, by
          rw [← extOpen_preA d VA 1 zero_lt_one]
          change realMap d.A.ι (realMap d.qA y) ∈ V
          rw [← realMap_comp, d.hqA_comm, realMap_comp]; exact hs⟩
      | inr z =>
        dsimp only [Function.comp_apply, eSumFun, CellAttach.πM, Sum.elim]
        exact heZ_Δ ⟨z, by
          dsimp only [CU]
          rw [← extOpen_preΔ d VA 1 zero_lt_one]
          change d.σTop (d.eΔ z).1 ∈ V
          rw [d.heΔ_fst_eq, ← d.hpΔ_comm]; exact hs⟩
    have heA_Z_cont : Continuous eA_Z := continuous_snd.comp eA.continuous
    have heΔ_Z_cont : Continuous eΔ_Z :=
      continuous_snd.comp (eCol.continuous.comp
        (((continuous_fst.comp (d.eΔ.continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp (d.eΔ.continuous.comp continuous_subtype_val))))
    have hgoal_cont : Continuous (eZ ∘ fun x : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} =>
        (⟨d.πM x.val, x.property⟩ : W)) := by
      rw [hcomp_eq]
      exact (Continuous.sumElim heA_Z_cont heΔ_Z_cont).comp heSum_cont
    exact hgoal_cont
  -- Inverse eInv : V × Z → W
  have hV_surj : ∀ v : V, (∃ a' : VA, realMap d.A.ι a'.val = v.val) ∨ (∃ t : CU, d.σTop t.val = v.val) := by
    rintro ⟨v, (⟨a', ha', rfl⟩ | ⟨t, ht, rfl⟩)⟩
    · exact Or.inl ⟨⟨a', ha'⟩, rfl⟩
    · exact Or.inr ⟨⟨t, ht⟩, rfl⟩
  let eInvA (a' : VA) (w : Z) : W :=
    ⟨realMap d.MA.ι (eA.symm (a', w)).val, hπM_W_A (eA.symm (a', w))⟩
  let eInvΔ (t : CU) (w : Z) : W :=
    ⟨realMap d.pΔ (d.eΔ.symm (t.val, (eCol.symm (t, w)).2)),
      hπM_W_Δ ⟨d.eΔ.symm (t.val, (eCol.symm (t, w)).2), by
        rw [d.eΔ.apply_symm_apply]; exact t.property⟩⟩
  have heInv_agree : ∀ (a' : VA) (t : CU) (w : Z),
      realMap d.A.ι a'.val = d.σTop t.val → eInvA a' w = eInvΔ t w := by
    intro a' t w hat
    obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t.val).mp ⟨a'.val, hat⟩
    let u : BoundDelta (n + 1) := ⟨t.val, i, hi⟩
    have hu_mem : u ∈ Ubd := by
      have h := t.property.2.1
      have heq_sub : (⟨u.val, t.property.1⟩ : {t : Delta (n + 1) // t ≠ bary n}) =
          ⟨u.val, bound_ne_bary n u⟩ := rfl
      rw [heq_sub, collarHomeo_bound] at h; exact h
    have ha'_eq : a' = ⟨d.φTop u, hu_mem⟩ := Subtype.ext
      ((realMap_subcomplex_isClosedEmbedding d.A).injective (hat.trans (d.hσTop_bound u)))
    have hcol_eq : colU t = ⟨u, hu_mem⟩ := by
      apply Subtype.ext
      have heq_sub : (⟨u.val, t.property.1⟩ : {t : Delta (n + 1) // t ≠ bary n}) =
          ⟨u.val, bound_ne_bary n u⟩ := rfl
      change (collarHomeo n ⟨u.val, t.property.1⟩).1 = u
      rw [heq_sub, collarHomeo_bound]
    apply Subtype.ext
    change realMap d.MA.ι (eA.symm (a', w)).val =
      realMap d.pΔ (d.eΔ.symm (u.val, (ψ.symm (colU t, w)).2))
    rw [ha'_eq, hcol_eq]
    exact (hψ_inv_glue ⟨u, hu_mem⟩ w).symm
  let eInv : V × Z → W := fun p =>
    if h : ∃ a' : VA, realMap d.A.ι a'.val = p.1.val then eInvA h.choose p.2
    else eInvΔ ((hV_surj p.1).resolve_left h).choose p.2
  have heInv_A : ∀ (a' : VA) (w : Z),
      eInv (⟨realMap d.A.ι a'.val, Or.inl ⟨a'.val, a'.property, rfl⟩⟩, w) = eInvA a' w := by
    intro a' w
    have hex : ∃ a'' : VA, realMap d.A.ι a''.val = realMap d.A.ι a'.val := ⟨a', rfl⟩
    simp only [eInv, dif_pos hex]
    have ha_eq : hex.choose = a' := Subtype.ext ((realMap_subcomplex_isClosedEmbedding d.A).injective hex.choose_spec)
    rw [ha_eq]
  have heInv_Δ : ∀ (t : CU) (w : Z),
      eInv (⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩, w) = eInvΔ t w := by
    intro t w
    by_cases hex : ∃ a' : VA, realMap d.A.ι a'.val = d.σTop t.val
    · simp only [eInv, dif_pos hex]
      exact heInv_agree hex.choose t w hex.choose_spec
    · simp only [eInv, dif_neg hex]
      have ht_int : ∀ i : Fin (n + 2), 0 < t.val.val i := fun i => by
        by_contra hle; push Not at hle
        have h0 : t.val.val i = 0 := le_antisymm hle (t.val.property.1 i)
        obtain ⟨a', ha'⟩ := (d.hσTop_mem_A_iff t.val).mpr ⟨i, h0⟩
        have ha'VA : a' ∈ VA := by
          rw [← extOpen_preA d VA 1 zero_lt_one]
          change realMap d.A.ι a' ∈ V
          rw [ha']; exact Or.inr ⟨t.val, t.property, rfl⟩
        exact hex ⟨⟨a', ha'VA⟩, ha'⟩
      have ht_eq : ((hV_surj ⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩).resolve_left hex).choose = t := by
        set t' := ((hV_surj ⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩).resolve_left hex).choose
        have hspec : d.σTop t'.val = d.σTop t.val :=
          ((hV_surj ⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩).resolve_left hex).choose_spec
        have ht'_int : ∀ i : Fin (n + 2), 0 < t'.val.val i := fun i => by
          by_contra hle; push Not at hle
          have h0 : t'.val.val i = 0 := le_antisymm hle (t'.val.property.1 i)
          obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t.val).mp (hspec ▸ (d.hσTop_mem_A_iff t'.val).mpr ⟨i, h0⟩)
          linarith [ht_int j]
        exact Subtype.ext (congrArg (fun p : IntDelta (n + 1) => p.val) (d.hσTop_inj_int ⟨t'.val, ht'_int⟩ ⟨t.val, ht_int⟩ hspec))
      rw [ht_eq]
  have hleft : ∀ x : W, eInv (eFun x) = x := by
    intro x
    rcases hW_surj x with ⟨y, hy⟩ | ⟨z, hz⟩
    · have hx_eq : x = ⟨realMap d.MA.ι y.val, hπM_W_A y⟩ := Subtype.ext hy.symm
      rw [hx_eq]
      let a' : VA := ⟨realMap d.qA y.val, y.property⟩
      have hq_eq : realMap q (realMap d.MA.ι y.val) = realMap d.A.ι a'.val := by
        rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
      have hv_eq : (⟨realMap q (realMap d.MA.ι y.val), hπM_W_A y⟩ : V) =
          ⟨realMap d.A.ι a'.val, Or.inl ⟨a'.val, a'.property, rfl⟩⟩ := Subtype.ext hq_eq
      change eInv (⟨realMap q (realMap d.MA.ι y.val), hπM_W_A y⟩, eZ ⟨realMap d.MA.ι y.val, hπM_W_A y⟩) = _
      rw [hv_eq, heZ_A y, heInv_A a']
      apply Subtype.ext
      change realMap d.MA.ι (eA.symm (a', (eA y).2)).val = realMap d.MA.ι y.val
      have heA_eta : (a', (eA y).2) = eA y := by
        apply Prod.ext
        · exact Subtype.ext (heA_proj y).symm
        · rfl
      rw [heA_eta, eA.symm_apply_apply]
    · have hx_eq : x = ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩ := Subtype.ext hz.symm
      rw [hx_eq]
      let t0 : CU := ⟨(d.eΔ z.val).1, z.property⟩
      have hq_eq : realMap q (realMap d.pΔ z.val) = d.σTop t0.val := by
        rw [d.hpΔ_comm, ← d.heΔ_fst_eq]
      have hv_eq : (⟨realMap q (realMap d.pΔ z.val), hπM_W_Δ z⟩ : V) =
          ⟨d.σTop t0.val, Or.inr ⟨t0.val, t0.property, rfl⟩⟩ := Subtype.ext hq_eq
      change eInv (⟨realMap q (realMap d.pΔ z.val), hπM_W_Δ z⟩, eZ ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩) = _
      rw [hv_eq, heZ_Δ z, heInv_Δ t0]
      apply Subtype.ext
      change realMap d.pΔ (d.eΔ.symm (t0.val, (eCol.symm (t0,
        (eCol (t0, (d.eΔ z.val).2)).2)).2)) = realMap d.pΔ z.val
      have hcol_eta : (t0, (eCol (t0, (d.eΔ z.val).2)).2) = eCol (t0, (d.eΔ z.val).2) := Prod.ext rfl rfl
      rw [hcol_eta, eCol.symm_apply_apply]
      change realMap d.pΔ (d.eΔ.symm (d.eΔ z.val)) = realMap d.pΔ z.val
      rw [d.eΔ.symm_apply_apply]
  have hright : ∀ p : V × Z, eFun (eInv p) = p := by
    rintro ⟨v, w⟩
    rcases hV_surj v with ⟨a', ha'⟩ | ⟨t, ht⟩
    · have hv_eq : v = ⟨realMap d.A.ι a'.val, Or.inl ⟨a'.val, a'.property, rfl⟩⟩ := Subtype.ext ha'.symm
      rw [hv_eq, heInv_A a']
      apply Prod.ext
      · apply Subtype.ext
        change realMap q (realMap d.MA.ι (eA.symm (a', w)).val) = realMap d.A.ι a'.val
        rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
        congr 1
        have := heA_proj (eA.symm (a', w))
        rw [eA.apply_symm_apply] at this
        exact this.symm
      · change eZ ⟨realMap d.MA.ι (eA.symm (a', w)).val, hπM_W_A (eA.symm (a', w))⟩ = w
        rw [heZ_A (eA.symm (a', w))]
        change (eA (eA.symm (a', w))).2 = w
        rw [eA.apply_symm_apply]
    · have hv_eq : v = ⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩ := Subtype.ext ht.symm
      rw [hv_eq, heInv_Δ t]
      let z0 : W_Δ := ⟨d.eΔ.symm (t.val, (eCol.symm (t, w)).2), by
        rw [d.eΔ.apply_symm_apply]; exact t.property⟩
      apply Prod.ext
      · apply Subtype.ext
        change realMap q (realMap d.pΔ z0.val) = d.σTop t.val
        rw [d.hpΔ_comm, ← d.heΔ_fst_eq, d.eΔ.apply_symm_apply]
      · change eZ ⟨realMap d.pΔ z0.val, hπM_W_Δ z0⟩ = w
        rw [heZ_Δ z0]
        change (eCol (⟨(d.eΔ z0.val).1, z0.property⟩, (d.eΔ z0.val).2)).2 = w
        have h1' : (⟨(d.eΔ z0.val).1, z0.property⟩, (d.eΔ z0.val).2) = eCol.symm (t, w) := by
          apply Prod.ext
          · apply Subtype.ext; exact congrArg (fun p : Delta (n + 1) × Real d.F => p.1) (d.eΔ.apply_symm_apply _)
          · exact congrArg (fun p : Delta (n + 1) × Real d.F => p.2) (d.eΔ.apply_symm_apply _)
        rw [h1', eCol.apply_symm_apply]
  have heInvA_cont : Continuous (fun p : VA × Z => eInvA p.1 p.2) :=
    ((realMap d.MA.ι).continuous.comp (continuous_subtype_val.comp eA.symm.continuous)).subtype_mk _
  have heInvΔ_cont : Continuous (fun p : CU × Z => eInvΔ p.1 p.2) :=
    ((realMap d.pΔ).continuous.comp (d.eΔ.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_snd.comp eCol.symm.continuous)))).subtype_mk _
  have heInv_cont : Continuous eInv := by
    rw [continuous_iff_continuousAt]
    rintro ⟨v, w⟩
    rw [ContinuousAt, tendsto_nhds]
    intro O hO hmemO
    by_cases hvA : v.val ∈ Set.range (realMap d.A.ι)
    · obtain ⟨a_raw, ha_raw⟩ := hvA
      have ha_VA : a_raw ∈ VA := by
        rw [← extOpen_preA d VA 1 zero_lt_one]
        change realMap d.A.ι a_raw ∈ V
        rw [ha_raw]; exact v.property
      let a' : VA := ⟨a_raw, ha_VA⟩
      have hv_eq : v = ⟨realMap d.A.ι a'.val, Or.inl ⟨a'.val, a'.property, rfl⟩⟩ := Subtype.ext ha_raw.symm
      have hmemA : eInvA a' w ∈ O := by
        have := hmemO; rw [hv_eq, heInv_A] at this; exact this
      have hnhdsA : (fun p : VA × Z => eInvA p.1 p.2) ⁻¹' O ∈ 𝓝 (a', w) :=
        (hO.preimage heInvA_cont).mem_nhds hmemA
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhdsA
      obtain ⟨S0, hS0, T0, hT0, hST0⟩ := hnhdsA
      obtain ⟨W0_sub, hW0_sub_S0, hW0_sub_open, ha'_W0⟩ := mem_nhds_iff.mp hS0
      obtain ⟨U0, hU0_T0, hU0_open, hw_U0⟩ := mem_nhds_iff.mp hT0
      let W0 : Set (Real d.A) := Subtype.val '' W0_sub
      have hW0_open : IsOpen W0 := hVA_open.isOpenMap_subtype_val _ hW0_sub_open
      have ha'_mem_W0 : a'.val ∈ W0 := ⟨a', ha'_W0, rfl⟩
      let K : Set (BoundDelta (n + 1)) := d.φTop ⁻¹' {a'.val}
      have hK_closed : IsClosed K := isClosed_singleton.preimage d.φTop.continuous
      have hBound_closed : IsClosed (Set.ofPred (fun t : Delta (n + 1) => ∃ i : Fin (n + 2), t.val i = 0)) := by
        have heq : Set.ofPred (fun t : Delta (n + 1) => ∃ i : Fin (n + 2), t.val i = 0) =
            ⋃ i : Fin (n + 2), Set.ofPred (fun t : Delta (n + 1) => t.val i = 0) := by ext t; simp
        rw [heq]
        exact isClosed_iUnion_of_finite fun i =>
          isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
      haveI : CompactSpace (BoundDelta (n + 1)) := isCompact_iff_compactSpace.mp hBound_closed.isCompact
      have hK_compact : IsCompact K := hK_closed.isCompact
      have hlocal : ∀ u ∈ K, ∃ (Nu : Set (BoundDelta (n + 1))) (εu : ℝ) (Uu : Set Z),
          IsOpen Nu ∧ u ∈ Nu ∧ Nu ⊆ Ubd ∧ 0 < εu ∧ εu ≤ 1 ∧ IsOpen Uu ∧ w ∈ Uu ∧
          ∀ (t' : CU) (w' : Z),
            (collarHomeo n ⟨t'.val, t'.property.1⟩).1 ∈ Nu →
            (collarHomeo n ⟨t'.val, t'.property.1⟩).2.val < εu →
            w' ∈ Uu → eInvΔ t' w' ∈ O := by
        intro u huK
        have hu_mem_Ubd : u ∈ Ubd := by
          change d.φTop u ∈ VA; rw [Set.mem_preimage, Set.mem_singleton_iff] at huK; rw [huK]; exact a'.property
        have hu_CU : u.val ∈ CU := ⟨bound_ne_bary n u, by rw [collarHomeo_bound]; exact hu_mem_Ubd,
          by rw [collarHomeo_bound]; exact zero_lt_one⟩
        have hmemΔ : eInvΔ ⟨u.val, hu_CU⟩ w ∈ O := by
          have hagree := heInv_agree a' ⟨u.val, hu_CU⟩ w (by
            rw [d.hσTop_bound u]; congr 1; exact (Set.mem_singleton_iff.mp huK).symm)
          rw [← hagree]; exact hmemA
        have hnhdsΔ : (fun p : CU × Z => eInvΔ p.1 p.2) ⁻¹' O ∈ 𝓝 (⟨u.val, hu_CU⟩, w) :=
          (hO.preimage heInvΔ_cont).mem_nhds hmemΔ
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhdsΔ
        obtain ⟨SD, hSD, TD, hTD, hSTD⟩ := hnhdsΔ
        obtain ⟨WD_sub, hWD_SD, hWD_open, hu_WD⟩ := mem_nhds_iff.mp hSD
        obtain ⟨Uu, hUu_TD, hUu_open, hw_Uu⟩ := mem_nhds_iff.mp hTD
        let WD : Set (Delta (n + 1)) := Subtype.val '' WD_sub
        have hWD_open_D : IsOpen WD := hCU_open.isOpenMap_subtype_val _ hWD_open
        let gCol : BoundDelta (n + 1) × Set.Ico (0 : ℝ) 1 → Delta (n + 1) :=
          fun p => ((collarHomeo n).symm p).val
        have hgCol_cont : Continuous gCol := continuous_subtype_val.comp (collarHomeo n).symm.continuous
        have hgCol_u : gCol (u, ⟨0, le_rfl, zero_lt_one⟩) = u.val := by
          change ((collarHomeo n).symm (u, ⟨0, le_rfl, zero_lt_one⟩)).val = u.val
          rw [← collarHomeo_bound n u, (collarHomeo n).symm_apply_apply]
        have hnhds_col : gCol ⁻¹' WD ∈ 𝓝 (u, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) :=
          (hWD_open_D.preimage hgCol_cont).mem_nhds
            (by rw [Set.mem_preimage, hgCol_u]; exact ⟨⟨u.val, hu_CU⟩, hu_WD, rfl⟩)
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds_col
        obtain ⟨Nu0, hNu0, I0, hI0, hNI⟩ := hnhds_col
        obtain ⟨Nu1, hNu1_sub, hNu1_open, hu_Nu1⟩ := mem_nhds_iff.mp hNu0
        let Nu : Set (BoundDelta (n + 1)) := Nu1 ∩ Ubd
        have hNu_open : IsOpen Nu := hNu1_open.inter hUbd_open
        have hu_Nu : u ∈ Nu := ⟨hu_Nu1, hu_mem_Ubd⟩
        obtain ⟨ε0, hε0_pos, hball⟩ := Metric.mem_nhds_iff.mp hI0
        let εu : ℝ := min ε0 1
        have hεu_pos : 0 < εu := lt_min hε0_pos zero_lt_one
        have hεu_le : εu ≤ 1 := min_le_right _ _
        refine ⟨Nu, εu, Uu, hNu_open, hu_Nu, Set.inter_subset_right, hεu_pos, hεu_le, hUu_open, hw_Uu, ?_⟩
        intro t' w' ht'Nu ht'ε hw'Uu
        have hsI0 : (collarHomeo n ⟨t'.val, t'.property.1⟩).2 ∈ I0 := by
          apply hball
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero,
            abs_of_nonneg (collarHomeo n ⟨t'.val, t'.property.1⟩).2.property.1]
          exact lt_of_lt_of_le ht'ε (min_le_left _ _)
        have ht'WD : t'.val ∈ WD := by
          have hmem := @hNI (collarHomeo n ⟨t'.val, t'.property.1⟩) ⟨hNu1_sub ht'Nu.1, hsI0⟩
          change ((collarHomeo n).symm (collarHomeo n ⟨t'.val, t'.property.1⟩)).val ∈ WD at hmem
          rwa [(collarHomeo n).symm_apply_apply] at hmem
        obtain ⟨t'', ht''WD, ht''eq⟩ := ht'WD
        have ht'_eq : t' = t'' := Subtype.ext ht''eq.symm
        rw [ht'_eq]
        exact @hSTD (t'', w') ⟨hWD_SD ht''WD, hUu_TD hw'Uu⟩
      choose Nu εu Uu hNu_open hu_Nu hNu_sub hεu_pos hεu_le hUu_open hw_Uu hloc_spec using hlocal
      have hK_cov : K ⊆ ⋃ u : K, Nu u.val u.property := fun u hu =>
        Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hu_Nu u hu⟩
      obtain ⟨F_fin, hF_cov⟩ := hK_compact.elim_finite_subcover (fun u : K => Nu u.val u.property)
        (fun u => hNu_open u.val u.property) hK_cov
      let N_all : Set (BoundDelta (n + 1)) := ⋃ u ∈ F_fin, Nu u.val u.property
      have hN_open : IsOpen N_all := isOpen_biUnion fun u _ => hNu_open u.val u.property
      have hComp_closed : IsClosed (d.φTop '' N_allᶜ) :=
        (hN_open.isClosed_compl.isCompact.image d.φTop.continuous).isClosed
      have ha'_notMem : a'.val ∉ d.φTop '' N_allᶜ := by
        rintro ⟨u, huN, hua⟩
        exact huN (hF_cov hua)
      let W1 : Set (Real d.A) := W0 \ (d.φTop '' N_allᶜ)
      have hW1_open : IsOpen W1 := hW0_open.inter hComp_closed.isOpen_compl
      have ha'_W1 : a'.val ∈ W1 := ⟨ha'_mem_W0, ha'_notMem⟩
      have hW1_pre : d.φTop ⁻¹' W1 ⊆ N_all := by
        intro u hu
        by_contra huN
        exact hu.2 ⟨u, huN, rfl⟩
      let ε_val : ℝ := if hne : F_fin.Nonempty then F_fin.inf' hne (fun u => εu u.val u.property) else 1
      have hε_pos : 0 < ε_val := by
        by_cases hne : F_fin.Nonempty
        · simp only [ε_val, dif_pos hne]
          exact (Finset.lt_inf'_iff hne).mpr fun u _ => hεu_pos u.val u.property
        · simp only [ε_val, dif_neg hne]; exact zero_lt_one
      have hε_le : ∀ u ∈ F_fin, ε_val ≤ εu u.val u.property := by
        intro u hu
        have hne : F_fin.Nonempty := ⟨u, hu⟩
        simp only [ε_val, dif_pos hne]
        exact Finset.inf'_le _ hu
      let U_all : Set Z := U0 ∩ ⋂ u ∈ F_fin, Uu u.val u.property
      have hU_all_open : IsOpen U_all :=
        hU0_open.inter (isOpen_biInter_finset fun u _ => hUu_open u.val u.property)
      have hw_U_all : w ∈ U_all := ⟨hw_U0, Set.mem_iInter₂.mpr fun u _ => hw_Uu u.val u.property⟩
      let W_B : Set (Real B) := extOpen d W1 ε_val
      have hW_B_open : IsOpen W_B := extOpen_isOpen d W1 ε_val hW1_open hε_pos
      let W_V : Set V := Subtype.val ⁻¹' W_B
      have hW_V_open : IsOpen W_V := hW_B_open.preimage continuous_subtype_val
      have hv_W_V : v ∈ W_V := by
        change v.val ∈ extOpen d W1 ε_val
        rw [hv_eq]; exact Or.inl ⟨a'.val, ha'_W1, rfl⟩
      refine Filter.mem_of_superset ((hW_V_open.prod hU_all_open).mem_nhds ⟨hv_W_V, hw_U_all⟩) ?_
      rintro ⟨v', w'⟩ ⟨hv'W, hw'U⟩
      rcases hV_surj v' with ⟨a'', ha''⟩ | ⟨t', ht'⟩
      · have hv'_eq : v' = ⟨realMap d.A.ι a''.val, Or.inl ⟨a''.val, a''.property, rfl⟩⟩ := Subtype.ext ha''.symm
        rw [Set.mem_preimage, hv'_eq, heInv_A]
        have ha''_W1 : a''.val ∈ W1 := by
          rw [← extOpen_preA d W1 ε_val hε_pos]
          change realMap d.A.ι a''.val ∈ extOpen d W1 ε_val
          rw [ha'']; exact hv'W
        have ha''_W0_sub : a'' ∈ W0_sub := by
          obtain ⟨x, hxW0, hxeq⟩ := ha''_W1.1
          have : a'' = x := Subtype.ext hxeq.symm
          rwa [this]
        exact @hST0 (a'', w') ⟨hW0_sub_S0 ha''_W0_sub, hU0_T0 hw'U.1⟩
      · have hv'_eq : v' = ⟨d.σTop t'.val, Or.inr ⟨t'.val, t'.property, rfl⟩⟩ := Subtype.ext ht'.symm
        rw [Set.mem_preimage, hv'_eq, heInv_Δ]
        have ht'_col : t'.val ∈ collarSet d W1 ε_val := by
          rw [← extOpen_preΔ d W1 ε_val hε_pos]
          change d.σTop t'.val ∈ extOpen d W1 ε_val
          rw [ht']; exact hv'W
        rcases ht'_col with ⟨_, ht'_col1, ht'_col2⟩
        have hu_N : (collarHomeo n ⟨t'.val, t'.property.1⟩).1 ∈ N_all := hW1_pre ht'_col1
        obtain ⟨u, huF, huNu⟩ := Set.mem_iUnion₂.mp hu_N
        have hs_lt : (collarHomeo n ⟨t'.val, t'.property.1⟩).2.val < εu u.val u.property :=
          lt_of_lt_of_le ht'_col2 (hε_le u huF)
        have hw'_Uu : w' ∈ Uu u.val u.property := Set.mem_iInter₂.mp hw'U.2 u huF
        exact hloc_spec u.val u.property t' w' huNu hs_lt hw'_Uu
    · have ht_ex : ∃ t : CU, d.σTop t.val = v.val :=
        (hV_surj v).resolve_left (fun ⟨a', ha'⟩ => hvA ⟨a'.val, ha'⟩)
      obtain ⟨t, ht⟩ := ht_ex
      have ht_int : ∀ i : Fin (n + 2), 0 < t.val.val i := fun i =>
        lt_of_le_of_ne (t.val.property.1 i) (fun h => hvA (ht ▸ (d.hσTop_mem_A_iff t.val).mpr ⟨i, h.symm⟩))
      have hv_eq : v = ⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩ := Subtype.ext ht.symm
      have hmemΔ : eInvΔ t w ∈ O := by
        have := hmemO; rw [hv_eq, heInv_Δ] at this; exact this
      have hnhdsΔ : (fun p : CU × Z => eInvΔ p.1 p.2) ⁻¹' O ∈ 𝓝 (t, w) :=
        (hO.preimage heInvΔ_cont).mem_nhds hmemΔ
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhdsΔ
      obtain ⟨SD, hSD, TD, hTD, hSTD⟩ := hnhdsΔ
      obtain ⟨WD_sub, hWD_SD, hWD_open, ht_WD⟩ := mem_nhds_iff.mp hSD
      obtain ⟨U_w, hUw_TD, hU_w_open, hw_Uw⟩ := mem_nhds_iff.mp hTD
      have hIntOpen : IsOpen (Set.ofPred (fun t' : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t'.val i)) :=
        isOpen_intDelta n
      let WD_int : Set (Delta (n + 1)) :=
        (Subtype.val '' WD_sub) ∩ Set.ofPred (fun t' : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t'.val i)
      have hWD_int_open : IsOpen WD_int := (hCU_open.isOpenMap_subtype_val _ hWD_open).inter hIntOpen
      let W_B : Set (Real B) := d.σTop '' WD_int
      have hW_B_open : IsOpen W_B := by
        rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
        refine ⟨?_, ?_⟩
        · convert isOpen_empty; ext a''
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, W_B, Set.mem_image]
          rintro ⟨t', ht', ha''⟩
          obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t').mp ⟨a'', ha''.symm⟩
          linarith [ht'.2 i]
        · have hpre : d.σTop ⁻¹' W_B = WD_int := by
            ext t'
            simp only [Set.mem_preimage, W_B, Set.mem_image]
            constructor
            · rintro ⟨t'', ht'', heq⟩
              have ht'_int : ∀ i, 0 < t'.val i := by
                by_contra h; push Not at h; obtain ⟨i, hi⟩ := h
                have h0 := le_antisymm hi (t'.property.1 i)
                obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t'').mp (heq ▸ (d.hσTop_mem_A_iff t').mpr ⟨i, h0⟩)
                linarith [ht''.2 j]
              have hEq : t'' = t' := congrArg Subtype.val (d.hσTop_inj_int ⟨t'', ht''.2⟩ ⟨t', ht'_int⟩ heq)
              rwa [← hEq]
            · intro h; exact ⟨t', h, rfl⟩
          exact hpre.symm ▸ hWD_int_open
      let W_V : Set V := Subtype.val ⁻¹' W_B
      have hW_V_open : IsOpen W_V := hW_B_open.preimage continuous_subtype_val
      have hv_W_V : v ∈ W_V := ⟨t.val, ⟨⟨t, ht_WD, rfl⟩, ht_int⟩, ht⟩
      refine Filter.mem_of_superset ((hW_V_open.prod hU_w_open).mem_nhds ⟨hv_W_V, hw_Uw⟩) ?_
      rintro ⟨v', w'⟩ ⟨⟨t_val, ⟨⟨t', ht'WD, rfl⟩, _⟩, ht'_eq⟩, hw'U⟩
      have hv'_eq : v' = ⟨d.σTop t'.val, Or.inr ⟨t'.val, t'.property, rfl⟩⟩ := Subtype.ext ht'_eq.symm
      rw [Set.mem_preimage, hv'_eq, heInv_Δ]
      exact @hSTD (t', w') ⟨hWD_SD ht'WD, hUw_TD hw'U⟩
  let e : W ≃ₜ V × Z :=
    { toFun := eFun
      invFun := eInv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := heFun_cont
      continuous_invFun := heInv_cont }
  refine ⟨V, hV_open, Or.inl ⟨a, ha_mem, rfl⟩, Z, hZ, e, fun _ => rfl⟩

-- Step D: Interior cell local trivialization at b ∉ range (realMap d.A.ι) for k = n + 1
lemma cell_step_succ_int_base {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1)) :
    ∃ eV : IntDelta (n + 1) ≃ₜ ((Set.range (realMap d.A.ι))ᶜ : Set (Real B)),
      ∀ t : IntDelta (n + 1), (eV t).val = d.σTop t.val := by
  let V : Set (Real B) := (Set.range (realMap d.A.ι))ᶜ
  have hV_open : IsOpen V := (realMap_subcomplex_isClosedEmbedding d.A).isClosed_range.isOpen_compl
  have hInt_mem : ∀ t : IntDelta (n + 1), d.σTop t.val ∈ V := fun t h => by
    obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t.val).mp h
    linarith [t.property i]
  have hInt_bij : Function.Bijective (fun t : IntDelta (n + 1) => (⟨d.σTop t.val, hInt_mem t⟩ : V)) := by
    constructor
    · intro t₁ t₂ h; exact d.hσTop_inj_int t₁ t₂ (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨s, rfl⟩ := d.hπB_quot.surjective x
      cases s with
      | inl a => exact False.elim (hx ⟨a, rfl⟩)
      | inr t =>
        have ht_int : ∀ i, 0 < t.val i := fun i =>
          lt_of_le_of_ne (t.property.1 i) (fun h => hx ((d.hσTop_mem_A_iff t).mpr ⟨i, h.symm⟩))
        exact ⟨⟨t, ht_int⟩, rfl⟩
  have hInt_open : IsOpen (Set.ofPred (fun t : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t.val i)) :=
    isOpen_intDelta n
  have hInt_quot : Topology.IsQuotientMap (fun t : IntDelta (n + 1) => (⟨d.σTop t.val, hInt_mem t⟩ : V)) := by
    have hqV := isQuotientMap_restrict_open d.hπB_quot hV_open
    let g : {s : Real d.A ⊕ Delta (n + 1) // Sum.elim (realMap d.A.ι) d.σTop s ∈ V} → IntDelta (n + 1) := fun s =>
      match s with
      | ⟨Sum.inl a, ha⟩ => False.elim (ha ⟨a, rfl⟩)
      | ⟨Sum.inr t, ht⟩ => ⟨t, fun i =>
          lt_of_le_of_ne (t.property.1 i) (fun h => ht ((d.hσTop_mem_A_iff t).mpr ⟨i, h.symm⟩))⟩
    have hg_cont : Continuous g := by
      rw [continuous_def]
      intro U hU
      have hU_D : IsOpen (Subtype.val '' U : Set (Delta (n + 1))) := hInt_open.isOpenMap_subtype_val _ hU
      have hpre : g ⁻¹' U = Subtype.val ⁻¹' (Sum.inr '' (Subtype.val '' U)) := by
        ext ⟨s, hs⟩
        cases s with
        | inl a => exact False.elim (hs ⟨a, rfl⟩)
        | inr t =>
          simp only [Set.mem_preimage, Set.mem_image, Sum.inr.injEq, exists_eq_right]
          constructor
          · intro h; exact ⟨g ⟨Sum.inr t, hs⟩, h, rfl⟩
          · rintro ⟨t', ht'U, ht'eq⟩
            have hEq : g ⟨Sum.inr t, hs⟩ = t' := Subtype.ext ht'eq.symm
            rwa [hEq]
      rw [hpre]
      exact (isOpen_sum_iff.mpr ⟨by convert isOpen_empty; ext; simp, by convert hU_D; ext; simp⟩).preimage continuous_subtype_val
    refine isQuotientMap_of_surj_isOpen_iff hInt_bij.2 fun U => ⟨fun hU =>
      hU.preimage ((d.σTop.continuous.comp continuous_subtype_val).subtype_mk _), fun hpre => ?_⟩
    rw [← hqV.isOpen_preimage]
    have hEq : (fun x : {s : Real d.A ⊕ Delta (n + 1) // Sum.elim (realMap d.A.ι) d.σTop s ∈ V} =>
        (⟨Sum.elim (realMap d.A.ι) d.σTop x.val, x.property⟩ : V)) ⁻¹' U =
        g ⁻¹' ((fun t : IntDelta (n + 1) => (⟨d.σTop t.val, hInt_mem t⟩ : V)) ⁻¹' U) := by
      ext ⟨s, hs⟩
      cases s with
      | inl a => exact False.elim (hs ⟨a, rfl⟩)
      | inr t => rfl
    rw [hEq]
    exact hpre.preimage hg_cont
  let eV : IntDelta (n + 1) ≃ₜ V :=
    { toEquiv := Equiv.ofBijective _ hInt_bij
      continuous_toFun := (d.σTop.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        rw [← hInt_quot.isOpen_preimage]
        have heq : (fun t : IntDelta (n + 1) => (⟨d.σTop t.val, hInt_mem t⟩ : V)) ⁻¹'
            ((Equiv.ofBijective _ hInt_bij).symm ⁻¹' U) = U := by
          ext t
          simp only [Set.mem_preimage]
          change (Equiv.ofBijective _ hInt_bij).symm (Equiv.ofBijective _ hInt_bij t) ∈ U ↔ t ∈ U
          rw [Equiv.symm_apply_apply]
        exact heq.symm ▸ hU }
  exact ⟨eV, fun _ => rfl⟩

lemma cell_step_succ_int_total {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1)) :
    ∃ eW : {z : Real d.MΔ // ∀ i : Fin (n + 2), 0 < (d.eΔ z).1.val i} ≃ₜ
        {e : Real M // realMap q e ∈ ((Set.range (realMap d.A.ι))ᶜ : Set (Real B))},
      ∀ z, (eW z).val = realMap d.pΔ z.val := by
  let V : Set (Real B) := (Set.range (realMap d.A.ι))ᶜ
  have hV_open : IsOpen V := (realMap_subcomplex_isClosedEmbedding d.A).isClosed_range.isOpen_compl
  have hInt_open : IsOpen (Set.ofPred (fun t : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t.val i)) :=
    isOpen_intDelta n
  let IntMΔ := {z : Real d.MΔ // ∀ i : Fin (n + 2), 0 < (d.eΔ z).1.val i}
  have hIntMΔ_open : IsOpen (Set.ofPred (fun z : Real d.MΔ => ∀ i : Fin (n + 2), 0 < (d.eΔ z).1.val i)) :=
    hInt_open.preimage (continuous_fst.comp d.eΔ.continuous)
  have hIntMΔ_mem : ∀ z : IntMΔ, realMap q (realMap d.pΔ z.val) ∈ V := fun z h => by
    rw [d.hpΔ_comm, ← d.heΔ_fst_eq] at h
    obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff _).mp h
    linarith [z.property i]
  have hIntMΔ_bij : Function.Bijective (fun z : IntMΔ =>
      (⟨realMap d.pΔ z.val, hIntMΔ_mem z⟩ : {e : Real M // realMap q e ∈ V})) := by
    constructor
    · intro z₁ z₂ h
      refine Subtype.ext (d.hpΔ_inj_int z₁.val z₂.val (fun i => ?_) (congrArg Subtype.val h))
      rw [← d.heΔ_fst_eq]; exact z₁.property i
    · rintro ⟨x, hx⟩
      obtain ⟨s, rfl⟩ := d.hπM_quot.surjective x
      cases s with
      | inl y =>
        exfalso; apply hx
        change realMap q (realMap d.MA.ι y) ∈ Set.range (realMap d.A.ι)
        rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
        exact ⟨realMap d.qA y, rfl⟩
      | inr z =>
        have hz_int : ∀ i, 0 < (d.eΔ z).1.val i := fun i =>
          lt_of_le_of_ne ((d.eΔ z).1.property.1 i) (fun h => hx (by
            change realMap q (realMap d.pΔ z) ∈ Set.range (realMap d.A.ι)
            rw [d.hpΔ_comm, ← d.heΔ_fst_eq]; exact (d.hσTop_mem_A_iff _).mpr ⟨i, h.symm⟩))
        exact ⟨⟨z, hz_int⟩, rfl⟩
  have hIntMΔ_quot : Topology.IsQuotientMap (fun z : IntMΔ =>
      (⟨realMap d.pΔ z.val, hIntMΔ_mem z⟩ : {e : Real M // realMap q e ∈ V})) := by
    have hqW := isQuotientMap_restrict_open d.hπM_quot (hV_open.preimage (realMap q).continuous)
    let g : {s : Real (d.A.preimage q) ⊕ Real (Limits.pullback q d.σ) //
        realMap q (Sum.elim (realMap (d.A.preimage q).ι) (realMap (Limits.pullback.fst q d.σ)) s) ∈ V} →
        IntMΔ := fun s =>
      match s with
      | ⟨Sum.inl y, hy⟩ => False.elim (hy (by
          change realMap q (realMap d.MA.ι y) ∈ Set.range (realMap d.A.ι)
          rw [← realMap_comp, ← d.hqA_comm, realMap_comp]; exact ⟨realMap d.qA y, rfl⟩))
      | ⟨Sum.inr z, hz⟩ => ⟨z, fun i =>
          lt_of_le_of_ne ((d.eΔ z).1.property.1 i) (fun h => hz (by
            change realMap q (realMap d.pΔ z) ∈ Set.range (realMap d.A.ι)
            rw [d.hpΔ_comm, ← d.heΔ_fst_eq]; exact (d.hσTop_mem_A_iff _).mpr ⟨i, h.symm⟩))⟩
    have hg_cont : Continuous g := by
      rw [continuous_def]
      intro U hU
      have hU_M : IsOpen (Subtype.val '' U : Set (Real d.MΔ)) := hIntMΔ_open.isOpenMap_subtype_val _ hU
      have hpre : g ⁻¹' U = Subtype.val ⁻¹' (Sum.inr '' (Subtype.val '' U)) := by
        ext ⟨s, hs⟩
        cases s with
        | inl y =>
          exact False.elim (hs (by
            change realMap q (realMap d.MA.ι y) ∈ Set.range (realMap d.A.ι)
            rw [← realMap_comp, ← d.hqA_comm, realMap_comp]; exact ⟨realMap d.qA y, rfl⟩))
        | inr z =>
          simp only [Set.mem_preimage, Set.mem_image, Sum.inr.injEq, exists_eq_right]
          constructor
          · intro h; exact ⟨g ⟨Sum.inr z, hs⟩, h, rfl⟩
          · rintro ⟨z', hz'U, hz'eq⟩
            have hEq : g ⟨Sum.inr z, hs⟩ = z' := Subtype.ext hz'eq.symm
            rwa [hEq]
      rw [hpre]
      exact (isOpen_sum_iff.mpr ⟨by convert isOpen_empty; ext; simp, by convert hU_M; ext; simp⟩).preimage continuous_subtype_val
    refine isQuotientMap_of_surj_isOpen_iff hIntMΔ_bij.2 fun U => ⟨fun hU =>
      hU.preimage (((realMap d.pΔ).continuous.comp continuous_subtype_val).subtype_mk _), fun hpre => ?_⟩
    rw [← hqW.isOpen_preimage]
    have hEq : (fun x : {s : Real (d.A.preimage q) ⊕ Real (Limits.pullback q d.σ) //
        realMap q (Sum.elim (realMap (d.A.preimage q).ι) (realMap (Limits.pullback.fst q d.σ)) s) ∈ V} =>
        (⟨Sum.elim (realMap (d.A.preimage q).ι) (realMap (Limits.pullback.fst q d.σ)) x.val, x.property⟩ :
          {e : Real M // realMap q e ∈ V})) ⁻¹' U =
        g ⁻¹' ((fun z : IntMΔ => (⟨realMap d.pΔ z.val, hIntMΔ_mem z⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹' U) := by
      ext ⟨s, hs⟩
      cases s with
      | inl y =>
        exact False.elim (hs (by
          change realMap q (realMap d.MA.ι y) ∈ Set.range (realMap d.A.ι)
          rw [← realMap_comp, ← d.hqA_comm, realMap_comp]; exact ⟨realMap d.qA y, rfl⟩))
      | inr z => rfl
    have hopen : IsOpen ((fun x : {s : Real (d.A.preimage q) ⊕ Real (Limits.pullback q d.σ) //
        realMap q (Sum.elim (realMap (d.A.preimage q).ι) (realMap (Limits.pullback.fst q d.σ)) s) ∈ V} =>
        (⟨Sum.elim (realMap (d.A.preimage q).ι) (realMap (Limits.pullback.fst q d.σ)) x.val, x.property⟩ :
          {e : Real M // realMap q e ∈ V})) ⁻¹' U) := by
      rw [hEq]
      exact hpre.preimage hg_cont
    exact hopen
  let eW : IntMΔ ≃ₜ {e : Real M // realMap q e ∈ V} :=
    { toEquiv := Equiv.ofBijective _ hIntMΔ_bij
      continuous_toFun := ((realMap d.pΔ).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        rw [← hIntMΔ_quot.isOpen_preimage]
        have heq : (fun z : IntMΔ => (⟨realMap d.pΔ z.val, hIntMΔ_mem z⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹'
            ((Equiv.ofBijective _ hIntMΔ_bij).symm ⁻¹' U) = U := by
          ext z
          simp only [Set.mem_preimage]
          change (Equiv.ofBijective _ hIntMΔ_bij).symm (Equiv.ofBijective _ hIntMΔ_bij z) ∈ U ↔ z ∈ U
          rw [Equiv.symm_apply_apply]
        exact heq.symm ▸ hU }
  exact ⟨eW, fun _ => rfl⟩

lemma cell_step_succ_int {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1))
    (b : Real B) (hb : b ∉ Set.range (realMap d.A.ι)) :
    ∃ (V : Set (Real B)) (_ : IsOpen V) (_ : b ∈ V)
      (Z : Type) (_ : TopologicalSpace Z)
      (e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z),
      ∀ x, (e x).1.val = realMap q x.val := by
  let V : Set (Real B) := (Set.range (realMap d.A.ι))ᶜ
  have hV_open : IsOpen V := (realMap_subcomplex_isClosedEmbedding d.A).isClosed_range.isOpen_compl
  obtain ⟨eV, heV⟩ := cell_step_succ_int_base d
  obtain ⟨eW, heW⟩ := cell_step_succ_int_total d
  let IntMΔ := {z : Real d.MΔ // ∀ i : Fin (n + 2), 0 < (d.eΔ z).1.val i}
  let eInt : IntMΔ ≃ₜ IntDelta (n + 1) × Real d.F :=
    { toFun := fun z => (⟨(d.eΔ z.val).1, z.property⟩, (d.eΔ z.val).2)
      invFun := fun p => ⟨d.eΔ.symm (p.1.val, p.2), by rw [d.eΔ.apply_symm_apply]; exact p.1.property⟩
      left_inv := fun z => Subtype.ext (d.eΔ.symm_apply_apply z.val)
      right_inv := fun ⟨t, f⟩ => by
        apply Prod.ext
        · apply Subtype.ext; exact congrArg (fun p : Delta (n + 1) × Real d.F => p.1) (d.eΔ.apply_symm_apply (t.val, f))
        · exact congrArg (fun p : Delta (n + 1) × Real d.F => p.2) (d.eΔ.apply_symm_apply (t.val, f))
      continuous_toFun := ((continuous_fst.comp (d.eΔ.continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp (d.eΔ.continuous.comp continuous_subtype_val))
      continuous_invFun := (d.eΔ.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk
          (fun p => by dsimp only [Function.comp_apply]; rw [d.eΔ.apply_symm_apply]; exact p.1.property) }
  let e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Real d.F :=
    eW.symm.trans (eInt.trans (Homeomorph.prodCongr eV (Homeomorph.refl _)))
  refine ⟨V, hV_open, hb, Real d.F, inferInstance, e, fun x => ?_⟩
  have hval : realMap d.pΔ (eW.symm x).val = x.val := by
    rw [← heW (eW.symm x), eW.apply_symm_apply]
  change (eV ⟨(d.eΔ (eW.symm x).val).1, (eW.symm x).property⟩).val = realMap q x.val
  rw [heV]
  change d.σTop (d.eΔ (eW.symm x).val).1 = realMap q x.val
  rw [d.heΔ_fst_eq, ← d.hpΔ_comm, hval]

lemma cell_step {M B : SSet.{0}} {q : M ⟶ B} {k : ℕ} (d : CellAttach M B q k) :
    T2Space (Real B) ∧
    ∀ b : Real B,
      ∃ (V : Set (Real B)) (_ : IsOpen V) (_ : b ∈ V)
        (Z : Type) (_ : TopologicalSpace Z)
        (e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z),
        ∀ x, (e x).1.val = realMap q x.val := by
  cases k with
  | zero => exact cell_step_zero d
  | succ n =>
    refine ⟨cell_step_succ_t2 d, fun b => ?_⟩
    by_cases hb : b ∈ Set.range (realMap d.A.ι)
    · obtain ⟨a, rfl⟩ := hb
      exact cell_step_succ_collar d a
    · exact cell_step_succ_int d b hb

-- Main inductive theorem: T2Space (Real B) and local triviality of realMap q
theorem main_inductive :
    ∀ (N : ℕ) (M B : SSet.{0}) [B.Finite],
      Nat.card B.N = N →
      ∀ (q : M ⟶ B),
        (∀ (k : ℕ) (s : Δ[k] ⟶ B),
          ∃ (F : SSet.{0}) (e : Limits.pullback q s ≅ Δ[k] ⨯ F),
            e.hom ≫ Limits.prod.fst = Limits.pullback.snd q s) →
        T2Space (Real B) ∧
        ∀ b : Real B,
          ∃ (V : Set (Real B)) (_ : IsOpen V) (_ : b ∈ V)
            (Z : Type) (_ : TopologicalSpace Z)
            (e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z),
            ∀ x, (e x).1.val = realMap q x.val := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro M B hBfin hcard q hq
    by_cases hN0 : IsEmpty B.N
    · have hRealEmpty : IsEmpty (Real B) := ⟨fun b => by
        rcases hcb : canon b with ⟨m, v, _⟩
        exact hN0.false (SSet.N.mk v.val v.property)⟩
      exact ⟨inferInstance, fun b => hRealEmpty.elim b⟩
    · rw [not_isEmpty_iff] at hN0
      haveI : Fintype B.N := Fintype.ofFinite B.N
      obtain ⟨s₀_raw, _, hs₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset B.N)
        (fun s : B.N => s.dim) Finset.univ_nonempty
      obtain ⟨k, s₀_val, hs₀_eq⟩ := s₀_raw.mk_surjective
      subst hs₀_eq
      let s₀ : B.N := SSet.N.mk s₀_val.val s₀_val.property
      let A : B.Subcomplex := ⨆ (s : B.N) (_ : s ≠ s₀), s.subcomplex
      have hs₀_notMem : s₀_val.val ∉ A.obj (Opposite.op ⦋k⦌) := by
        intro hmem
        simp only [A, Subfunctor.iSup_obj] at hmem
        rw [Set.mem_iUnion] at hmem
        obtain ⟨s, hms⟩ := hmem
        rw [Set.mem_iUnion] at hms
        obtain ⟨hsne, hms⟩ := hms
        have hle : s₀ ≤ s := (SSet.N.le_iff).mpr ((SSet.Subcomplex.ofSimplex_le_iff _ _).mpr hms)
        have hlt : s₀ < s := lt_of_le_of_ne hle hsne.symm
        have hdim : s₀.dim < s.dim := SSet.N.dim_lt_of_lt hlt
        exact not_lt_of_ge (hs₀_max s (Finset.mem_univ s)) hdim
      have hother_mem : ∀ s : B.N, s ≠ s₀ → s.simplex ∈ A.obj (Opposite.op ⦋s.dim⦌) := by
        intro s hsne
        simp only [A, Subfunctor.iSup_obj, Set.mem_iUnion]
        exact ⟨s, hsne, SSet.Subcomplex.mem_ofSimplex_obj _⟩
      have hcardA : Nat.card A.toSSet.N < N := by
        rw [← hcard]
        haveI : Fintype A.toSSet.N := Fintype.ofFinite A.toSSet.N
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        let f : A.toSSet.N → B.N := fun s =>
          SSet.N.mk s.simplex.val ((A.mem_nonDegenerate_iff _).mp s.nonDegenerate)
        have hf_inj : Function.Injective f := by
          intro s₁ s₂ h
          obtain ⟨d₁, x₁, rfl⟩ := s₁.mk_surjective
          obtain ⟨d₂, x₂, rfl⟩ := s₂.mk_surjective
          have htoS := (SSet.N.ext_iff _ _).mp h
          have hd : d₁ = d₂ := SSet.S.dim_eq_of_eq htoS
          subst d₁
          have hval : x₁.val.val = x₂.val.val := (SSet.S.ext_iff x₁.val.val x₂.val.val).mp htoS
          rw [SSet.N.ext_iff]
          exact (SSet.S.ext_iff x₁.val x₂.val).mpr (Subtype.ext hval)
        have hs₀_not_range : s₀ ∉ Set.range f := by
          rintro ⟨s, hs⟩
          obtain ⟨d, x, rfl⟩ := s.mk_surjective
          have htoS := (SSet.N.ext_iff _ _).mp hs
          have hd : d = k := SSet.S.dim_eq_of_eq htoS
          subst d
          have hval : x.val.val = s₀_val.val := (SSet.S.ext_iff x.val.val s₀_val.val).mp htoS
          exact hs₀_notMem (hval ▸ x.val.property)
        exact Fintype.card_lt_of_injective_of_notMem f hf_inj hs₀_not_range
      let σ : Δ[k] ⟶ B := SSet.yonedaEquiv.symm s₀_val.val
      have hσ_app : ∀ (m : ℕ) (x : Δ[k] _⦋m⦌),
          σ.app (Opposite.op ⦋m⦌) x = B.map (SSet.stdSimplex.objEquiv x).op s₀_val.val := fun _ _ => rfl
      have hσ_mem_A_iff : ∀ (m : ℕ) (x : Δ[k] _⦋m⦌),
          σ.app (Opposite.op ⦋m⦌) x ∈ A.obj (Opposite.op ⦋m⦌) ↔
          x ∈ (∂Δ[k]).obj (Opposite.op ⦋m⦌) := by
        intro m x
        let f : ⦋m⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv x
        have hfx : σ.app (Opposite.op ⦋m⦌) x = B.map f.op s₀_val.val := hσ_app m x
        constructor
        · intro hmem
          change ¬ Function.Surjective (SSet.stdSimplex.asOrderHom x)
          intro hsurj
          have hf_epi : Epi f := SimplexCategory.epi_iff_surjective.mpr hsurj
          haveI : IsSplitEpi f := isSplitEpi_of_epi f
          let g : ⦋k⦌ ⟶ ⦋m⦌ := section_ f
          have hback : B.map g.op (σ.app (Opposite.op ⦋m⦌) x) = s₀_val.val := by
            rw [hfx, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
              IsSplitEpi.id, op_id]
            simp
          exact hs₀_notMem (hback ▸ A.map g.op hmem)
        · intro hxbd
          have hnsurj : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom x) := hxbd
          have hnepi : ¬ Epi f := fun he => hnsurj (SimplexCategory.epi_iff_surjective.mp he)
          let imLen : ℕ := (Limits.image f).len
          have him_lt : imLen < k := by
            have hle : imLen ≤ k := SimplexCategory.len_le_of_mono (Limits.image.ι f)
            refine lt_of_le_of_ne hle fun heq => hnepi ?_
            have hiso : IsIso (Limits.image.ι f) := by
              rw [SimplexCategory.isIso_iff_of_mono]
              exact heq
            rw [← Limits.image.fac f]
            infer_instance
          let uim : B _⦋imLen⦌ := B.map (Limits.image.ι f).op s₀_val.val
          obtain ⟨d, e, he, v, hv⟩ := B.exists_nonDegenerate uim
          have hd_le : d ≤ imLen := SimplexCategory.len_le_of_epi e
          have hv_ne : SSet.N.mk v.val v.property ≠ s₀ := by
            intro h
            have hdim : d = k := congrArg (fun z : B.N => z.dim) h
            omega
          have hv_mem : v.val ∈ A.obj (Opposite.op ⦋d⦌) := hother_mem (SSet.N.mk v.val v.property) hv_ne
          have huim_mem : uim ∈ A.obj (Opposite.op ⦋imLen⦌) := by rw [hv]; exact A.map e.op hv_mem
          rw [hfx, ← Limits.image.fac f, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
          exact A.map (Limits.factorThruImage f).op huim_mem
      have hσ_surj_off_A : ∀ (m : ℕ) (u : B _⦋m⦌), u ∉ A.obj (Opposite.op ⦋m⦌) →
          ∃ x : Δ[k] _⦋m⦌, x ∉ (∂Δ[k]).obj (Opposite.op ⦋m⦌) ∧ σ.app (Opposite.op ⦋m⦌) x = u := by
        intro m u hu
        obtain ⟨d, f, hf, v, hv⟩ := B.exists_nonDegenerate u
        have hveq : SSet.N.mk v.val v.property = s₀ := by
          by_contra hne
          exact hu (hv ▸ A.map f.op (hother_mem (SSet.N.mk v.val v.property) hne))
        have htoS := (SSet.N.ext_iff _ _).mp hveq
        have hd : d = k := SSet.S.dim_eq_of_eq htoS
        subst d
        have hv_val : v.val = s₀_val.val := (SSet.S.ext_iff v.val s₀_val.val).mp htoS
        let x : Δ[k] _⦋m⦌ := SSet.stdSimplex.objEquiv.symm f
        have hσx : σ.app (Opposite.op ⦋m⦌) x = u := by
          rw [hσ_app, hv, hv_val]; rfl
        refine ⟨x, fun hbd => hu (hσx ▸ (hσ_mem_A_iff m x).mpr hbd), hσx⟩
      have hσ_inj_off_bd : ∀ (m : ℕ) (x₁ x₂ : Δ[k] _⦋m⦌),
          x₁ ∉ (∂Δ[k]).obj (Opposite.op ⦋m⦌) →
          σ.app (Opposite.op ⦋m⦌) x₁ = σ.app (Opposite.op ⦋m⦌) x₂ → x₁ = x₂ := by
        intro m x₁ x₂ hx₁ heq
        have hepi₁ : Epi (SSet.stdSimplex.objEquiv x₁) := by
          rw [SimplexCategory.epi_iff_surjective]; by_contra h; exact hx₁ h
        have hmap : B.map (SSet.stdSimplex.objEquiv x₁).op s₀_val.val =
            B.map (SSet.stdSimplex.objEquiv x₂).op s₀_val.val := by
          rw [← hσ_app, ← hσ_app, heq]
        have hf_eq := @SSet.unique_nonDegenerate_map B m (B.map (SSet.stdSimplex.objEquiv x₁).op s₀_val.val)
          k (SSet.stdSimplex.objEquiv x₁) hepi₁ s₀_val rfl
          (SSet.stdSimplex.objEquiv x₂) s₀_val hmap
        exact SSet.stdSimplex.objEquiv.injective hf_eq
      let φ : (∂Δ[k] : SSet.{0}) ⟶ (A : SSet.{0}) :=
        { app := fun m => TypeCat.ofHom fun x =>
            ⟨σ.app m x.val, by
              obtain ⟨m⟩ := m
              induction m using SimplexCategory.rec with | _ m =>
              exact (hσ_mem_A_iff m x.val).mpr x.property⟩
          naturality := fun _ _ f => by
            ext ⟨x, hx⟩; apply Subtype.ext; exact ConcreteCategory.congr_hom (σ.naturality f) x }
      have hφ_comm : φ ≫ A.ι = (∂Δ[k]).ι ≫ σ := by ext m ⟨x, hx⟩; rfl
      let MA : M.Subcomplex := A.preimage q
      let qA : (MA : SSet.{0}) ⟶ (A : SSet.{0}) := subcomplexPreimageMap q A
      have hqA : ∀ (k' : ℕ) (s : Δ[k'] ⟶ (A : SSet.{0})),
          ∃ (F : SSet.{0}) (e : Limits.pullback qA s ≅ Δ[k'] ⨯ F),
            e.hom ≫ Limits.prod.fst = Limits.pullback.snd qA s :=
        fun k' s => pullback_iso_subcomplex q A k' s hq
      obtain ⟨hT2A, hLocA⟩ := ih (Nat.card A.toSSet.N) hcardA MA A rfl qA hqA
      let σTop : C(Delta k, Real B) :=
        (realMap σ).comp ⟨(realDeltaHomeo k).symm, (realDeltaHomeo k).symm.continuous⟩
      let πB : Real A ⊕ Delta k → Real B := Sum.elim (realMap A.ι) σTop
      have hπB_quot : Topology.IsQuotientMap πB := by
        refine isQuotientMap_of_surj_isOpen_iff ?_ ?_
        · intro b
          refine Quot.inductionOn b fun ⟨m, u, t⟩ => ?_
          by_cases hu : u ∈ A.obj (Opposite.op ⦋m⦌)
          · exact ⟨Sum.inl (Quot.mk (SSetRel A) ⟨m, ⟨u, hu⟩, t⟩), rfl⟩
          · obtain ⟨x, _, rfl⟩ := hσ_surj_off_A m u hu
            refine ⟨Sum.inr (realDeltaHomeo k (Quot.mk (SSetRel Δ[k]) ⟨m, x, t⟩)), ?_⟩
            change realMap σ ((realDeltaHomeo k).symm (realDeltaHomeo k _)) = _
            rw [(realDeltaHomeo k).symm_apply_apply]; rfl
        · intro U
          constructor
          · intro hU; exact hU.preimage (Continuous.sumElim (realMap A.ι).continuous σTop.continuous)
          · intro hpre
            rw [isOpen_sum_iff] at hpre
            rw [isOpen_coinduced, isOpen_sigma_iff]
            intro m
            rw [isOpen_sigma_iff]
            intro u
            by_cases hu : u ∈ A.obj (Opposite.op ⦋m⦌)
            · have hcont : Continuous fun t : Delta m => Quot.mk (SSetRel A) ⟨m, ⟨u, hu⟩, t⟩ :=
                continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := (⟨u, hu⟩ : A _⦋m⦌))))
              exact hpre.1.preimage hcont
            · obtain ⟨x, _, rfl⟩ := hσ_surj_off_A m u hu
              have hcont : Continuous fun t : Delta m => realDeltaHomeo k (Quot.mk (SSetRel Δ[k]) ⟨m, x, t⟩) :=
                (realDeltaHomeo k).continuous.comp
                  (continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := x))))
              have heq : (fun t : Delta m => Quot.mk (SSetRel B) ⟨m, σ.app _ x, t⟩) ⁻¹' U =
                  (fun t : Delta m => realDeltaHomeo k (Quot.mk (SSetRel Δ[k]) ⟨m, x, t⟩)) ⁻¹' (σTop ⁻¹' U) := by
                ext t
                simp only [Set.mem_preimage, σTop, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
                  (realDeltaHomeo k).symm_apply_apply]
                rfl
              exact heq.symm ▸ hpre.2.preimage hcont
      have hσTop_bound : ∀ u : BoundDelta k,
          realMap σ ((realDeltaHomeo k).symm u.val) = realMap A.ι (realMap φ ((realBoundaryHomeo k).symm u)) := fun u => by
        rw [← realMap_boundary_symm k u, ← realMap_comp, ← realMap_comp, hφ_comm]
      have hσ_id : σ.app (Opposite.op ⦋k⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) = s₀_val.val := by
        rw [hσ_app]; simp
      have hσTop_mem_A_iff : ∀ t : Delta k,
          realMap σ ((realDeltaHomeo k).symm t) ∈ Set.range (realMap A.ι) ↔ ∃ i : Fin (k + 1), t.val i = 0 := by
        intro t
        constructor
        · intro h
          by_contra hpos
          push Not at hpos
          have ht_int : ∀ i : Fin (k + 1), 0 < t.val i := fun i =>
            lt_of_le_of_ne (t.property.1 i) (Ne.symm (hpos i))
          have hc : canon (realMap σ ((realDeltaHomeo k).symm t)) = ⟨k, s₀_val, ⟨t, ht_int⟩⟩ := by
            have h1 : realMap σ ((realDeltaHomeo k).symm t) = Quot.mk (SSetRel B) ⟨k, s₀_val.val, t⟩ := by
              change Quot.mk (SSetRel B) ⟨k, σ.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)), t⟩ = _
              rw [hσ_id]
            rw [h1]
            exact canon_ofCanon ⟨k, s₀_val, ⟨t, ht_int⟩⟩
          rw [mem_range_realMap_subcomplex_iff, hc] at h
          exact hs₀_notMem h
        · intro ht
          exact ⟨realMap φ ((realBoundaryHomeo k).symm ⟨t, ht⟩), (hσTop_bound ⟨t, ht⟩).symm⟩
      have hσTop_inj_int : ∀ t₁ t₂ : IntDelta k,
          realMap σ ((realDeltaHomeo k).symm t₁.val) = realMap σ ((realDeltaHomeo k).symm t₂.val) → t₁ = t₂ := by
        intro t₁ t₂ h
        have hc : ∀ t : IntDelta k, canon (realMap σ ((realDeltaHomeo k).symm t.val)) =
            ⟨k, s₀_val, t⟩ := by
          intro t
          have h1 : realMap σ ((realDeltaHomeo k).symm t.val) = Quot.mk (SSetRel B) ⟨k, s₀_val.val, t.val⟩ := by
            change Quot.mk (SSetRel B) ⟨k, σ.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)), t.val⟩ = _
            rw [hσ_id]
          rw [h1]
          exact canon_ofCanon ⟨k, s₀_val, t⟩
        have heq := (hc t₁).symm.trans ((congrArg canon h).trans (hc t₂))
        exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
      let MΔ : SSet.{0} := Limits.pullback q σ
      let pΔ : MΔ ⟶ M := Limits.pullback.fst q σ
      let qΔ : MΔ ⟶ Δ[k] := Limits.pullback.snd q σ
      let πM : Real MA ⊕ Real MΔ → Real M := Sum.elim (realMap MA.ι) (realMap pΔ)
      have hπM_quot : Topology.IsQuotientMap πM := by
        refine isQuotientMap_of_surj_isOpen_iff ?_ ?_
        · intro z
          refine Quot.inductionOn z fun ⟨m, w, t⟩ => ?_
          by_cases hw : q.app (Opposite.op ⦋m⦌) w ∈ A.obj (Opposite.op ⦋m⦌)
          · exact ⟨Sum.inl (Quot.mk (SSetRel MA) ⟨m, ⟨w, hw⟩, t⟩), rfl⟩
          · obtain ⟨x, _, hx⟩ := hσ_surj_off_A m (q.app _ w) hw
            obtain ⟨y, hy1, _⟩ := pullback_exists_simplex q σ w x hx.symm
            refine ⟨Sum.inr (Quot.mk (SSetRel MΔ) ⟨m, y, t⟩), ?_⟩
            change Quot.mk (SSetRel M) ⟨m, pΔ.app _ y, t⟩ = _
            rw [hy1]
        · intro U
          constructor
          · intro hU; exact hU.preimage (Continuous.sumElim (realMap MA.ι).continuous (realMap pΔ).continuous)
          · intro hpre
            rw [isOpen_sum_iff] at hpre
            rw [isOpen_coinduced, isOpen_sigma_iff]
            intro m
            rw [isOpen_sigma_iff]
            intro w
            by_cases hw : q.app (Opposite.op ⦋m⦌) w ∈ A.obj (Opposite.op ⦋m⦌)
            · have hcont : Continuous fun t : Delta m => Quot.mk (SSetRel MA) ⟨m, ⟨w, hw⟩, t⟩ :=
                continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := (⟨w, hw⟩ : MA _⦋m⦌))))
              exact hpre.1.preimage hcont
            · obtain ⟨x, _, hx⟩ := hσ_surj_off_A m (q.app _ w) hw
              obtain ⟨y, hy1, _⟩ := pullback_exists_simplex q σ w x hx.symm
              have hcont : Continuous fun t : Delta m => Quot.mk (SSetRel MΔ) ⟨m, y, t⟩ :=
                continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := y)))
              have heq : (fun t : Delta m => Quot.mk (SSetRel M) ⟨m, w, t⟩) ⁻¹' U =
                  (fun t : Delta m => Quot.mk (SSetRel MΔ) ⟨m, y, t⟩) ⁻¹' (realMap pΔ ⁻¹' U) := by
                ext t; simp only [Set.mem_preimage]; change _ ∈ U ↔ Quot.mk (SSetRel M) ⟨m, pΔ.app _ y, t⟩ ∈ U
                rw [hy1]
              exact heq.symm ▸ hpre.2.preimage hcont
      have hpΔ_comm : ∀ z : Real MΔ,
          realMap q (realMap pΔ z) = realMap σ ((realDeltaHomeo k).symm (realDeltaHomeo k (realMap qΔ z))) := by
        intro z
        rw [(realDeltaHomeo k).symm_apply_apply, ← realMap_comp, ← realMap_comp, Limits.pullback.condition]
      have hpΔ_mem_MA_iff : ∀ z : Real MΔ,
          realMap pΔ z ∈ Set.range (realMap MA.ι) ↔
          ∃ i : Fin (k + 1), (realDeltaHomeo k (realMap qΔ z)).val i = 0 := by
        intro z
        rw [← realMap_preimage_iff q A, hpΔ_comm, hσTop_mem_A_iff]
      have hpΔ_inj_int : ∀ z₁ z₂ : Real MΔ,
          (∀ i : Fin (k + 1), 0 < (realDeltaHomeo k (realMap qΔ z₁)).val i) →
          realMap pΔ z₁ = realMap pΔ z₂ → z₁ = z₂ := by
        intro z₁ z₂ hz₁_int hEq
        have hz_nondeg : ∀ (m : ℕ) (v : MΔ.nonDegenerate m) (t : IntDelta m),
            (∀ i : Fin (k + 1), 0 < (realDeltaHomeo k (realMap qΔ (Quot.mk (SSetRel MΔ) ⟨m, v.val, t.val⟩))).val i) →
            pΔ.app (Opposite.op ⦋m⦌) v.val ∈ M.nonDegenerate m ∧
            qΔ.app (Opposite.op ⦋m⦌) v.val ∉ (∂Δ[k]).obj (Opposite.op ⦋m⦌) := by
          intro m v t hz_int
          let z : Real MΔ := Quot.mk (SSetRel MΔ) ⟨m, v.val, t.val⟩
          have hqΔ_notbd : qΔ.app (Opposite.op ⦋m⦌) v.val ∉ (∂Δ[k]).obj (Opposite.op ⦋m⦌) := by
            intro hbd
            have hmem : realMap pΔ z ∈ Set.range (realMap MA.ι) := by
              rw [← realMap_preimage_iff q A, hpΔ_comm, hσTop_mem_A_iff, ← realDeltaHomeo_symm_apply_boundary,
                (realDeltaHomeo k).symm_apply_apply]
              exact ⟨Quot.mk (SSetRel (∂Δ[k])) ⟨m, ⟨qΔ.app _ v.val, hbd⟩, t.val⟩, rfl⟩
            obtain ⟨i, hi⟩ := (hpΔ_mem_MA_iff z).mp hmem
            linarith [hz_int i]
          refine ⟨?_, hqΔ_notbd⟩
          intro hdeg
          rw [SSet.mem_degenerate_iff] at hdeg
          obtain ⟨d, hd, f, hf, w, hw⟩ := hdeg
          have hqw : q.app (Opposite.op ⦋d⦌) w ∉ A.obj (Opposite.op ⦋d⦌) := by
            intro hmem
            have h1 : σ.app (Opposite.op ⦋m⦌) (qΔ.app (Opposite.op ⦋m⦌) v.val) =
                B.map f.op (q.app (Opposite.op ⦋d⦌) w) := by
              have hcond := ConcreteCategory.congr_hom
                (congrArg (fun g : MΔ ⟶ B => g.app (Opposite.op ⦋m⦌)) (Limits.pullback.condition (f := q) (g := σ))) v.val
              change q.app _ (pΔ.app _ v.val) = σ.app _ (qΔ.app _ v.val) at hcond
              rw [← hcond, ← hw, ← ConcreteCategory.comp_apply, q.naturality f.op]; rfl
            have h2 : σ.app (Opposite.op ⦋m⦌) (qΔ.app (Opposite.op ⦋m⦌) v.val) ∈ A.obj (Opposite.op ⦋m⦌) :=
              h1 ▸ A.map f.op hmem
            exact hqΔ_notbd ((hσ_mem_A_iff m _).mp h2)
          obtain ⟨y, _, hy⟩ := hσ_surj_off_A d (q.app _ w) hqw
          obtain ⟨z', hz'1, hz'2⟩ := pullback_exists_simplex q σ w y hy.symm
          have hv_eq : MΔ.map f.op z' = v.val := by
            apply pullback_simplex_ext q σ
            · change pΔ.app (Opposite.op ⦋m⦌) (MΔ.map f.op z') = pΔ.app (Opposite.op ⦋m⦌) v.val
              have hnat := ConcreteCategory.congr_hom (pΔ.naturality f.op) z'
              change pΔ.app (Opposite.op ⦋m⦌) (MΔ.map f.op z') = M.map f.op (pΔ.app (Opposite.op ⦋d⦌) z') at hnat
              rw [hnat, hz'1, hw]
            · change qΔ.app (Opposite.op ⦋m⦌) (MΔ.map f.op z') = qΔ.app (Opposite.op ⦋m⦌) v.val
              symm
              apply hσ_inj_off_bd m _ _ hqΔ_notbd
              have hcond := ConcreteCategory.congr_hom
                (congrArg (fun g : MΔ ⟶ B => g.app (Opposite.op ⦋m⦌)) (Limits.pullback.condition (f := q) (g := σ))) v.val
              have hcond' := ConcreteCategory.congr_hom
                (congrArg (fun g : MΔ ⟶ B => g.app (Opposite.op ⦋m⦌)) (Limits.pullback.condition (f := q) (g := σ))) (MΔ.map f.op z')
              change q.app _ (pΔ.app _ v.val) = σ.app _ (qΔ.app _ v.val) at hcond
              change q.app _ (pΔ.app _ (MΔ.map f.op z')) = σ.app _ (qΔ.app _ (MΔ.map f.op z')) at hcond'
              rw [← hcond, ← hcond']
              congr 1
              have hnat := ConcreteCategory.congr_hom (pΔ.naturality f.op) z'
              change pΔ.app (Opposite.op ⦋m⦌) (MΔ.map f.op z') = M.map f.op (pΔ.app (Opposite.op ⦋d⦌) z') at hnat
              rw [hnat, hz'1, hw]
          exact v.property ⟨d, hd, f, z', hv_eq⟩
        have hz₂_int : ∀ i : Fin (k + 1), 0 < (realDeltaHomeo k (realMap qΔ z₂)).val i := by
          have heq_t : realDeltaHomeo k (realMap qΔ z₁) = realDeltaHomeo k (realMap qΔ z₂) := by
            have hqeq : realMap σ ((realDeltaHomeo k).symm (realDeltaHomeo k (realMap qΔ z₁))) =
                realMap σ ((realDeltaHomeo k).symm (realDeltaHomeo k (realMap qΔ z₂))) := by
              rw [← hpΔ_comm, ← hpΔ_comm, hEq]
            by_cases h2bd : ∃ i : Fin (k + 1), (realDeltaHomeo k (realMap qΔ z₂)).val i = 0
            · have hmem : realMap σ ((realDeltaHomeo k).symm (realDeltaHomeo k (realMap qΔ z₁))) ∈
                  Set.range (realMap A.ι) := hqeq ▸ (hσTop_mem_A_iff _).mpr h2bd
              obtain ⟨i, hi⟩ := (hσTop_mem_A_iff _).mp hmem
              exact False.elim (ne_of_gt (hz₁_int i) hi)
            · push Not at h2bd
              have h2int : ∀ i, 0 < (realDeltaHomeo k (realMap qΔ z₂)).val i := fun i =>
                lt_of_le_of_ne ((realDeltaHomeo k (realMap qΔ z₂)).property.1 i) (Ne.symm (h2bd i))
              exact congrArg Subtype.val (hσTop_inj_int ⟨_, hz₁_int⟩ ⟨_, h2int⟩ hqeq)
          rw [← heq_t]; exact hz₁_int
        apply (canonEquiv MΔ).injective
        rcases hc1 : canon z₁ with ⟨m₁, v₁, t₁⟩
        rcases hc2 : canon z₂ with ⟨m₂, v₂, t₂⟩
        have hz1_eq : z₁ = Quot.mk (SSetRel MΔ) ⟨m₁, v₁.val, t₁.val⟩ := by rw [← ofCanon_canon z₁, hc1]; rfl
        have hz2_eq : z₂ = Quot.mk (SSetRel MΔ) ⟨m₂, v₂.val, t₂.val⟩ := by rw [← ofCanon_canon z₂, hc2]; rfl
        obtain ⟨hnd1, hnb1⟩ := hz_nondeg m₁ v₁ t₁ (hz1_eq ▸ hz₁_int)
        obtain ⟨hnd2, hnb2⟩ := hz_nondeg m₂ v₂ t₂ (hz2_eq ▸ hz₂_int)
        have hcp1 : canon (realMap pΔ z₁) = ⟨m₁, ⟨pΔ.app _ v₁.val, hnd1⟩, t₁⟩ := by
          rw [hz1_eq]; exact canon_ofCanon ⟨m₁, ⟨pΔ.app _ v₁.val, hnd1⟩, t₁⟩
        have hcp2 : canon (realMap pΔ z₂) = ⟨m₂, ⟨pΔ.app _ v₂.val, hnd2⟩, t₂⟩ := by
          rw [hz2_eq]; exact canon_ofCanon ⟨m₂, ⟨pΔ.app _ v₂.val, hnd2⟩, t₂⟩
        have hcanon_eq := hcp1.symm.trans ((congrArg canon hEq).trans hcp2)
        have hm : m₁ = m₂ := congrArg Sigma.fst hcanon_eq
        subst hm
        have hp := eq_of_heq (Sigma.mk.inj_iff.mp hcanon_eq).2
        have hpv : pΔ.app _ v₁.val = pΔ.app _ v₂.val := congrArg (fun p => p.1.val) hp
        have ht_eq : t₁ = t₂ := congrArg Prod.snd hp
        have hqv : qΔ.app _ v₁.val = qΔ.app _ v₂.val := by
          apply hσ_inj_off_bd m₁ _ _ hnb1
          have h1 := ConcreteCategory.congr_hom
            (congrArg (fun g : MΔ ⟶ B => g.app (Opposite.op ⦋m₁⦌)) (Limits.pullback.condition (f := q) (g := σ))) v₁.val
          have h2 := ConcreteCategory.congr_hom
            (congrArg (fun g : MΔ ⟶ B => g.app (Opposite.op ⦋m₁⦌)) (Limits.pullback.condition (f := q) (g := σ))) v₂.val
          change q.app _ (pΔ.app _ v₁.val) = σ.app _ (qΔ.app _ v₁.val) at h1
          change q.app _ (pΔ.app _ v₂.val) = σ.app _ (qΔ.app _ v₂.val) at h2
          rw [← h1, ← h2, hpv]
        have hv_eq : v₁ = v₂ := Subtype.ext (pullback_simplex_ext q σ hpv hqv)
        change canon z₁ = canon z₂
        rw [hc1, hc2, hv_eq, ht_eq]
      obtain ⟨F, eΔ_sset, heΔ_fst⟩ := hq k σ
      let eΔ : Real MΔ ≃ₜ Delta k × Real F :=
        (realHomeoOfIso eΔ_sset).trans
          ((realProdHomeo Δ[k] F).trans
            (Homeomorph.prodCongr (realDeltaHomeo k) (Homeomorph.refl _)))
      have heΔ_fst_eq : ∀ z : Real MΔ, (eΔ z).1 = realDeltaHomeo k (realMap qΔ z) := fun z => by
        change realDeltaHomeo k (realMap Limits.prod.fst (realMap eΔ_sset.hom z)) = _
        rw [← realMap_comp, heΔ_fst]
      let cell : CellAttach M B q k :=
        { A := A
          σ := σ
          φ := φ
          hφ_comm := hφ_comm
          hT2A := hT2A
          hLocA := hLocA
          hπB_quot := hπB_quot
          hσTop_bound := hσTop_bound
          hσTop_mem_A_iff := hσTop_mem_A_iff
          hσTop_inj_int := hσTop_inj_int
          hπM_quot := hπM_quot
          hpΔ_comm := hpΔ_comm
          hpΔ_mem_MA_iff := hpΔ_mem_MA_iff
          hpΔ_inj_int := hpΔ_inj_int
          F := F
          eΔ := eΔ
          heΔ_fst_eq := heΔ_fst_eq }
      exact cell_step cell

end

end OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro M B hBfin q hq b
  exact (OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3.main_inductive
    (Nat.card B.N) M B rfl q hq).2 b
