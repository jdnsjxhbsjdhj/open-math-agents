import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.Tactic.Linarith

-- Credit: @bigdegenenergy
open OMA.S_mo_106971 CategoryTheory
open scoped Topology Simplicial Classical

namespace OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2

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

abbrev IntDelta (k : ℕ) := {t : Delta k // ∀ i : Fin (k + 1), 0 < t.val i}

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

lemma map_intDelta_of_epi {m k : ℕ} (f : ⦋m⦌ ⟶ ⦋k⦌) [Epi f] (t : IntDelta m) :
    ∀ j : Fin (k + 1), 0 < (stdSimplex.map f.toOrderHom t.val).val j := by
  intro j
  have hsurj : Function.Surjective f.toOrderHom := SimplexCategory.epi_iff_surjective.mp inferInstance
  obtain ⟨i, hi⟩ := hsurj j
  exact (map_pos_iff f.toOrderHom t.val j).mpr ⟨i, hi, t.property i⟩

/-- Support set of a point in `Delta k`. -/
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

/-- Canonical support factorization of `t : Delta k`. -/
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

/-- Two monotone injections into `Fin (k + 1)` with the same range have equal domain and are equal. -/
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
  apply SimplexCategory.Hom.ext
  ext i
  exact congrArg Fin.val (congrFun hfun i)

/-- Canonical non-degenerate representative of a point in `Real S`. -/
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
  have hspec' : IsCanonRep ⟨c.1, c.2.1.val, c.2.2⟩ z' := ⟨p, ι, hι, t', σ, hσ, ht, hu', hs⟩
  exact canonCell_eq_of_isCanonRep hspec'

/-- Every subcomplex inclusion induces a closed embedding on geometric realizations. -/
theorem realMap_subcomplex_isClosedEmbedding {S : SSet.{0}} (A : S.Subcomplex) :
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
    have hp : ((⟨p₁.1.val.val, (A.mem_nonDegenerate_iff _).mp p₁.1.property⟩ : S.nonDegenerate m₁), p₁.2) =
        ((⟨p₂.1.val.val, (A.mem_nonDegenerate_iff _).mp p₂.1.property⟩ : S.nonDegenerate m₁), p₂.2) :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hv : p₁.1 = p₂.1 := Subtype.ext (Subtype.ext (congrArg (fun q : S.nonDegenerate m₁ × IntDelta m₁ => q.1.val) hp))
    have ht : p₁.2 = p₂.2 := congrArg (fun q : S.nonDegenerate m₁ × IntDelta m₁ => q.2) hp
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

/-- Every geometric realization `Real S` is T1 (all singletons are closed). -/
instance t1Space_real (S : SSet.{0}) : T1Space (Real S) := by
  refine ⟨fun x => ?_⟩
  rw [isClosed_coinduced, isClosed_sigma_iff]
  intro k
  rw [isClosed_sigma_iff]
  intro u
  change IsClosed ((fun t : Delta k => Quot.mk (SSetRel S) ⟨k, u, t⟩) ⁻¹' {x})
  rcases hcx : canon x with ⟨m, v, s⟩
  have hx_eq : x = ofCanon ⟨m, v, s⟩ := by rw [← hcx, ofCanon_canon]
  let idxType := {p : (J : Finset (Fin (k + 1))) ×' (hJ : J.Nonempty) ×' (⦋J.card - 1⦌ ⟶ ⦋m⦌) //
    S.map (faceInclusion p.1 p.2.1).op u = S.map p.2.2.op v.val}
  haveI : Finite idxType := by
    haveI : ∀ J : Finset (Fin (k + 1)), Finite (⦋J.card - 1⦌ ⟶ ⦋m⦌) := fun J =>
      Finite.of_injective (fun f : ⦋J.card - 1⦌ ⟶ ⦋m⦌ => (f.toOrderHom : Fin (J.card - 1 + 1) → Fin (m + 1)))
        (fun f₁ f₂ h => by apply SimplexCategory.Hom.ext; ext i; exact congrArg Fin.val (congrFun h i))
    infer_instance
  have hpre : (fun t : Delta k => Quot.mk (SSetRel S) ⟨k, u, t⟩) ⁻¹' {x} =
      ⋃ p : idxType,
        (stdSimplex.map (faceInclusion p.val.1 p.val.2.1).toOrderHom) ''
          Set.ofPred (fun t' : Delta (p.val.1.card - 1) => stdSimplex.map p.val.2.2.toOrderHom t' = s.val) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · intro ht
      let J := suppFinset t
      have hJ : J.Nonempty := suppFinset_nonempty t
      let ι := faceInclusion J hJ
      let t' := suppPt t
      obtain ⟨m', σ, hσ, v', hv'⟩ := S.exists_nonDegenerate (S.map ι.op u)
      let zt : CanonPt S := ⟨m', v', ⟨stdSimplex.map σ.toOrderHom t'.val, @map_intDelta_of_epi _ _ σ hσ t'⟩⟩
      have hc : canon (Quot.mk (SSetRel S) ⟨k, u, t⟩) = zt :=
        canonCell_eq_of_isCanonRep ⟨J.card - 1, ι, faceInclusion_mono J hJ, t', σ, hσ,
          map_suppMap_suppPt t, hv', rfl⟩
      have heq : zt = ⟨m, v, s⟩ := by
        rw [← hc, ← hcx]; exact congrArg canon ht
      have hm : m' = m := congrArg Sigma.fst heq
      subst hm
      have hp := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hv_eq : v' = v := congrArg Prod.fst hp
      have hs_eq : stdSimplex.map σ.toOrderHom t'.val = s.val := congrArg (fun q => q.2.val) hp
      subst hv_eq
      exact ⟨⟨⟨J, hJ, σ⟩, hv'⟩, t'.val, hs_eq, map_suppMap_suppPt t⟩
    · rintro ⟨⟨⟨J, hJ, σ⟩, huv⟩, t', ht', rfl⟩
      rw [hx_eq]
      have s1 : Quot.mk (SSetRel S) ⟨J.card - 1, S.map (faceInclusion J hJ).op u, t'⟩ =
          Quot.mk (SSetRel S) ⟨k, u, stdSimplex.map (faceInclusion J hJ).toOrderHom t'⟩ :=
        Quot.sound ⟨J.card - 1, k, faceInclusion J hJ, u, t', rfl, rfl⟩
      have s2 : Quot.mk (SSetRel S) ⟨J.card - 1, S.map σ.op v.val, t'⟩ =
          Quot.mk (SSetRel S) ⟨m, v.val, stdSimplex.map σ.toOrderHom t'⟩ :=
        Quot.sound ⟨J.card - 1, m, σ, v.val, t', rfl, rfl⟩
      rw [← s1, huv, s2, ht']; rfl
  rw [hpre]
  refine isClosed_iUnion_of_finite fun p => ?_
  have hcl : IsClosed (Set.ofPred (fun t' : Delta (p.val.1.card - 1) => stdSimplex.map p.val.2.2.toOrderHom t' = s.val)) :=
    isClosed_eq (stdSimplex.continuous_map _) continuous_const
  exact (hcl.isCompact.image (stdSimplex.continuous_map _)).isClosed

lemma finite_ofSimplex {B : SSet.{0}} {d : ℕ} (u : B _⦋d⦌) :
    (SSet.Subcomplex.ofSimplex u).toSSet.Finite := by
  let f : Δ[d] ⟶ B := (@SSet.yonedaEquiv B ⦋d⦌).symm u
  have hEq : SSet.Subcomplex.ofSimplex u = SSet.Subcomplex.range f := by
    ext ⟨⟨m⟩⟩ y
    simp only [SSet.Subcomplex.ofSimplex, Subfunctor.ofSection_obj, Subfunctor.range_obj,
      Set.mem_setOf_eq, Set.mem_range, f]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨SSet.stdSimplex.objEquiv.symm g.unop, ?_⟩
      exact (SSet.stdSimplex.map_objEquiv_op_apply u _).symm.trans (by simp)
    · rintro ⟨w, rfl⟩
      refine ⟨(SSet.stdSimplex.objEquiv w).op, ?_⟩
      exact (SSet.stdSimplex.map_objEquiv_op_apply u w)
  rw [hEq]
  exact SSet.finite_range f

/-- Every compact subset of `Real B` is contained in the realization of a finite subcomplex. -/
theorem compact_subset_finite_subcomplex (B : SSet.{0}) (K : Set (Real B)) (hK : IsCompact K) :
    ∃ A : B.Subcomplex, A.toSSet.Finite ∧ K ⊆ Set.range (realMap A.ι) := by
  let cellOf : Real B → B.N := fun x => SSet.N.mk (canon x).2.1.val (canon x).2.1.property
  have hfin : (cellOf '' K).Finite := by
    by_contra hinf
    have hinf' : (cellOf '' K).Infinite := hinf
    let c : ℕ ↪ B.N := hinf'.natEmbedding.trans (Function.Embedding.subtype _)
    have hc_mem : ∀ r : ℕ, c r ∈ cellOf '' K := fun r => (Set.Infinite.natEmbedding (cellOf '' K) hinf' r).property
    choose x hxK hxc using hc_mem
    have hclosed_sub : ∀ E : Set (Real B), E ⊆ Set.range x → IsClosed E := by
      intro E hE
      rw [isClosed_coinduced, isClosed_sigma_iff]
      intro k
      rw [isClosed_sigma_iff]
      intro u
      change IsClosed ((fun t : Delta k => Quot.mk (SSetRel B) ⟨k, u, t⟩) ⁻¹' E)
      let cellOfFace (J : {J : Finset (Fin (k + 1)) // J.Nonempty}) : B.N :=
        let h := B.exists_nonDegenerate (B.map (faceInclusion J.val J.property).op u)
        SSet.N.mk h.choose_spec.choose_spec.choose_spec.choose.val
          h.choose_spec.choose_spec.choose_spec.choose.property
      have hcell_hit : ∀ t : Delta k, cellOf (Quot.mk (SSetRel B) ⟨k, u, t⟩) ∈ Set.range cellOfFace := by
        intro t
        let J : {J : Finset (Fin (k + 1)) // J.Nonempty} := ⟨suppFinset t, suppFinset_nonempty t⟩
        refine ⟨J, ?_⟩
        -- Both sides are the nonDegenerate quotient of B.map (faceInclusion J).op u
        have hspecJ := B.exists_nonDegenerate (B.map (faceInclusion J.val J.property).op u)
        obtain ⟨m, σ, hσ, v, hv⟩ : ∃ (m : ℕ) (σ : ⦋J.val.card - 1⦌ ⟶ ⦋m⦌) (_ : Epi σ) (v : B.nonDegenerate m),
            B.map (faceInclusion J.val J.property).op u = B.map σ.op v.val ∧
            cellOfFace J = SSet.N.mk v.val v.property := by
          dsimp only [cellOfFace]
          exact ⟨hspecJ.choose, hspecJ.choose_spec.choose, hspecJ.choose_spec.choose_spec.choose,
            hspecJ.choose_spec.choose_spec.choose_spec.choose,
            hspecJ.choose_spec.choose_spec.choose_spec.choose_spec, rfl⟩
        have hc := canonCell_eq_of_isCanonRep
          (c := (⟨k, u, t⟩ : SSetCells B))
          (z := ⟨m, v, ⟨stdSimplex.map σ.toOrderHom (suppPt t).val, @map_intDelta_of_epi _ _ σ hσ (suppPt t)⟩⟩)
          ⟨J.val.card - 1, faceInclusion J.val J.property, faceInclusion_mono J.val J.property,
            suppPt t, σ, hσ, map_suppMap_suppPt t, hv.1, rfl⟩
        rw [hv.2]
        change SSet.N.mk v.val v.property = SSet.N.mk (canonCell ⟨k, u, t⟩).2.1.val (canonCell ⟨k, u, t⟩).2.1.property
        rw [hc]
      have hRfin : (Set.ofPred (fun r : ℕ => c r ∈ Set.range cellOfFace)).Finite :=
        (Set.finite_range cellOfFace).preimage c.injective.injOn
      have hpre : (fun t : Delta k => Quot.mk (SSetRel B) ⟨k, u, t⟩) ⁻¹' E =
          ⋃ r : {r : ℕ // c r ∈ Set.range cellOfFace ∧ x r ∈ E},
            (fun t : Delta k => Quot.mk (SSetRel B) ⟨k, u, t⟩) ⁻¹' {x r.val} := by
        ext t
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
        constructor
        · intro ht
          obtain ⟨r, hr⟩ := hE ht
          have hcr : c r ∈ Set.range cellOfFace := by
            rw [← hxc r, hr]; exact hcell_hit t
          exact ⟨⟨r, hcr, hr ▸ ht⟩, hr.symm⟩
        · rintro ⟨⟨r, _, hrE⟩, ht⟩
          rwa [ht]
      have : Finite {r : ℕ // c r ∈ Set.range cellOfFace ∧ x r ∈ E} :=
        (hRfin.subset fun r hr => hr.1).to_subtype
      rw [hpre]
      refine isClosed_iUnion_of_finite fun r => ?_
      have hcont : Continuous fun t : Delta k => Quot.mk (SSetRel B) ⟨k, u, t⟩ :=
        continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := u)))
      exact isClosed_singleton.preimage hcont
    let O (r : ℕ) : Set (Real B) := (Set.range x \ {x r})ᶜ
    have hO_open : ∀ r, IsOpen (O r) := fun r =>
      (hclosed_sub _ Set.sdiff_subset).isOpen_compl
    have hcov : K ⊆ ⋃ r : ℕ, O r := by
      intro y hy
      by_cases hyx : y ∈ Set.range x
      · obtain ⟨r, rfl⟩ := hyx
        exact Set.mem_iUnion.mpr ⟨r, by simp [O]⟩
      · exact Set.mem_iUnion.mpr ⟨0, by simp [O, hyx]⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hO_open hcov
    let r₀ : ℕ := s.sup id + 1
    have hr₀ : r₀ ∉ s := fun h => by
      have := Finset.le_sup (f := id) h
      dsimp at this; omega
    have hmem := hs (hxK r₀)
    simp only [Set.mem_iUnion, O, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
    obtain ⟨r, hrs, hrnot⟩ := hmem
    apply hrnot
    refine ⟨⟨r₀, rfl⟩, fun heq => ?_⟩
    have : r₀ = r := c.injective (by rw [← hxc r₀, ← hxc r, heq])
    exact hr₀ (this ▸ hrs)
  let F : Finset B.N := hfin.toFinset
  let A : B.Subcomplex := ⨆ v : F, SSet.Subcomplex.ofSimplex v.val.simplex
  have hAfin : A.toSSet.Finite := by
    rw [SSet.finite_iSup_iff]
    intro v
    exact finite_ofSimplex v.val.simplex
  refine ⟨A, hAfin, fun y hyK => ?_⟩
  have hmemF : cellOf y ∈ F := hfin.mem_toFinset.mpr ⟨y, hyK, rfl⟩
  have hvA : (canon y).2.1.val ∈ A.obj (Opposite.op ⦋(canon y).1⦌) := by
    have hle : SSet.Subcomplex.ofSimplex (cellOf y).simplex ≤ A :=
      le_iSup (fun v : F => SSet.Subcomplex.ofSimplex v.val.simplex) ⟨cellOf y, hmemF⟩
    exact hle _ (SSet.Subcomplex.mem_ofSimplex_obj _)
  refine ⟨Quot.mk (SSetRel A) ⟨(canon y).1, ⟨(canon y).2.1.val, hvA⟩, (canon y).2.2.val⟩, ?_⟩
  exact ofCanon_canon y


theorem realMap_preimage_mem_range {M B : SSet.{0}} (q : M ⟶ B) (A : B.Subcomplex) (z : Real M)
    (hz : realMap q z ∈ Set.range (realMap A.ι)) :
    z ∈ Set.range (realMap (A.preimage q).ι) := by
  obtain ⟨w, hw⟩ := hz
  rw [← ofCanon_canon z] at hw ⊢
  generalize canon z = c at hw ⊢
  rcases c with ⟨m, v, s⟩
  obtain ⟨d, σ, hσ, u, hu⟩ := B.exists_nonDegenerate (q.app _ v.val)
  let zq : CanonPt B := ⟨d, u, ⟨stdSimplex.map σ.toOrderHom s.val, @map_intDelta_of_epi _ _ σ hσ s⟩⟩
  have hcq : canon (realMap q (ofCanon ⟨m, v, s⟩)) = zq :=
    canonCell_eq_of_isCanonRep ⟨m, 𝟙 ⦋m⦌, inferInstance, s, σ, hσ,
      by simp [stdSimplex.map_id_apply], by simpa using hu, rfl⟩
  have heq := hcq.symm.trans ((congrArg canon hw.symm).trans (canon_realMap_subcomplex A w))
  have hd : d = (canon w).1 := congrArg Sigma.fst heq
  have hu_mem : u.val ∈ A.obj (Opposite.op ⦋d⦌) := by
    cases hcw : canon w with | mk d2 p2 =>
    rw [hcw] at heq hd
    subst hd
    have hp := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hueq : u.val = p2.1.val.val := congrArg (fun q => q.1.val) hp
    rw [hueq]; exact p2.1.val.property
  have hv_mem : v.val ∈ (A.preimage q).obj (Opposite.op ⦋m⦌) := by
    change q.app _ v.val ∈ A.obj _
    rw [hu]; exact A.map σ.op hu_mem
  exact ⟨Quot.mk (SSetRel (A.preimage q)) ⟨m, ⟨v.val, hv_mem⟩, s.val⟩, rfl⟩

end

end OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro S A
    exact OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2.realMap_subcomplex_isClosedEmbedding A
  · intro M B q A z hz
    exact OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2.realMap_preimage_mem_range q A z hz
  · intro B K hK
    exact OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2.compact_subset_finite_subcomplex B K hK
