import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Topology unitInterval Classical

namespace OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2

noncomputable section

abbrev Delta (k : ℕ) := stdSimplex ℝ (Fin (k + 1))

abbrev sc (k : ℕ) : SimplexCategory := SimplexCategory.mk k

abbrev SObj (S : SSet.{0}) (k : ℕ) : Type := S.obj (Opposite.op (sc k))

abbrev SSetCells (S : SSet.{0}) : Type :=
  Σ k : ℕ, Σ _ : SObj S k, Delta k

abbrev SSetRel (S : SSet.{0}) (a b : SSetCells S) : Prop :=
  ∃ (m k : ℕ) (f : sc m ⟶ sc k) (u : SObj S k) (t : Delta m),
    a = ⟨m, S.map f.op u, t⟩ ∧ b = ⟨k, u, stdSimplex.map f.toOrderHom t⟩

def ssetMapReal {A B : SSet.{0}} (φ : A ⟶ B) :
    C(Quot (SSetRel A), Quot (SSetRel B)) :=
  ⟨Quot.map (fun c => ⟨c.1, φ.app _ c.2.1, c.2.2⟩) (by
    rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
    exact ⟨m, k, f, φ.app _ u, t,
      congrArg (fun x => (⟨m, x, t⟩ : SSetCells B))
        (ConcreteCategory.congr_hom (φ.naturality f.op) u), rfl⟩),
    continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
      change Continuous fun t : Delta k => (⟨k, φ.app _ u, t⟩ : SSetCells B)
      exact continuous_sigmaMk.comp (continuous_sigmaMk (i := φ.app _ u)))⟩

lemma ssetMapReal_id (A : SSet.{0}) (z : Quot (SSetRel A)) :
    ssetMapReal (𝟙 A) z = z := by
  refine Quot.inductionOn z fun ⟨k, u, t⟩ => rfl

lemma ssetMapReal_comp {A B C : SSet.{0}} (φ : A ⟶ B) (ψ : B ⟶ C) (z : Quot (SSetRel A)) :
    ssetMapReal (φ ≫ ψ) z = ssetMapReal ψ (ssetMapReal φ z) := by
  refine Quot.inductionOn z fun ⟨k, u, t⟩ => rfl

-- Part 1: Simplicial retract for trivial Kan fibrations

lemma retract_of_trivial_kan {E M : SSet.{0}} (r : E ⟶ M)
    (hr : SSet.modelCategoryQuillen.I.rlp r) :
    ∃ ρ : E ⊗ M ⟶ E,
      lift (𝟙 E) r ≫ ρ = 𝟙 E ∧
      ρ ≫ r = snd E M := by
  let i : E ⟶ E ⊗ M := lift (𝟙 E) r
  have hi_fst : i ≫ fst E M = 𝟙 E := lift_fst (𝟙 E) r
  have hi_snd : i ≫ snd E M = r := lift_snd (𝟙 E) r
  have : Mono i := mono_of_mono_fac hi_fst
  have hr_mono : (MorphismProperty.monomorphisms SSet.{0}).rlp r := by
    rw [SSet.rlp_monomorphisms]
    exact hr
  have : HasLiftingProperty i r := hr_mono i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq (𝟙 E) i r (snd E M) := ⟨by rw [Category.id_comp, hi_snd]⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

-- Part 2: Basic stdSimplex.map and Normal Form for Quot (SSetRel S)

lemma stdSimplex_map_apply {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (s : Delta m)
    (j : Fin (k + 1)) :
    (stdSimplex.map f s).val j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), s.val i := by
  change FunOnFinite.linearMap ℝ ℝ f s.val j = _
  rw [FunOnFinite.linearMap_apply_apply]

lemma stdSimplex_map_apply_injective {m k : ℕ} {f : Fin (m + 1) → Fin (k + 1)}
    (hf : Function.Injective f) (s : Delta m) (i : Fin (m + 1)) :
    (stdSimplex.map f s).val (f i) = s.val i := by
  rw [stdSimplex_map_apply]
  have hfilt : Finset.univ.filter (fun x => f x = f i) = {i} := by
    ext x
    simp [hf.eq_iff]
  rw [hfilt, Finset.sum_singleton]

lemma stdSimplex_map_apply_not_mem_range {m k : ℕ} {f : Fin (m + 1) → Fin (k + 1)}
    (s : Delta m) {j : Fin (k + 1)} (hj : j ∉ Set.range f) :
    (stdSimplex.map f s).val j = 0 := by
  rw [stdSimplex_map_apply]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (hj ⟨i, hi⟩).elim

abbrev IntDelta (k : ℕ) : Type :=
  {t : Delta k // ∀ i : Fin (k + 1), 0 < t.val i}

lemma stdSimplex_map_pos_of_surjective {m k : ℕ} {f : Fin (m + 1) → Fin (k + 1)}
    (hf : Function.Surjective f) (s : IntDelta m) (j : Fin (k + 1)) :
    0 < (stdSimplex.map f s.val).val j := by
  rw [stdSimplex_map_apply]
  obtain ⟨i, hi⟩ := hf j
  exact Finset.sum_pos (fun x _ => s.property x) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

lemma stdSimplex_map_pos_iff {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (s : Delta m)
    (j : Fin (k + 1)) :
    0 < (stdSimplex.map f s).val j ↔ ∃ i : Fin (m + 1), f i = j ∧ 0 < s.val i := by
  rw [stdSimplex_map_apply]
  constructor
  · intro hpos
    by_contra h
    push Not at h
    have hzero : ∑ i ∈ Finset.univ.filter (fun i => f i = j), s.val i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact le_antisymm (h i hi) (s.property.1 i)
    linarith
  · rintro ⟨i, hi, hpos⟩
    have hmem : i ∈ Finset.univ.filter (fun x => f x = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    calc (0 : ℝ) < s.val i := hpos
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => f x = j), s.val x :=
          Finset.single_le_sum (fun x _ => s.property.1 x) hmem

lemma support_nonempty {k : ℕ} (t : Delta k) :
    (Finset.univ.filter (fun i : Fin (k + 1) => 0 < t.val i)).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ i : Fin (k + 1), t.val i = 0 := by
    intro i
    have hnot : i ∉ Finset.univ.filter (fun i : Fin (k + 1) => 0 < t.val i) := by
      rw [h]; exact Finset.notMem_empty i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm hnot (t.property.1 i)
  have hsum := t.property.2
  simp [hzero] at hsum

lemma support_decomp {k : ℕ} (t : Delta k) :
    ∃ (m : ℕ) (ι : sc m ⟶ sc k) (_ : Mono ι) (t' : IntDelta m),
      stdSimplex.map ι.toOrderHom t'.val = t := by
  let A : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => 0 < t.val i)
  have hne : A.Nonempty := support_nonempty t
  have hpos : 0 < A.card := hne.card_pos
  let m : ℕ := A.card - 1
  have hm : A.card = m + 1 := by omega
  let e : Fin (m + 1) ↪o Fin (k + 1) := A.orderEmbOfFin hm
  let ι : sc m ⟶ sc k := SimplexCategory.Hom.mk e.toOrderHom
  have hmono : Mono ι := by
    rw [SimplexCategory.mono_iff_injective]
    exact e.injective
  have hsum_A : ∑ i ∈ A, t.val i = 1 := by
    rw [← t.property.2]
    refine Finset.sum_subset (Finset.subset_univ A) fun i _ hi => ?_
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (t.property.1 i)
  have hsum_t' : ∑ j : Fin (m + 1), t.val (e j) = 1 := by
    rw [← hsum_A]
    refine Finset.sum_bij (fun j _ => e j) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.orderEmbOfFin_mem A hm j
    · intro a _ b _ h; exact e.injective h
    · intro i hi
      have hmem : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hi
      obtain ⟨j, rfl⟩ := hmem
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · intro _ _; rfl
  let t' : IntDelta m :=
    ⟨⟨fun j => t.val (e j), fun j => t.property.1 (e j), hsum_t'⟩, fun j => by
      have hj : e j ∈ A := Finset.orderEmbOfFin_mem A hm j
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj⟩
  refine ⟨m, ι, hmono, t', ?_⟩
  apply Subtype.ext; funext i
  change (stdSimplex.map e t'.val).val i = t.val i
  by_cases hi : i ∈ A
  · have hmem : i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨j, rfl⟩ := hmem
    exact stdSimplex_map_apply_injective e.injective t'.val j
  · have hnot : i ∉ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    rw [stdSimplex_map_apply_not_mem_range t'.val hnot]
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact (le_antisymm hi (t.property.1 i)).symm

lemma support_decomp_unique {k m₁ m₂ : ℕ} {t : Delta k}
    {ι₁ : sc m₁ ⟶ sc k} [Mono ι₁] {t₁ : IntDelta m₁}
    (h₁ : stdSimplex.map ι₁.toOrderHom t₁.val = t)
    {ι₂ : sc m₂ ⟶ sc k} [Mono ι₂] {t₂ : IntDelta m₂}
    (h₂ : stdSimplex.map ι₂.toOrderHom t₂.val = t) :
    ∃ (e : m₁ = m₂),
      (∀ j : Fin (m₁ + 1), ι₁.toOrderHom j = ι₂.toOrderHom (Fin.cast (congrArg (· + 1) e) j)) ∧
      (∀ j : Fin (m₁ + 1), t₁.val.val j = t₂.val.val (Fin.cast (congrArg (· + 1) e) j)) := by
  have hrange : ∀ {m : ℕ} (ι : sc m ⟶ sc k) (s : IntDelta m),
      stdSimplex.map ι.toOrderHom s.val = t →
      Set.range ι.toOrderHom = {i : Fin (k + 1) | 0 < t.val i} := by
    intro m ι s hs
    ext i
    simp only [Set.mem_range, ← hs, stdSimplex_map_pos_iff]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, rfl, s.property j⟩
    · rintro ⟨j, rfl, _⟩; exact ⟨j, rfl⟩
  have hr1 := hrange ι₁ t₁ h₁
  have hr2 := hrange ι₂ t₂ h₂
  have hset : Set.range ι₁.toOrderHom = Set.range ι₂.toOrderHom := hr1.trans hr2.symm
  have hinj1 : Function.Injective ι₁.toOrderHom := (SimplexCategory.mono_iff_injective).mp inferInstance
  have hinj2 : Function.Injective ι₂.toOrderHom := (SimplexCategory.mono_iff_injective).mp inferInstance
  have hcard1 : (Finset.univ.image ι₁.toOrderHom).card = m₁ + 1 := by
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_fin]
  have hcard2 : (Finset.univ.image ι₂.toOrderHom).card = m₂ + 1 := by
    rw [Finset.card_image_of_injective _ hinj2, Finset.card_fin]
  have hfset : Finset.univ.image ι₁.toOrderHom = Finset.univ.image ι₂.toOrderHom := by
    ext i
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using Set.ext_iff.mp hset i
  have hm : m₁ = m₂ := by rw [hfset] at hcard1; omega
  subst hm
  have hsm1 : StrictMono ι₁.toOrderHom := ι₁.toOrderHom.monotone.strictMono_of_injective hinj1
  have hsm2 : StrictMono ι₂.toOrderHom := ι₂.toOrderHom.monotone.strictMono_of_injective hinj2
  have heq_map : ∀ j : Fin (m₁ + 1), ι₁.toOrderHom j = ι₂.toOrderHom j := by
    have h1' : (⇑ι₁.toOrderHom : Fin (m₁ + 1) → Fin (k + 1)) =
        ⇑((Finset.univ.image ι₁.toOrderHom).orderEmbOfFin hcard1) :=
      Finset.orderEmbOfFin_unique hcard1 (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) hsm1
    have h2' : (⇑ι₂.toOrderHom : Fin (m₁ + 1) → Fin (k + 1)) =
        ⇑((Finset.univ.image ι₁.toOrderHom).orderEmbOfFin hcard1) :=
      Finset.orderEmbOfFin_unique hcard1
        (fun j => by rw [hfset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)) hsm2
    exact congrFun (h1'.trans h2'.symm)
  refine ⟨rfl, fun j => by simpa using heq_map j, fun j => ?_⟩
  have h1j := stdSimplex_map_apply_injective hinj1 t₁.val j
  have h2j := stdSimplex_map_apply_injective hinj2 t₂.val j
  rw [h₁] at h1j
  rw [h₂, ← heq_map j] at h2j
  simpa using h1j.symm.trans h2j

abbrev NormPoint (S : SSet.{0}) : Type :=
  Σ k : ℕ, Σ _ : S.nonDegenerate k, IntDelta k

lemma normPoint_eq_of_ez (S : SSet.{0}) {m p₁ p₂ : ℕ} (u' : SObj S m) (t' : IntDelta m)
    (π₁ : sc m ⟶ sc p₁) [Epi π₁] (v₁ : S.nonDegenerate p₁) (hv₁ : u' = S.map π₁.op v₁.val)
    (π₂ : sc m ⟶ sc p₂) [Epi π₂] (v₂ : S.nonDegenerate p₂) (hv₂ : u' = S.map π₂.op v₂.val) :
    (⟨p₁, v₁, ⟨stdSimplex.map π₁.toOrderHom t'.val,
      stdSimplex_map_pos_of_surjective ((SimplexCategory.epi_iff_surjective).mp inferInstance) t'⟩⟩ : NormPoint S) =
    ⟨p₂, v₂, ⟨stdSimplex.map π₂.toOrderHom t'.val,
      stdSimplex_map_pos_of_surjective ((SimplexCategory.epi_iff_surjective).mp inferInstance) t'⟩⟩ := by
  have hp : p₁ = p₂ := S.unique_nonDegenerate_dim u' π₁ v₁ hv₁ π₂ v₂ hv₂
  subst hp
  have hv : v₁ = v₂ := S.unique_nonDegenerate_simplex u' π₁ v₁ hv₁ π₂ v₂ hv₂
  have hπ : π₁ = π₂ := S.unique_nonDegenerate_map u' π₁ v₁ hv₁ π₂ v₂ hv₂
  subst hv; subst hπ
  rfl

def normCellAux (S : SSet.{0}) {m : ℕ} (u' : SObj S m) (t' : IntDelta m) : NormPoint S :=
  let hnd := S.exists_nonDegenerate u'
  let p := hnd.choose
  let π : sc m ⟶ sc p := hnd.choose_spec.choose
  let hπ : Epi π := hnd.choose_spec.choose_spec.choose
  let v : S.nonDegenerate p := hnd.choose_spec.choose_spec.choose_spec.choose
  ⟨p, v, ⟨stdSimplex.map π.toOrderHom t'.val,
    stdSimplex_map_pos_of_surjective ((SimplexCategory.epi_iff_surjective).mp hπ) t'⟩⟩

lemma normCellAux_eq (S : SSet.{0}) {m p : ℕ} (u' : SObj S m) (t' : IntDelta m)
    (π : sc m ⟶ sc p) [Epi π] (v : S.nonDegenerate p) (hv : u' = S.map π.op v.val) :
    normCellAux S u' t' = ⟨p, v, ⟨stdSimplex.map π.toOrderHom t'.val,
      stdSimplex_map_pos_of_surjective ((SimplexCategory.epi_iff_surjective).mp inferInstance) t'⟩⟩ := by
  let hnd := S.exists_nonDegenerate u'
  have : Epi hnd.choose_spec.choose := hnd.choose_spec.choose_spec.choose
  exact normPoint_eq_of_ez S u' t' hnd.choose_spec.choose hnd.choose_spec.choose_spec.choose_spec.choose
    hnd.choose_spec.choose_spec.choose_spec.choose_spec π v hv

lemma normCellAux_congr (S : SSet.{0}) {k m₁ m₂ : ℕ} (u : SObj S k) (t : Delta k)
    (ι₁ : sc m₁ ⟶ sc k) [Mono ι₁] (t₁ : IntDelta m₁) (h₁ : stdSimplex.map ι₁.toOrderHom t₁.val = t)
    (ι₂ : sc m₂ ⟶ sc k) [Mono ι₂] (t₂ : IntDelta m₂) (h₂ : stdSimplex.map ι₂.toOrderHom t₂.val = t) :
    normCellAux S (S.map ι₁.op u) t₁ = normCellAux S (S.map ι₂.op u) t₂ := by
  obtain ⟨hm, hι_eq, ht_eq⟩ := support_decomp_unique h₁ h₂
  subst hm
  have hι : ι₁ = ι₂ := by ext j; exact congrArg Fin.val (by simpa using hι_eq j)
  have ht : t₁ = t₂ := by apply Subtype.ext; apply Subtype.ext; funext j; simpa using ht_eq j
  subst hι; subst ht; rfl

def normCell (S : SSet.{0}) (c : SSetCells S) : NormPoint S :=
  let hsup := support_decomp c.2.2
  let m := hsup.choose
  let ι : sc m ⟶ sc c.1 := hsup.choose_spec.choose
  let t' : IntDelta m := hsup.choose_spec.choose_spec.choose_spec.choose
  normCellAux S (S.map ι.op c.2.1) t'

lemma normCell_eq_of_decomp (S : SSet.{0}) {k m p : ℕ} (u : SObj S k) (t : Delta k)
    (ι : sc m ⟶ sc k) [Mono ι] (t' : IntDelta m) (ht : stdSimplex.map ι.toOrderHom t'.val = t)
    (π : sc m ⟶ sc p) [Epi π] (v : S.nonDegenerate p) (hv : S.map ι.op u = S.map π.op v.val) :
    normCell S ⟨k, u, t⟩ = ⟨p, v, ⟨stdSimplex.map π.toOrderHom t'.val,
      stdSimplex_map_pos_of_surjective ((SimplexCategory.epi_iff_surjective).mp inferInstance) t'⟩⟩ := by
  let hsup := support_decomp t
  have : Mono hsup.choose_spec.choose := hsup.choose_spec.choose_spec.choose
  have hcongr := normCellAux_congr S u t hsup.choose_spec.choose
    hsup.choose_spec.choose_spec.choose_spec.choose hsup.choose_spec.choose_spec.choose_spec.choose_spec
    ι t' ht
  exact hcongr.trans (normCellAux_eq S (S.map ι.op u) t' π v hv)

lemma normCell_rel (S : SSet.{0}) {a b : SSetCells S} (h : SSetRel S a b) :
    normCell S a = normCell S b := by
  rcases h with ⟨m, k, f, u, t, rfl, rfl⟩
  obtain ⟨p, ιa, hmono_a, ta, hta⟩ := support_decomp t
  obtain ⟨q, ιb, hmono_b, tb, htb⟩ := support_decomp (stdSimplex.map f.toOrderHom t)
  have hrange_eq : Set.range (ιa ≫ f).toOrderHom = Set.range ιb.toOrderHom := by
    ext j
    have h1 : j ∈ Set.range (ιa ≫ f).toOrderHom ↔ 0 < (stdSimplex.map f.toOrderHom t).val j := by
      rw [← hta, stdSimplex.map_comp_apply, stdSimplex_map_pos_iff]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, rfl, ta.property i⟩
      · rintro ⟨i, rfl, _⟩; exact ⟨i, rfl⟩
    have h2 : j ∈ Set.range ιb.toOrderHom ↔ 0 < (stdSimplex.map f.toOrderHom t).val j := by
      rw [← htb, stdSimplex_map_pos_iff]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, rfl, tb.property i⟩
      · rintro ⟨i, rfl, _⟩; exact ⟨i, rfl⟩
    exact h1.trans h2.symm
  have hinjb : Function.Injective ιb.toOrderHom := (SimplexCategory.mono_iff_injective).mp hmono_b
  have hsmb : StrictMono ιb.toOrderHom := ιb.toOrderHom.monotone.strictMono_of_injective hinjb
  have hex : ∀ i : Fin (p + 1), ∃ j : Fin (q + 1), ιb.toOrderHom j = (ιa ≫ f).toOrderHom i := by
    intro i
    have hi : (ιa ≫ f).toOrderHom i ∈ Set.range ιb.toOrderHom := by
      rw [← hrange_eq]; exact ⟨i, rfl⟩
    exact hi
  let π1_fun : Fin (p + 1) → Fin (q + 1) := fun i => (hex i).choose
  have hπ1_spec : ∀ i, ιb.toOrderHom (π1_fun i) = (ιa ≫ f).toOrderHom i := fun i => (hex i).choose_spec
  let π1 : sc p ⟶ sc q := SimplexCategory.Hom.mk ⟨π1_fun, fun i₁ i₂ hle => by
    by_contra hlt
    push Not at hlt
    have h1 := hsmb hlt
    rw [hπ1_spec, hπ1_spec] at h1
    exact not_le_of_gt h1 ((ιa ≫ f).toOrderHom.monotone hle)⟩
  have hfac : π1 ≫ ιb = ιa ≫ f := by
    ext i
    exact congrArg Fin.val (hπ1_spec i)
  have hπ1_epi : Epi π1 := by
    rw [SimplexCategory.epi_iff_surjective]
    intro j
    have hj : ιb.toOrderHom j ∈ Set.range (ιa ≫ f).toOrderHom := by
      rw [hrange_eq]; exact ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hj
    exact ⟨i, hinjb ((hπ1_spec i).trans hi)⟩
  have htb_eq : stdSimplex.map π1.toOrderHom ta.val = tb.val := by
    apply Subtype.ext; funext j
    have h1 := stdSimplex_map_apply_injective hinjb (stdSimplex.map π1.toOrderHom ta.val) j
    have h2 := stdSimplex_map_apply_injective hinjb tb.val j
    rw [stdSimplex.map_comp_apply] at h1
    have hcomp : ιb.toOrderHom ∘ π1.toOrderHom = (ιa ≫ f).toOrderHom := funext hπ1_spec
    rw [hcomp] at h1
    have h3 : stdSimplex.map (ιa ≫ f).toOrderHom ta.val = stdSimplex.map f.toOrderHom t := by
      rw [← hta, stdSimplex.map_comp_apply]; rfl
    rw [h3] at h1
    rw [htb] at h2
    exact h1.symm.trans h2
  obtain ⟨r, π2, hπ2, v, hv⟩ := S.exists_nonDegenerate (S.map ιb.op u)
  have hv_a : S.map ιa.op (S.map f.op u) = S.map (π1 ≫ π2).op v.val := by
    rw [← comp_apply, ← Functor.map_comp, ← op_comp, ← hfac, op_comp, Functor.map_comp,
      comp_apply, hv, ← comp_apply, ← Functor.map_comp, ← op_comp]
  have hna := normCell_eq_of_decomp S (S.map f.op u) t ιa ta hta (π1 ≫ π2) v hv_a
  have hnb := normCell_eq_of_decomp S u (stdSimplex.map f.toOrderHom t) ιb tb htb π2 v hv
  rw [hna, hnb]
  congr 1; congr 1
  apply Subtype.ext
  change stdSimplex.map (π2.toOrderHom ∘ π1.toOrderHom) ta.val = stdSimplex.map π2.toOrderHom tb.val
  rw [← stdSimplex.map_comp_apply, htb_eq]

def norm (S : SSet.{0}) : Quot (SSetRel S) → NormPoint S :=
  Quot.lift (normCell S) (fun _ _ h => normCell_rel S h)

lemma mk_norm (S : SSet.{0}) (z : Quot (SSetRel S)) :
    Quot.mk (SSetRel S) ⟨(norm S z).1, (norm S z).2.1.val, (norm S z).2.2.val⟩ = z := by
  refine Quot.inductionOn z fun ⟨k, u, t⟩ => ?_
  obtain ⟨m, ι, hmono, t', ht'⟩ := support_decomp t
  obtain ⟨p, π, hπ, v, hv⟩ := S.exists_nonDegenerate (S.map ι.op u)
  have hnc := normCell_eq_of_decomp S u t ι t' ht' π v hv
  change Quot.mk (SSetRel S) ⟨(normCell S ⟨k, u, t⟩).1, (normCell S ⟨k, u, t⟩).2.1.val,
    (normCell S ⟨k, u, t⟩).2.2.val⟩ = Quot.mk (SSetRel S) ⟨k, u, t⟩
  rw [hnc]
  have h1 : Quot.mk (SSetRel S) ⟨m, S.map π.op v.val, t'.val⟩ =
      Quot.mk (SSetRel S) ⟨p, v.val, stdSimplex.map π.toOrderHom t'.val⟩ :=
    Quot.sound ⟨m, p, π, v.val, t'.val, rfl, rfl⟩
  have h2 : Quot.mk (SSetRel S) ⟨m, S.map ι.op u, t'.val⟩ =
      Quot.mk (SSetRel S) ⟨k, u, stdSimplex.map ι.toOrderHom t'.val⟩ :=
    Quot.sound ⟨m, k, ι, u, t'.val, rfl, rfl⟩
  rw [← h1, ← hv, h2, ht']

lemma norm_injective (S : SSet.{0}) : Function.Injective (norm S) := by
  intro x y h
  rw [← mk_norm S x, ← mk_norm S y, h]

lemma norm_mk_nonDegenerate (S : SSet.{0}) {k : ℕ} (u : S.nonDegenerate k) (t : IntDelta k) :
    norm S (Quot.mk (SSetRel S) ⟨k, u.val, t.val⟩) = ⟨k, u, t⟩ := by
  change normCell S ⟨k, u.val, t.val⟩ = ⟨k, u, t⟩
  have h := normCell_eq_of_decomp S u.val t.val (𝟙 (sc k)) t (by simp) (𝟙 (sc k)) u (by simp)
  rw [h]
  congr 1; congr 1
  apply Subtype.ext; simp

-- Part 3: CDF and Injectivity of prodRealMap

def cdf {k : ℕ} (s : Delta k) (i : Fin (k + 1)) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) => l ≤ i), s.val l

lemma continuous_cdf {k : ℕ} (i : Fin (k + 1)) : Continuous (fun s : Delta k => cdf s i) := by
  unfold cdf
  refine continuous_finsetSum _ fun l _ => (continuous_apply l).comp continuous_subtype_val

lemma cdf_nonneg {k : ℕ} (s : Delta k) (i : Fin (k + 1)) : 0 ≤ cdf s i :=
  Finset.sum_nonneg fun l _ => s.property.1 l

lemma cdf_le_one {k : ℕ} (s : Delta k) (i : Fin (k + 1)) : cdf s i ≤ 1 := by
  rw [← s.property.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun l _ _ => s.property.1 l)

lemma cdf_mono {k : ℕ} (s : Delta k) : Monotone (cdf s) := by
  intro a b hab
  unfold cdf
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => s.property.1 l)
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact le_trans hl hab

lemma cdf_last {k : ℕ} (s : Delta k) : cdf s (Fin.last k) = 1 := by
  unfold cdf
  have h : Finset.univ.filter (fun l : Fin (k + 1) => l ≤ Fin.last k) = Finset.univ := by
    ext l; simp [Fin.le_last]
  rw [h, s.property.2]

lemma finset_sum_lt_of_ssubset {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hsub : s₁ ⊆ s₂) (hnn : ∀ x ∈ s₂, 0 ≤ f x) {b : α} (hb2 : b ∈ s₂) (hb1 : b ∉ s₁)
    (hpos : 0 < f b) :
    ∑ x ∈ s₁, f x < ∑ x ∈ s₂, f x := by
  rw [← Finset.sum_sdiff hsub]
  have hpos_diff : 0 < ∑ x ∈ s₂ \ s₁, f x := by
    calc (0 : ℝ) < f b := hpos
      _ ≤ ∑ x ∈ s₂ \ s₁, f x :=
          Finset.single_le_sum (fun x hx => hnn x (Finset.mem_sdiff.mp hx).1)
            (Finset.mem_sdiff.mpr ⟨hb2, hb1⟩)
  linarith

lemma cdf_strictMono {k : ℕ} (w : IntDelta k) : StrictMono (cdf w.val) := by
  intro a b hab
  unfold cdf
  refine finset_sum_lt_of_ssubset ?_ (fun l _ => w.val.property.1 l)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_refl b⟩) ?_ (w.property b)
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact le_trans hl hab.le
  · simp [not_le.mpr hab]

lemma cdf_map_eq {r p : ℕ} (α : sc r ⟶ sc p) (w : Delta r) (i : Fin (p + 1)) :
    cdf (stdSimplex.map α.toOrderHom w) i =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => α.toOrderHom l ≤ i), w.val l := by
  unfold cdf
  simp_rw [stdSimplex_map_apply]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hlj⟩ => hlj ▸ hj, fun hl => ⟨α.toOrderHom l, hl, rfl⟩⟩
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hlx hly
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlx hly
    exact hxy (hlx.symm.trans hly)

lemma cdf_le_map {r p : ℕ} (α : sc r ⟶ sc p) (w : IntDelta r) (k : Fin (r + 1)) :
    cdf w.val k ≤ cdf (stdSimplex.map α.toOrderHom w.val) (α.toOrderHom k) := by
  rw [cdf_map_eq]
  unfold cdf
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => w.val.property.1 l)
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact α.toOrderHom.monotone hl

lemma cdf_map_lt_of_lt {r p : ℕ} (α : sc r ⟶ sc p) (w : IntDelta r) (k : Fin (r + 1))
    {i : Fin (p + 1)} (hi : i < α.toOrderHom k) :
    cdf (stdSimplex.map α.toOrderHom w.val) i < cdf w.val k := by
  rw [cdf_map_eq]
  unfold cdf
  refine finset_sum_lt_of_ssubset ?_ (fun l _ => w.val.property.1 l)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_refl k⟩) ?_ (w.property k)
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    by_contra hnot
    push Not at hnot
    have := α.toOrderHom.monotone hnot.le
    exact not_le_of_gt hi (le_trans this hl)
  · simp [not_le.mpr hi]

lemma cdf_range_eq {r p q : ℕ} (α : sc r ⟶ sc p) (β : sc r ⟶ sc q) (w : IntDelta r)
    (hstrict : StrictMono (fun k : Fin (r + 1) => (α.toOrderHom k, β.toOrderHom k))) :
    Set.range (cdf w.val) =
      {x : ℝ | 0 < x ∧
        (x ∈ Set.range (cdf (stdSimplex.map α.toOrderHom w.val)) ∨
         x ∈ Set.range (cdf (stdSimplex.map β.toOrderHom w.val)))} := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · unfold cdf
      exact Finset.sum_pos (fun l _ => w.property l)
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_refl k⟩⟩
    · by_cases hlast : k = Fin.last r
      · left
        refine ⟨Fin.last p, ?_⟩
        rw [cdf_last, hlast, cdf_last]
      · have hlt_last : (k : ℕ) < r := lt_of_le_of_ne (Fin.is_le k) (by
          intro heq; apply hlast; exact Fin.ext heq)
        let k' : Fin (r + 1) := ⟨k + 1, by omega⟩
        have hkk' : k < k' := by show (k : ℕ) < k + 1; omega
        have hpair := hstrict hkk'
        have hord : α.toOrderHom k < α.toOrderHom k' ∨ β.toOrderHom k < β.toOrderHom k' := by
          rcases Prod.lt_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        rcases hord with ha | hb
        · left
          refine ⟨α.toOrderHom k, ?_⟩
          rw [cdf_map_eq]
          unfold cdf
          congr 1; ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hl
            by_contra hnot
            push Not at hnot
            have hk'l : k' ≤ l := by show k + 1 ≤ (l : ℕ); exact hnot
            have := α.toOrderHom.monotone hk'l
            exact not_le_of_gt ha (le_trans this hl)
          · intro hl; exact α.toOrderHom.monotone hl
        · right
          refine ⟨β.toOrderHom k, ?_⟩
          rw [cdf_map_eq]
          unfold cdf
          congr 1; ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hl
            by_contra hnot
            push Not at hnot
            have hk'l : k' ≤ l := by show k + 1 ≤ (l : ℕ); exact hnot
            have := β.toOrderHom.monotone hk'l
            exact not_le_of_gt hb (le_trans this hl)
          · intro hl; exact β.toOrderHom.monotone hl
  · rintro ⟨hxpos, ⟨i, rfl⟩ | ⟨j, rfl⟩⟩
    · rw [cdf_map_eq] at hxpos ⊢
      have hne : (Finset.univ.filter (fun l : Fin (r + 1) => α.toOrderHom l ≤ i)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hxpos
        exact lt_irrefl 0 hxpos
      let k := (Finset.univ.filter (fun l : Fin (r + 1) => α.toOrderHom l ≤ i)).max' hne
      refine ⟨k, ?_⟩
      unfold cdf
      congr 1; ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hl
        have hkmem : k ∈ Finset.univ.filter (fun l : Fin (r + 1) => α.toOrderHom l ≤ i) :=
          Finset.max'_mem _ hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
        exact le_trans (α.toOrderHom.monotone hl) hkmem
      · intro hl
        exact Finset.le_max' _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)
    · rw [cdf_map_eq] at hxpos ⊢
      have hne : (Finset.univ.filter (fun l : Fin (r + 1) => β.toOrderHom l ≤ j)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hxpos
        exact lt_irrefl 0 hxpos
      let k := (Finset.univ.filter (fun l : Fin (r + 1) => β.toOrderHom l ≤ j)).max' hne
      refine ⟨k, ?_⟩
      unfold cdf
      congr 1; ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hl
        have hkmem : k ∈ Finset.univ.filter (fun l : Fin (r + 1) => β.toOrderHom l ≤ j) :=
          Finset.max'_mem _ hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
        exact le_trans (β.toOrderHom.monotone hl) hkmem
      · intro hl
        exact Finset.le_max' _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)

lemma eq_of_cdf_eq {r : ℕ} {w w' : Delta r} (h : cdf w = cdf w') : w = w' := by
  apply Subtype.ext; funext k
  induction k using Fin.induction with
  | zero =>
    have h0 := congrFun h 0
    unfold cdf at h0
    have hf : Finset.univ.filter (fun l : Fin (r + 1) => l ≤ (0 : Fin (r + 1))) = {0} := by
      ext l; simp
    rw [hf, Finset.sum_singleton, Finset.sum_singleton] at h0
    exact h0
  | succ k _ =>
    have hs := congrFun h k.succ
    have hc := congrFun h k.castSucc
    have hsplit : ∀ v : Delta r, cdf v k.succ = cdf v k.castSucc + v.val k.succ := by
      intro v
      unfold cdf
      have hf : Finset.univ.filter (fun l : Fin (r + 1) => l ≤ k.succ) =
          insert k.succ (Finset.univ.filter (fun l : Fin (r + 1) => l ≤ k.castSucc)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hl
          rcases eq_or_lt_of_le hl with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (Fin.le_castSucc_iff.mpr hlt)
        · rintro (rfl | hl)
          · exact le_refl _
          · exact le_trans hl (Fin.castSucc_le_succ k)
      rw [hf, Finset.sum_insert]
      · ring
      · simp [not_le.mpr (Fin.castSucc_lt_succ (i := k))]
    rw [hsplit w, hsplit w', hc] at hs
    linarith

lemma cdf_unique {r r' p q : ℕ}
    {α : sc r ⟶ sc p} {β : sc r ⟶ sc q} {w : IntDelta r}
    {α' : sc r' ⟶ sc p} {β' : sc r' ⟶ sc q} {w' : IntDelta r'}
    (hs : StrictMono (fun k : Fin (r + 1) => (α.toOrderHom k, β.toOrderHom k)))
    (hs' : StrictMono (fun k : Fin (r' + 1) => (α'.toOrderHom k, β'.toOrderHom k)))
    (h1 : stdSimplex.map α.toOrderHom w.val = stdSimplex.map α'.toOrderHom w'.val)
    (h2 : stdSimplex.map β.toOrderHom w.val = stdSimplex.map β'.toOrderHom w'.val) :
    ∃ (he : r = r'),
      (∀ k : Fin (r + 1), α.toOrderHom k = α'.toOrderHom (Fin.cast (congrArg (· + 1) he) k)) ∧
      (∀ k : Fin (r + 1), β.toOrderHom k = β'.toOrderHom (Fin.cast (congrArg (· + 1) he) k)) ∧
      (∀ k : Fin (r + 1), w.val.val k = w'.val.val (Fin.cast (congrArg (· + 1) he) k)) := by
  have hrng : Set.range (cdf w.val) = Set.range (cdf w'.val) := by
    rw [cdf_range_eq α β w hs, cdf_range_eq α' β' w' hs', h1, h2]
  have hsm := cdf_strictMono w
  have hsm' := cdf_strictMono w'
  have hfim : Finset.univ.image (cdf w.val) = Finset.univ.image (cdf w'.val) := by
    ext x
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using Set.ext_iff.mp hrng x
  have hcard : (Finset.univ.image (cdf w.val)).card = r + 1 := by
    rw [Finset.card_image_of_injective _ hsm.injective, Finset.card_fin]
  have hcard' : (Finset.univ.image (cdf w'.val)).card = r' + 1 := by
    rw [Finset.card_image_of_injective _ hsm'.injective, Finset.card_fin]
  have hr : r = r' := by rw [hfim] at hcard; omega
  subst hr
  have hcdf_eq : cdf w.val = cdf w'.val := by
    have e1 : cdf w.val = ⇑((Finset.univ.image (cdf w.val)).orderEmbOfFin hcard) :=
      Finset.orderEmbOfFin_unique hcard (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) hsm
    have e2 : cdf w'.val = ⇑((Finset.univ.image (cdf w.val)).orderEmbOfFin hcard) :=
      Finset.orderEmbOfFin_unique hcard
        (fun k => by rw [hfim]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)) hsm'
    exact e1.trans e2.symm
  have hw_eq : w.val = w'.val := eq_of_cdf_eq hcdf_eq
  have hα_eq : ∀ k, α.toOrderHom k = α'.toOrderHom k := by
    intro k
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 := cdf_map_lt_of_lt α' w' k hlt
      have hle1 := cdf_le_map α w k
      rw [h1, hcdf_eq] at hle1
      linarith
    · have hlt1 := cdf_map_lt_of_lt α w k hgt
      have hle1 := cdf_le_map α' w' k
      rw [← h1, ← hcdf_eq] at hle1
      linarith
  have hβ_eq : ∀ k, β.toOrderHom k = β'.toOrderHom k := by
    intro k
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 := cdf_map_lt_of_lt β' w' k hlt
      have hle1 := cdf_le_map β w k
      rw [h2, hcdf_eq] at hle1
      linarith
    · have hlt1 := cdf_map_lt_of_lt β w k hgt
      have hle1 := cdf_le_map β' w' k
      rw [← h2, ← hcdf_eq] at hle1
      linarith
  refine ⟨rfl, fun k => by simpa using hα_eq k, fun k => by simpa using hβ_eq k,
    fun k => by simpa using congrFun (congrArg Subtype.val hw_eq) k⟩

lemma succAbove_predAbove_eq {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    i.succ.succAbove (i.predAbove j) = if j = i.succ then i.castSucc else j := by
  have hcs : i.castSucc.val = i.val := rfl
  have hsc : i.succ.val = i.val + 1 := rfl
  by_cases hji : j = i.succ
  · rw [if_pos hji, hji]
    apply Fin.ext
    have h1 : i.predAbove i.succ = i := by
      rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := i))]
      exact Fin.pred_succ i
    rw [h1, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := i))]
  · rw [if_neg hji]
    have hne : j.val ≠ i.val + 1 := fun h => hji (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hjle : j ≤ i.castSucc := by change j.val ≤ i.val; omega
      rw [Fin.predAbove_of_le_castSucc _ _ hjle]
      have hlt2 : (j.castPred (ne_of_lt (lt_of_le_of_lt hjle (Fin.castSucc_lt_last i)))).castSucc < i.succ := by
        change j.val < i.val + 1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt2]
      exact Fin.castSucc_castPred j _
    · have hjgt : i.castSucc < j := by change i.val < j.val; omega
      rw [Fin.predAbove_of_castSucc_lt _ _ hjgt]
      have hle2 : i.succ ≤ (j.pred (Fin.ne_zero_of_lt hjgt)).castSucc := by
        change i.val + 1 ≤ j.val - 1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle2]
      exact Fin.succ_pred j _

lemma strictMono_pair_of_nonDegenerate {E M : SSet.{0}} {r p q : ℕ}
    {u : SObj E p} {v : SObj M q} {α : sc r ⟶ sc p} {β : sc r ⟶ sc q}
    (hnd : ((E.map α.op u, M.map β.op v) : SObj (E ⊗ M) r) ∈ (E ⊗ M).nonDegenerate r) :
    StrictMono (fun k : Fin (r + 1) => (α.toOrderHom k, β.toOrderHom k)) := by
  have hmono : Monotone (fun k : Fin (r + 1) => (α.toOrderHom k, β.toOrderHom k)) :=
    fun a b hab => ⟨α.toOrderHom.monotone hab, β.toOrderHom.monotone hab⟩
  refine hmono.strictMono_of_injective ?_
  have hstep_aux : ∀ a b : Fin (r + 1), a < b →
      (α.toOrderHom a, β.toOrderHom a) = (α.toOrderHom b, β.toOrderHom b) → False := by
    intro a b hlt hab
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
    have hα_ab : α.toOrderHom a = α.toOrderHom b := congrArg Prod.fst hab
    have hβ_ab : β.toOrderHom a = β.toOrderHom b := congrArg Prod.snd hab
    let i : Fin (r' + 1) := ⟨a.val, by omega⟩
    have hi_cast : i.castSucc = a := Fin.ext rfl
    have hi_succ_le : i.succ ≤ b := hlt
    have hα_eq : α.toOrderHom i.castSucc = α.toOrderHom i.succ := by
      apply le_antisymm (α.toOrderHom.monotone (Fin.castSucc_le_succ i))
      rw [hi_cast, hα_ab]
      exact α.toOrderHom.monotone hi_succ_le
    have hβ_eq : β.toOrderHom i.castSucc = β.toOrderHom i.succ := by
      apply le_antisymm (β.toOrderHom.monotone (Fin.castSucc_le_succ i))
      rw [hi_cast, hβ_ab]
      exact β.toOrderHom.monotone hi_succ_le
    have hfac_hom : ∀ {t : ℕ} (f : sc (r' + 1) ⟶ sc t),
        f.toOrderHom i.castSucc = f.toOrderHom i.succ →
        SimplexCategory.σ i ≫ (SimplexCategory.δ i.succ ≫ f) = f := by
      intro t f hf
      ext j
      apply congrArg Fin.val
      change f.toOrderHom (i.succ.succAbove (i.predAbove j)) = f.toOrderHom j
      rw [succAbove_predAbove_eq]
      split_ifs with hji
      · rw [hji, hf]
      · rfl
    have hα_fac := hfac_hom α hα_eq
    have hβ_fac := hfac_hom β hβ_eq
    have hdeg : ((E.map α.op u, M.map β.op v) : SObj (E ⊗ M) (r' + 1)) ∈ (E ⊗ M).degenerate (r' + 1) := by
      rw [← hα_fac, ← hβ_fac]
      refine ⟨r', Nat.lt_succ_self r', SimplexCategory.σ i,
        (E.map (SimplexCategory.δ i.succ ≫ α).op u, M.map (SimplexCategory.δ i.succ ≫ β).op v), ?_⟩
      apply Prod.ext
      · change E.map (SimplexCategory.σ i).op (E.map (SimplexCategory.δ i.succ ≫ α).op u) = _
        rw [← comp_apply, ← Functor.map_comp, ← op_comp]
      · change M.map (SimplexCategory.σ i).op (M.map (SimplexCategory.δ i.succ ≫ β).op v) = _
        rw [← comp_apply, ← Functor.map_comp, ← op_comp]
    exact hnd hdeg
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep_aux a b hlt hab
  · exact hstep_aux b a hgt hab.symm

def prodRealMap (E M : SSet.{0}) :
    C(Quot (SSetRel (E ⊗ M)), Quot (SSetRel E) × Quot (SSetRel M)) :=
  (ssetMapReal (fst E M)).prodMk (ssetMapReal (snd E M))

lemma prodRealMap_injective (E M : SSet.{0}) :
    Function.Injective (prodRealMap E M) := by
  intro z₁ z₂ h
  have hf1 : ssetMapReal (fst E M) z₁ = ssetMapReal (fst E M) z₂ := congrArg Prod.fst h
  have hf2 : ssetMapReal (snd E M) z₁ = ssetMapReal (snd E M) z₂ := congrArg Prod.snd h
  rw [← mk_norm (E ⊗ M) z₁, ← mk_norm (E ⊗ M) z₂] at hf1 hf2 ⊢
  rcases hc₁ : norm (E ⊗ M) z₁ with ⟨r₁, ⟨⟨u₁, v₁⟩, hnd₁⟩, w₁⟩
  rcases hc₂ : norm (E ⊗ M) z₂ with ⟨r₂, ⟨⟨u₂, v₂⟩, hnd₂⟩, w₂⟩
  rw [hc₁, hc₂] at hf1 hf2
  dsimp only at hf1 hf2 ⊢
  obtain ⟨p₁, α₁, hα₁, u₀₁, hu₁⟩ := E.exists_nonDegenerate u₁
  obtain ⟨q₁, β₁, hβ₁, v₀₁, hv₁⟩ := M.exists_nonDegenerate v₁
  obtain ⟨p₂, α₂, hα₂, u₀₂, hu₂⟩ := E.exists_nonDegenerate u₂
  obtain ⟨q₂, β₂, hβ₂, v₀₂, hv₂⟩ := M.exists_nonDegenerate v₂
  have hnf_e : ∀ {r p : ℕ} (u : SObj E r) (v : SObj M r) (w : IntDelta r)
      (α : sc r ⟶ sc p) [Epi α] (u₀ : E.nonDegenerate p),
      u = E.map α.op u₀.val →
      norm E (ssetMapReal (fst E M) (Quot.mk (SSetRel (E ⊗ M)) ⟨r, (u, v), w.val⟩)) =
        ⟨p, u₀, ⟨stdSimplex.map α.toOrderHom w.val,
          stdSimplex_map_pos_of_surjective ((SimplexCategory.epi_iff_surjective).mp inferInstance) w⟩⟩ := by
    intro r p u v w α _ u₀ hu
    have heq : ssetMapReal (fst E M) (Quot.mk (SSetRel (E ⊗ M)) ⟨r, (u, v), w.val⟩) =
        Quot.mk (SSetRel E) ⟨p, u₀.val, stdSimplex.map α.toOrderHom w.val⟩ := by
      change Quot.mk (SSetRel E) ⟨r, u, w.val⟩ = _
      rw [hu]
      exact Quot.sound ⟨r, p, α, u₀.val, w.val, rfl, rfl⟩
    rw [heq]
    exact norm_mk_nonDegenerate E u₀ ⟨stdSimplex.map α.toOrderHom w.val, _⟩
  have hnf_m : ∀ {r q : ℕ} (u : SObj E r) (v : SObj M r) (w : IntDelta r)
      (β : sc r ⟶ sc q) [Epi β] (v₀ : M.nonDegenerate q),
      v = M.map β.op v₀.val →
      norm M (ssetMapReal (snd E M) (Quot.mk (SSetRel (E ⊗ M)) ⟨r, (u, v), w.val⟩)) =
        ⟨q, v₀, ⟨stdSimplex.map β.toOrderHom w.val,
          stdSimplex_map_pos_of_surjective ((SimplexCategory.epi_iff_surjective).mp inferInstance) w⟩⟩ := by
    intro r q u v w β _ v₀ hv
    have heq : ssetMapReal (snd E M) (Quot.mk (SSetRel (E ⊗ M)) ⟨r, (u, v), w.val⟩) =
        Quot.mk (SSetRel M) ⟨q, v₀.val, stdSimplex.map β.toOrderHom w.val⟩ := by
      change Quot.mk (SSetRel M) ⟨r, v, w.val⟩ = _
      rw [hv]
      exact Quot.sound ⟨r, q, β, v₀.val, w.val, rfl, rfl⟩
    rw [heq]
    exact norm_mk_nonDegenerate M v₀ ⟨stdSimplex.map β.toOrderHom w.val, _⟩
  have he_norm := congrArg (norm E) hf1
  rw [hnf_e u₁ v₁ w₁ α₁ u₀₁ hu₁, hnf_e u₂ v₂ w₂ α₂ u₀₂ hu₂] at he_norm
  have hm_norm := congrArg (norm M) hf2
  rw [hnf_m u₁ v₁ w₁ β₁ v₀₁ hv₁, hnf_m u₂ v₂ w₂ β₂ v₀₂ hv₂] at hm_norm
  have hp : p₁ = p₂ := congrArg Sigma.fst he_norm
  subst hp
  have hq : q₁ = q₂ := congrArg Sigma.fst hm_norm
  subst hq
  have hu0 : u₀₁ = u₀₂ := by
    injection he_norm with _ h2
    exact congrArg Sigma.fst h2
  subst hu0
  have hv0 : v₀₁ = v₀₂ := by
    injection hm_norm with _ h2
    exact congrArg Sigma.fst h2
  subst hv0
  have hs_eq : stdSimplex.map α₁.toOrderHom w₁.val = stdSimplex.map α₂.toOrderHom w₂.val := by
    injection he_norm with _ h2
    injection h2 with _ h3
    exact congrArg Subtype.val h3
  have ht_eq : stdSimplex.map β₁.toOrderHom w₁.val = stdSimplex.map β₂.toOrderHom w₂.val := by
    injection hm_norm with _ h2
    injection h2 with _ h3
    exact congrArg Subtype.val h3
  subst hu₁; subst hv₁; subst hu₂; subst hv₂
  have hsm₁ := strictMono_pair_of_nonDegenerate hnd₁
  have hsm₂ := strictMono_pair_of_nonDegenerate hnd₂
  obtain ⟨hr, hα_eq, hβ_eq, hw_eq⟩ := cdf_unique hsm₁ hsm₂ hs_eq ht_eq
  subst hr
  have hα : α₁ = α₂ := by ext k; exact congrArg Fin.val (by simpa using hα_eq k)
  have hβ : β₁ = β₂ := by ext k; exact congrArg Fin.val (by simpa using hβ_eq k)
  have hw : w₁.val = w₂.val := by apply Subtype.ext; funext k; simpa using hw_eq k
  subst hα; subst hβ
  rw [hw]

-- Part 4: Continuous Shuffle Map on Delta p x Delta q

def Shuffle (p q : ℕ) : Type :=
  { d : Fin (p + q) → Bool // (Finset.univ.filter (fun r => d r = true)).card = p }

def cntBool {n : ℕ} (d : Fin n → Bool) (b : Bool) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun r : Fin n => (r : ℕ) < k ∧ d r = b)).card

lemma cntBool_zero {n : ℕ} (d : Fin n → Bool) (b : Bool) : cntBool d b 0 = 0 := by
  simp [cntBool]

lemma cntBool_mono {n : ℕ} (d : Fin n → Bool) (b : Bool) : Monotone (cntBool d b) := by
  intro a c hac
  refine Finset.card_le_card fun r hr => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact ⟨lt_of_lt_of_le hr.1 hac, hr.2⟩

lemma cntBool_add_eq {n : ℕ} (d : Fin n → Bool) {k : ℕ} (hk : k ≤ n) :
    cntBool d true k + cntBool d false k = k := by
  unfold cntBool
  have hdisj : Disjoint
      (Finset.univ.filter (fun r : Fin n => (r : ℕ) < k ∧ d r = true))
      (Finset.univ.filter (fun r : Fin n => (r : ℕ) < k ∧ d r = false)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2; cases h2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter (fun r : Fin n => (r : ℕ) < k ∧ d r = true)) ∪
      (Finset.univ.filter (fun r : Fin n => (r : ℕ) < k ∧ d r = false)) =
      Finset.univ.filter (fun r : Fin n => (r : ℕ) < k) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases d r <;> simp
  rw [hunion]
  have hcard : (Finset.univ.filter (fun r : Fin n => (r : ℕ) < k)).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun r _ => (r : ℕ)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr hr
    · intro a _ b _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, lt_of_lt_of_le hm hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw [hcard, Finset.card_range]

lemma cntBool_succ {n : ℕ} (d : Fin n → Bool) (b : Bool) (r : Fin n) :
    cntBool d b (r.val + 1) = cntBool d b r.val + if d r = b then 1 else 0 := by
  unfold cntBool
  by_cases h : d r = b
  · rw [if_pos h]
    have hset : Finset.univ.filter (fun x : Fin n => (x : ℕ) < r.val + 1 ∧ d x = b) =
        insert r (Finset.univ.filter (fun x : Fin n => (x : ℕ) < r.val ∧ d x = b)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hlt, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inr ⟨hlt', hx⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, hx⟩)
        · exact ⟨Nat.lt_succ_self _, h⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hx⟩
    rw [hset, Finset.card_insert_of_notMem]
    simp
  · rw [if_neg h, add_zero]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hlt, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact ⟨hlt', hx⟩
      · exfalso; exact h (Fin.ext heq ▸ hx)
    · intro ⟨hlt, hx⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hx⟩

lemma cntBool_true_full {p q : ℕ} (sh : Shuffle p q) : cntBool sh.val true (p + q) = p := by
  unfold cntBool
  convert sh.property using 2
  ext r; simp

lemma cntBool_false_full {p q : ℕ} (sh : Shuffle p q) : cntBool sh.val false (p + q) = q := by
  have h1 := cntBool_add_eq sh.val (le_refl (p + q))
  have h2 := cntBool_true_full sh
  omega

lemma cntBool_true_le {p q : ℕ} (sh : Shuffle p q) {k : ℕ} (hk : k ≤ p + q) :
    cntBool sh.val true k ≤ p :=
  le_trans (cntBool_mono sh.val true hk) (le_of_eq (cntBool_true_full sh))

lemma cntBool_false_le {p q : ℕ} (sh : Shuffle p q) {k : ℕ} (hk : k ≤ p + q) :
    cntBool sh.val false k ≤ q :=
  le_trans (cntBool_mono sh.val false hk) (le_of_eq (cntBool_false_full sh))

def shAlpha {p q : ℕ} (sh : Shuffle p q) : sc (p + q) ⟶ sc p :=
  SimplexCategory.Hom.mk ⟨fun k => ⟨cntBool sh.val true k.val,
    Nat.lt_succ_of_le (cntBool_true_le sh (Nat.lt_succ_iff.mp k.isLt))⟩,
    fun _ _ hab => cntBool_mono sh.val true hab⟩

def shBeta {p q : ℕ} (sh : Shuffle p q) : sc (p + q) ⟶ sc q :=
  SimplexCategory.Hom.mk ⟨fun k => ⟨cntBool sh.val false k.val,
    Nat.lt_succ_of_le (cntBool_false_le sh (Nat.lt_succ_iff.mp k.isLt))⟩,
    fun _ _ hab => cntBool_mono sh.val false hab⟩

def shCut {p q : ℕ} (sh : Shuffle p q) (s : Delta p) (t : Delta q) (k : Fin (p + q + 2)) : ℝ :=
  if hk0 : k.val = 0 then 0
  else if hkl : k.val = p + q + 1 then 1
  else
    let r : Fin (p + q) := ⟨k.val - 1, by omega⟩
    if sh.val r = true then cdf s ⟨cntBool sh.val true r.val, Nat.lt_succ_of_le (cntBool_true_le sh (by omega))⟩
    else cdf t ⟨cntBool sh.val false r.val, Nat.lt_succ_of_le (cntBool_false_le sh (by omega))⟩

lemma continuous_shCut {p q : ℕ} (sh : Shuffle p q) (k : Fin (p + q + 2)) :
    Continuous (fun z : Delta p × Delta q => shCut sh z.1 z.2 k) := by
  unfold shCut
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceDIte]; exact continuous_const
  · simp only [hk0, ↓reduceDIte]
    by_cases hkl : k.val = p + q + 1
    · simp only [hkl, ↓reduceDIte]; exact continuous_const
    · simp only [hkl, ↓reduceDIte]
      by_cases hdr : sh.val ⟨k.val - 1, by omega⟩ = true
      · simp only [hdr, ↓reduceIte]; exact (continuous_cdf _).comp continuous_fst
      · simp only [hdr]; exact (continuous_cdf _).comp continuous_snd

def shRegion {p q : ℕ} (sh : Shuffle p q) : Set (Delta p × Delta q) :=
  { z : Delta p × Delta q | ∀ k : Fin (p + q + 1), shCut sh z.1 z.2 k.castSucc ≤ shCut sh z.1 z.2 k.succ }

lemma isClosed_shRegion {p q : ℕ} (sh : Shuffle p q) : IsClosed (shRegion sh) := by
  have h : shRegion sh = ⋂ k : Fin (p + q + 1),
      { z : Delta p × Delta q | shCut sh z.1 z.2 k.castSucc ≤ shCut sh z.1 z.2 k.succ } := by
    ext z; simp [shRegion]
  rw [h]
  exact isClosed_iInter fun k => isClosed_le (continuous_shCut sh k.castSucc) (continuous_shCut sh k.succ)

def mergeState {p q : ℕ} (s : Delta p) (t : Delta q) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let ab := mergeState s t k
    if ha : ab.1 < p then
      if hb : ab.2 < q then
        if cdf s ⟨ab.1, by omega⟩ ≤ cdf t ⟨ab.2, by omega⟩ then (ab.1 + 1, ab.2)
        else (ab.1, ab.2 + 1)
      else (ab.1 + 1, ab.2)
    else (ab.1, ab.2 + 1)

lemma exists_shRegion {p q : ℕ} (s : Delta p) (t : Delta q) :
    ∃ sh : Shuffle p q, (s, t) ∈ shRegion sh := by
  let st := mergeState s t
  have hsum : ∀ k, k ≤ p + q → (st k).1 + (st k).2 = k ∧ (st k).1 ≤ p ∧ (st k).2 ≤ q := by
    intro k hk
    induction k with
    | zero => simp [st, mergeState]
    | succ k ih =>
      obtain ⟨hadd, ha, hb⟩ := ih (by omega)
      have hst_succ : st (k + 1) =
          if ha' : (st k).1 < p then
            if hb' : (st k).2 < q then
              if cdf s ⟨(st k).1, by omega⟩ ≤ cdf t ⟨(st k).2, by omega⟩ then ((st k).1 + 1, (st k).2)
              else ((st k).1, (st k).2 + 1)
            else ((st k).1 + 1, (st k).2)
          else ((st k).1, (st k).2 + 1) := rfl
      rw [hst_succ]
      split_ifs with h1 h2 h3 <;> simp <;> omega
  let d : Fin (p + q) → Bool := fun r => decide ((st (r.val + 1)).1 ≠ (st r.val).1)
  have hstep : ∀ r : Fin (p + q),
      (d r = true → (st r.val).1 < p ∧ (st (r.val + 1)).1 = (st r.val).1 + 1 ∧
        (st (r.val + 1)).2 = (st r.val).2 ∧
        ((hb : (st r.val).2 < q) →
          cdf s ⟨(st r.val).1, by have := (hsum r.val (by omega)).2.1; omega⟩ ≤
            cdf t ⟨(st r.val).2, by omega⟩)) ∧
      (d r = false → (st r.val).2 < q ∧ (st (r.val + 1)).1 = (st r.val).1 ∧
        (st (r.val + 1)).2 = (st r.val).2 + 1 ∧
        ((ha : (st r.val).1 < p) →
          cdf t ⟨(st r.val).2, by have := (hsum r.val (by omega)).2.2; omega⟩ ≤
            cdf s ⟨(st r.val).1, by omega⟩)) := by
    intro r
    obtain ⟨hadd, ha, hb⟩ := hsum r.val (by omega)
    dsimp only [d]
    have hst_succ : st (r.val + 1) =
        if ha' : (st r.val).1 < p then
          if hb' : (st r.val).2 < q then
            if cdf s ⟨(st r.val).1, by omega⟩ ≤ cdf t ⟨(st r.val).2, by omega⟩ then ((st r.val).1 + 1, (st r.val).2)
            else ((st r.val).1, (st r.val).2 + 1)
          else ((st r.val).1 + 1, (st r.val).2)
        else ((st r.val).1, (st r.val).2 + 1) := rfl
    rw [hst_succ]
    split_ifs with h1 h2 h3
    · constructor
      · intro _; exact ⟨h1, rfl, rfl, fun _ => h3⟩
      · intro hf; simp at hf
    · constructor
      · intro ht; simp at ht
      · intro _; exact ⟨h2, rfl, rfl, fun _ => le_of_not_ge h3⟩
    · constructor
      · intro _; exact ⟨h1, rfl, rfl, fun hb' => (h2 hb').elim⟩
      · intro hf; simp at hf
    · constructor
      · intro ht; simp at ht
      · intro _; refine ⟨by omega, rfl, rfl, fun ha' => (h1 ha').elim⟩
  have hcnt : ∀ k, k ≤ p + q → cntBool d true k = (st k).1 ∧ cntBool d false k = (st k).2 := by
    intro k hk
    induction k with
    | zero => simp [cntBool_zero, st, mergeState]
    | succ k ih =>
      obtain ⟨ht, hf⟩ := ih (by omega)
      let r : Fin (p + q) := ⟨k, by omega⟩
      have h1 := cntBool_succ d true r
      have h2 := cntBool_succ d false r
      have hrk : r.val = k := rfl
      cases hdr : d r
      · obtain ⟨_, hst1, hst2, _⟩ := (hstep r).2 hdr
        simp only [hdr, hrk, Bool.false_eq_true, ↓reduceIte] at h1 h2
        rw [hrk] at hst1 hst2
        exact ⟨by omega, by omega⟩
      · obtain ⟨_, hst1, hst2, _⟩ := (hstep r).1 hdr
        simp only [hdr, hrk, Bool.true_eq_false, ↓reduceIte] at h1 h2
        rw [hrk] at hst1 hst2
        exact ⟨by omega, by omega⟩
  have hsh_prop : (Finset.univ.filter (fun r => d r = true)).card = p := by
    have hfull := (hcnt (p + q) (le_refl _)).1
    have hst_full := hsum (p + q) (le_refl _)
    have heq : (Finset.univ.filter (fun r => d r = true)).card = cntBool d true (p + q) := by
      unfold cntBool; congr 1; ext r; simp
    omega
  let sh : Shuffle p q := ⟨d, hsh_prop⟩
  refine ⟨sh, fun k => ?_⟩
  have hcut_val : ∀ r : Fin (p + q),
      shCut sh s t ⟨r.val + 1, by omega⟩ =
        if d r = true then cdf s ⟨(st r.val).1, by have := (hsum r.val (by omega)).2.1; omega⟩
        else cdf t ⟨(st r.val).2, by have := (hsum r.val (by omega)).2.2; omega⟩ := by
    intro r
    unfold shCut
    have h0 : ¬ (r.val + 1 = 0) := by omega
    have hl : ¬ (r.val + 1 = p + q + 1) := by have := r.isLt; omega
    rw [dif_neg h0, dif_neg hl]
    have hcnt_r := hcnt r.val (by omega)
    have hr_eq : (⟨r.val + 1 - 1, by have := r.isLt; omega⟩ : Fin (p + q)) = r := Fin.ext (by simp)
    simp only [hr_eq]
    split_ifs with hdr
    · congr 1; exact Fin.ext hcnt_r.1
    · congr 1; exact Fin.ext hcnt_r.2
  by_cases hk0 : k.val = 0
  · have hleft : shCut sh s t k.castSucc = 0 := by unfold shCut; rw [dif_pos (by simp [hk0])]
    rw [hleft]
    by_cases hkl : k.val + 1 = p + q + 1
    · have hright : shCut sh s t k.succ = 1 := by
        unfold shCut; rw [dif_neg (by simp), dif_pos (by simp [hkl])]
      rw [hright]; norm_num
    · have hr : k.val < p + q := by have := k.isLt; omega
      have hsucc : k.succ = ⟨k.val + 1, by omega⟩ := Fin.ext rfl
      rw [hsucc, hcut_val ⟨k.val, hr⟩]
      split_ifs <;> exact cdf_nonneg _ _
  · by_cases hkl : k.val = p + q
    · have hright : shCut sh s t k.succ = 1 := by
        unfold shCut; rw [dif_neg (by simp), dif_pos (by simp [hkl])]
      rw [hright]
      have hcast : k.castSucc = ⟨(k.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hcast, hcut_val ⟨k.val - 1, by omega⟩]
      split_ifs <;> exact cdf_le_one _ _
    · have hklt : k.val < p + q := by have := k.isLt; omega
      let r₁ : Fin (p + q) := ⟨k.val - 1, by omega⟩
      let r₂ : Fin (p + q) := ⟨k.val, hklt⟩
      have hc1 : k.castSucc = ⟨r₁.val + 1, by omega⟩ := Fin.ext (by simp [r₁]; omega)
      have hc2 : k.succ = ⟨r₂.val + 1, by omega⟩ := Fin.ext (by simp [r₂])
      rw [hc1, hc2, hcut_val r₁, hcut_val r₂]
      have hr12 : r₁.val + 1 = r₂.val := by dsimp [r₁, r₂]; omega
      cases h1 : d r₁ <;> cases h2 : d r₂
      · obtain ⟨_, _, hst2, _⟩ := (hstep r₁).2 h1
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact cdf_mono t (by show (st r₁.val).2 ≤ (st r₂.val).2; rw [← hr12, hst2]; omega)
      · obtain ⟨_, hst1, hst2, hle⟩ := (hstep r₁).2 h1
        obtain ⟨ha2, _, _, _⟩ := (hstep r₂).1 h2
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ha1 : (st r₁.val).1 < p := by rw [← hst1, hr12]; exact ha2
        have hcmp := hle ha1
        have hfin : (⟨(st r₂.val).1, by have := (hsum r₂.val (by omega)).2.1; omega⟩ : Fin (p + 1)) =
            ⟨(st r₁.val).1, by have := (hsum r₁.val (by omega)).2.1; omega⟩ := by
          apply Fin.ext; change (st r₂.val).1 = (st r₁.val).1; rw [← hr12, hst1]
        exact (le_of_eq (congrArg (cdf t) rfl)).trans (hcmp.trans (le_of_eq (congrArg (cdf s) hfin.symm)))
      · obtain ⟨_, hst1, hst2, hle⟩ := (hstep r₁).1 h1
        obtain ⟨hb2, _, _, _⟩ := (hstep r₂).2 h2
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hb1 : (st r₁.val).2 < q := by rw [← hst2, hr12]; exact hb2
        have hcmp := hle hb1
        have hfin : (⟨(st r₂.val).2, by have := (hsum r₂.val (by omega)).2.2; omega⟩ : Fin (q + 1)) =
            ⟨(st r₁.val).2, by have := (hsum r₁.val (by omega)).2.2; omega⟩ := by
          apply Fin.ext; change (st r₂.val).2 = (st r₁.val).2; rw [← hr12, hst2]
        exact (le_of_eq (congrArg (cdf s) rfl)).trans (hcmp.trans (le_of_eq (congrArg (cdf t) hfin.symm)))
      · obtain ⟨_, hst1, _, _⟩ := (hstep r₁).1 h1
        simp only [↓reduceIte]
        exact cdf_mono s (by show (st r₁.val).1 ≤ (st r₂.val).1; rw [← hr12, hst1]; omega)

lemma fin_telescoping {n : ℕ} (f : Fin (n + 2) → ℝ) (m : Fin (n + 1)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => k ≤ m), (f k.succ - f k.castSucc) =
      f m.succ - f 0 := by
  induction m using Fin.induction with
  | zero =>
    have hf : Finset.univ.filter (fun k : Fin (n + 1) => k ≤ (0 : Fin (n + 1))) = {0} := by
      ext k; simp
    rw [hf, Finset.sum_singleton]
    rfl
  | succ m ih =>
    have hf : Finset.univ.filter (fun k : Fin (n + 1) => k ≤ m.succ) =
        insert m.succ (Finset.univ.filter (fun k : Fin (n + 1) => k ≤ m.castSucc)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hk
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (Fin.le_castSucc_iff.mpr hlt)
      · rintro (rfl | hk)
        · exact le_refl _
        · exact le_trans hk (Fin.castSucc_le_succ m)
    rw [hf, Finset.sum_insert (by simp [not_le.mpr (Fin.castSucc_lt_succ (i := m))]), ih]
    have heq : m.castSucc.succ = m.succ.castSucc := Fin.ext rfl
    rw [heq]; ring

def shWeight {p q : ℕ} (sh : Shuffle p q) (z : shRegion sh) : Delta (p + q) :=
  ⟨fun k => shCut sh z.val.1 z.val.2 k.succ - shCut sh z.val.1 z.val.2 k.castSucc,
    fun k => sub_nonneg.mpr (z.property k), by
      have htel := fin_telescoping (shCut sh z.val.1 z.val.2) (Fin.last (p + q))
      have hfilt : Finset.univ.filter (fun k : Fin (p + q + 1) => k ≤ Fin.last (p + q)) = Finset.univ := by
        ext k; simp [Fin.le_last]
      rw [hfilt] at htel
      rw [htel]
      have h0 : shCut sh z.val.1 z.val.2 0 = 0 := by unfold shCut; simp
      have h1 : shCut sh z.val.1 z.val.2 (Fin.last (p + q)).succ = 1 := by
        unfold shCut; rw [dif_neg (by simp), dif_pos (by simp)]
      rw [h0, h1, sub_zero]⟩

lemma continuous_shWeight {p q : ℕ} (sh : Shuffle p q) :
    Continuous (shWeight sh) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  exact ((continuous_shCut sh k.succ).comp continuous_subtype_val).sub
    ((continuous_shCut sh k.castSucc).comp continuous_subtype_val)

lemma shWeight_map_alpha {p q : ℕ} (sh : Shuffle p q) (z : shRegion sh) :
    stdSimplex.map (shAlpha sh).toOrderHom (shWeight sh z) = z.val.1 := by
  apply eq_of_cdf_eq
  funext i
  by_cases hi : i = Fin.last p
  · rw [hi, cdf_last, cdf_last]
  · have hilt : i.val < p := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
    rw [cdf_map_eq]
    have hne : (Finset.univ.filter (fun k : Fin (p + q + 1) => cntBool sh.val true k.val ≤ i.val)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [cntBool_zero]⟩⟩
    let m : Fin (p + q + 1) :=
      (Finset.univ.filter (fun k : Fin (p + q + 1) => cntBool sh.val true k.val ≤ i.val)).max' hne
    have hm_mem : cntBool sh.val true m.val ≤ i.val := by
      have h := Finset.max'_mem _ hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    have hm_lt : m.val < p + q := by
      by_contra hge
      have hmeq : m.val = p + q := by have := m.isLt; omega
      rw [hmeq, cntBool_true_full sh] at hm_mem
      omega
    let r : Fin (p + q) := ⟨m.val, hm_lt⟩
    have hm_succ : ¬ (cntBool sh.val true (m.val + 1) ≤ i.val) := by
      intro hle
      let m1 : Fin (p + q + 1) := ⟨m.val + 1, by omega⟩
      have hle' : m1 ≤ m :=
        Finset.le_max' _ m1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have : m.val + 1 ≤ m.val := hle'
      omega
    have hdr : sh.val r = true := by
      by_contra hnot
      have hsucc := cntBool_succ sh.val true r
      have hrm : r.val = m.val := rfl
      rw [if_neg hnot, add_zero, hrm] at hsucc
      exact hm_succ (hsucc ▸ hm_mem)
    have hcnt_eq : cntBool sh.val true r.val = i.val := by
      have hsucc := cntBool_succ sh.val true r
      have hrm : r.val = m.val := rfl
      rw [if_pos hdr, hrm] at hsucc
      rw [hrm]
      omega
    have hfilt_eq : Finset.univ.filter (fun l : Fin (p + q + 1) => (shAlpha sh).toOrderHom l ≤ i) =
        Finset.univ.filter (fun l : Fin (p + q + 1) => l ≤ m) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hl
        have hl' : cntBool sh.val true l.val ≤ i.val := hl
        exact Finset.le_max' _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl'⟩)
      · intro hl
        show cntBool sh.val true l.val ≤ i.val
        exact le_trans (cntBool_mono sh.val true hl) hm_mem
    rw [hfilt_eq]
    have htel := fin_telescoping (shCut sh z.val.1 z.val.2) m
    change ∑ k ∈ Finset.univ.filter (fun l : Fin (p + q + 1) => l ≤ m),
        (shCut sh z.val.1 z.val.2 k.succ - shCut sh z.val.1 z.val.2 k.castSucc) = _
    rw [htel]
    have h0 : shCut sh z.val.1 z.val.2 0 = 0 := by unfold shCut; simp
    rw [h0, sub_zero]
    unfold shCut
    have hne0 : ¬ (m.succ.val = 0) := by simp
    have hnel : ¬ (m.succ.val = p + q + 1) := by simp; omega
    rw [dif_neg hne0, dif_neg hnel]
    have hr_eq : (⟨m.succ.val - 1, by omega⟩ : Fin (p + q)) = r := Fin.ext (by simp [r])
    simp only [hr_eq, hdr, ↓reduceIte]
    congr 1; exact Fin.ext hcnt_eq

lemma shWeight_map_beta {p q : ℕ} (sh : Shuffle p q) (z : shRegion sh) :
    stdSimplex.map (shBeta sh).toOrderHom (shWeight sh z) = z.val.2 := by
  apply eq_of_cdf_eq
  funext j
  by_cases hj : j = Fin.last q
  · rw [hj, cdf_last, cdf_last]
  · have hjlt : j.val < q := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))
    rw [cdf_map_eq]
    have hne : (Finset.univ.filter (fun k : Fin (p + q + 1) => cntBool sh.val false k.val ≤ j.val)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [cntBool_zero]⟩⟩
    let m : Fin (p + q + 1) :=
      (Finset.univ.filter (fun k : Fin (p + q + 1) => cntBool sh.val false k.val ≤ j.val)).max' hne
    have hm_mem : cntBool sh.val false m.val ≤ j.val := by
      have h := Finset.max'_mem _ hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    have hm_lt : m.val < p + q := by
      by_contra hge
      have hmeq : m.val = p + q := by have := m.isLt; omega
      rw [hmeq, cntBool_false_full sh] at hm_mem
      omega
    let r : Fin (p + q) := ⟨m.val, hm_lt⟩
    have hm_succ : ¬ (cntBool sh.val false (m.val + 1) ≤ j.val) := by
      intro hle
      let m1 : Fin (p + q + 1) := ⟨m.val + 1, by omega⟩
      have hle' : m1 ≤ m :=
        Finset.le_max' _ m1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have : m.val + 1 ≤ m.val := hle'
      omega
    have hdr : sh.val r = false := by
      by_contra hnot
      have hsucc := cntBool_succ sh.val false r
      have hrm : r.val = m.val := rfl
      rw [if_neg hnot, add_zero, hrm] at hsucc
      exact hm_succ (hsucc ▸ hm_mem)
    have hcnt_eq : cntBool sh.val false r.val = j.val := by
      have hsucc := cntBool_succ sh.val false r
      have hrm : r.val = m.val := rfl
      rw [if_pos hdr, hrm] at hsucc
      rw [hrm]
      omega
    have hfilt_eq : Finset.univ.filter (fun l : Fin (p + q + 1) => (shBeta sh).toOrderHom l ≤ j) =
        Finset.univ.filter (fun l : Fin (p + q + 1) => l ≤ m) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hl
        have hl' : cntBool sh.val false l.val ≤ j.val := hl
        exact Finset.le_max' _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl'⟩)
      · intro hl
        show cntBool sh.val false l.val ≤ j.val
        exact le_trans (cntBool_mono sh.val false hl) hm_mem
    rw [hfilt_eq]
    have htel := fin_telescoping (shCut sh z.val.1 z.val.2) m
    change ∑ k ∈ Finset.univ.filter (fun l : Fin (p + q + 1) => l ≤ m),
        (shCut sh z.val.1 z.val.2 k.succ - shCut sh z.val.1 z.val.2 k.castSucc) = _
    rw [htel]
    have h0 : shCut sh z.val.1 z.val.2 0 = 0 := by unfold shCut; simp
    rw [h0, sub_zero]
    unfold shCut
    have hne0 : ¬ (m.succ.val = 0) := by simp
    have hnel : ¬ (m.succ.val = p + q + 1) := by simp; omega
    rw [dif_neg hne0, dif_neg hnel]
    have hr_eq : (⟨m.succ.val - 1, by omega⟩ : Fin (p + q)) = r := Fin.ext (by simp [r])
    simp only [hr_eq, hdr, Bool.false_eq_true, ↓reduceIte]
    congr 1; exact Fin.ext hcnt_eq

def shPiece {E M : SSet.{0}} {p q : ℕ} (u : SObj E p) (v : SObj M q) (sh : Shuffle p q) :
    C(shRegion sh, Quot (SSetRel (E ⊗ M))) :=
  ⟨fun z => Quot.mk (SSetRel (E ⊗ M))
      ⟨p + q, (E.map (shAlpha sh).op u, M.map (shBeta sh).op v), shWeight sh z⟩, by
    let uv : SObj (E ⊗ M) (p + q) := (E.map (shAlpha sh).op u, M.map (shBeta sh).op v)
    have h1 : Continuous (fun t : Delta (p + q) => (⟨p + q, uv, t⟩ : SSetCells (E ⊗ M))) :=
      continuous_sigmaMk.comp (continuous_sigmaMk (i := uv))
    exact continuous_quot_mk.comp (h1.comp (continuous_shWeight sh))⟩

lemma prodRealMap_shPiece {E M : SSet.{0}} {p q : ℕ} (u : SObj E p) (v : SObj M q)
    (sh : Shuffle p q) (z : shRegion sh) :
    prodRealMap E M (shPiece u v sh z) =
      (Quot.mk (SSetRel E) ⟨p, u, z.val.1⟩, Quot.mk (SSetRel M) ⟨q, v, z.val.2⟩) := by
  apply Prod.ext
  · change Quot.mk (SSetRel E) ⟨p + q, E.map (shAlpha sh).op u, shWeight sh z⟩ = _
    rw [← shWeight_map_alpha sh z]
    exact Quot.sound ⟨p + q, p, shAlpha sh, u, shWeight sh z, rfl, rfl⟩
  · change Quot.mk (SSetRel M) ⟨p + q, M.map (shBeta sh).op v, shWeight sh z⟩ = _
    rw [← shWeight_map_beta sh z]
    exact Quot.sound ⟨p + q, q, shBeta sh, v, shWeight sh z, rfl, rfl⟩

def shuffleMap {E M : SSet.{0}} {p q : ℕ} (u : SObj E p) (v : SObj M q) :
    C(Delta p × Delta q, Quot (SSetRel (E ⊗ M))) := by
  let f : Delta p × Delta q → Quot (SSetRel (E ⊗ M)) := fun z =>
    let h := exists_shRegion z.1 z.2
    shPiece u v h.choose ⟨z, h.choose_spec⟩
  have hf_proj : ∀ z, prodRealMap E M (f z) =
      (Quot.mk (SSetRel E) ⟨p, u, z.1⟩, Quot.mk (SSetRel M) ⟨q, v, z.2⟩) := fun z =>
    prodRealMap_shPiece u v (exists_shRegion z.1 z.2).choose ⟨z, (exists_shRegion z.1 z.2).choose_spec⟩
  have hf_agree : ∀ (sh : Shuffle p q) (z : shRegion sh), f z.val = shPiece u v sh z := by
    intro sh z
    apply prodRealMap_injective E M
    rw [hf_proj z.val, prodRealMap_shPiece]
  have hf_cont : Continuous f := by
    rw [continuous_iff_isClosed]
    intro F hF
    have hpre : f ⁻¹' F = ⋃ sh : Shuffle p q, Subtype.val '' ((shPiece u v sh) ⁻¹' F) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists]
      constructor
      · intro hz
        obtain ⟨sh, hsh⟩ := exists_shRegion z.1 z.2
        refine ⟨sh, z, hsh, ?_, rfl⟩
        rw [← hf_agree sh ⟨z, hsh⟩]
        exact hz
      · rintro ⟨sh, w, hsh, hw, rfl⟩
        rw [hf_agree sh ⟨w, hsh⟩]
        exact hw
    rw [hpre]
    have : Finite (Shuffle p q) := Subtype.finite
    refine isClosed_iUnion_of_finite fun sh => ?_
    exact (isClosed_shRegion sh).isClosedEmbedding_subtypeVal.isClosedMap _
      (hF.preimage (shPiece u v sh).continuous)
  exact ⟨f, hf_cont⟩

lemma prodRealMap_shuffleMap {E M : SSet.{0}} {p q : ℕ} (u : SObj E p) (v : SObj M q)
    (z : Delta p × Delta q) :
    prodRealMap E M (shuffleMap u v z) =
      (Quot.mk (SSetRel E) ⟨p, u, z.1⟩, Quot.mk (SSetRel M) ⟨q, v, z.2⟩) :=
  prodRealMap_shPiece u v (exists_shRegion z.1 z.2).choose ⟨z, (exists_shRegion z.1 z.2).choose_spec⟩

-- Part 5: Compactness Coverage and T2Space for Quot (SSetRel S)

def normSimplex (S : SSet.{0}) (z : Quot (SSetRel S)) : Σ k : ℕ, S.nonDegenerate k :=
  ⟨(norm S z).1, (norm S z).2.1⟩

def facePreimage (S : SSet.{0}) (A : Set (Quot (SSetRel S))) {n : ℕ} (u₀ : SObj S n)
    (B : {B : Finset (Fin (n + 1)) // B.Nonempty}) : Set (Delta n) :=
  let m := B.val.card - 1
  have hm : B.val.card = m + 1 := by have := B.property.card_pos; omega
  let e : Fin (m + 1) ↪o Fin (n + 1) := B.val.orderEmbOfFin hm
  let ι : sc m ⟶ sc n := SimplexCategory.Hom.mk e.toOrderHom
  let hnd := S.exists_nonDegenerate (S.map ι.op u₀)
  let p := hnd.choose
  let π : sc m ⟶ sc p := hnd.choose_spec.choose
  let v : S.nonDegenerate p := hnd.choose_spec.choose_spec.choose_spec.choose
  if hx : ∃ x ∈ A, normSimplex S x = ⟨p, v⟩ then
    let x := hx.choose
    let tx := (norm S x).2.2.val
    let hp : (norm S x).1 = p := congrArg Sigma.fst hx.choose_spec.2
    {t : Delta n | (∀ j ∉ B.val, t.val j = 0) ∧
      ∀ l : Fin (p + 1),
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => π.toOrderHom j = l), t.val (e j)) =
          tx.val (Fin.cast (congrArg (· + 1) hp.symm) l)}
  else ∅

lemma isClosed_facePreimage (S : SSet.{0}) (A : Set (Quot (SSetRel S))) {n : ℕ} (u₀ : SObj S n)
    (B : {B : Finset (Fin (n + 1)) // B.Nonempty}) : IsClosed (facePreimage S A u₀ B) := by
  unfold facePreimage
  dsimp only
  split_ifs with hx
  · refine IsClosed.inter ?_ ?_
    · change IsClosed {t : Delta n | ∀ j ∉ B.val, t.val j = 0}
      have h1 : {t : Delta n | ∀ j ∉ B.val, t.val j = 0} =
          ⋂ j : Fin (n + 1), if j ∉ B.val then {t : Delta n | t.val j = 0} else Set.univ := by
        ext t; simp
      rw [h1]
      refine isClosed_iInter fun j => ?_
      by_cases hj : j ∈ B.val
      · simp only [hj, not_true_eq_false, ↓reduceIte]; exact isClosed_univ
      · simp only [hj, not_false_eq_true, ↓reduceIte]
        exact isClosed_eq ((continuous_apply j).comp (continuous_subtype_val : Continuous fun t : Delta n => t.val)) continuous_const
    · let m := B.val.card - 1
      have hm : B.val.card = m + 1 := by have := B.property.card_pos; omega
      let e : Fin (m + 1) ↪o Fin (n + 1) := B.val.orderEmbOfFin hm
      let ι : sc m ⟶ sc n := SimplexCategory.Hom.mk e.toOrderHom
      let hnd := S.exists_nonDegenerate (S.map ι.op u₀)
      let p := hnd.choose
      let π : sc m ⟶ sc p := hnd.choose_spec.choose
      let tx := (norm S hx.choose).2.2.val
      let hp : (norm S hx.choose).1 = p := congrArg Sigma.fst hx.choose_spec.2
      change IsClosed {t : Delta n | ∀ l : Fin (p + 1),
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => π.toOrderHom j = l), t.val (e j)) =
          tx.val (Fin.cast (congrArg (· + 1) hp.symm) l)}
      have h2 : {t : Delta n | ∀ l : Fin (p + 1),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => π.toOrderHom j = l), t.val (e j)) =
            tx.val (Fin.cast (congrArg (· + 1) hp.symm) l)} =
          ⋂ l : Fin (p + 1), {t : Delta n |
            (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => π.toOrderHom j = l), t.val (e j)) =
              tx.val (Fin.cast (congrArg (· + 1) hp.symm) l)} := by
        ext t; simp
      rw [h2]
      refine isClosed_iInter fun l => isClosed_eq ?_ continuous_const
      exact continuous_finsetSum _ fun j _ =>
        (continuous_apply (e j)).comp (continuous_subtype_val : Continuous fun t : Delta n => t.val)
  · exact isClosed_empty

lemma mem_facePreimage_of_mem (S : SSet.{0}) (A : Set (Quot (SSetRel S)))
    (hinj : Set.InjOn (normSimplex S) A) {n : ℕ} (u₀ : SObj S n) (t : Delta n)
    (htA : Quot.mk (SSetRel S) ⟨n, u₀, t⟩ ∈ A) :
    ∃ B : {B : Finset (Fin (n + 1)) // B.Nonempty}, t ∈ facePreimage S A u₀ B := by
  let B_fin : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => 0 < t.val i)
  let B : {B : Finset (Fin (n + 1)) // B.Nonempty} := ⟨B_fin, support_nonempty t⟩
  refine ⟨B, ?_⟩
  unfold facePreimage
  dsimp only
  set m := B.val.card - 1
  have hm : B.val.card = m + 1 := by have := B.property.card_pos; omega
  let e : Fin (m + 1) ↪o Fin (n + 1) := B.val.orderEmbOfFin hm
  let ι : sc m ⟶ sc n := SimplexCategory.Hom.mk e.toOrderHom
  have : Mono ι := by rw [SimplexCategory.mono_iff_injective]; exact e.injective
  have hsum_B : ∑ i ∈ B.val, t.val i = 1 := by
    rw [← t.property.2]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [B, B_fin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (t.property.1 i)
  have hsum_t' : ∑ j : Fin (m + 1), t.val (e j) = 1 := by
    rw [← hsum_B]
    refine Finset.sum_bij (fun j _ => e j) (fun j _ => Finset.orderEmbOfFin_mem _ hm j)
      (fun _ _ _ _ h => e.injective h) (fun i hi => by
        have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨j, rfl⟩ := hmem; exact ⟨j, Finset.mem_univ j, rfl⟩) (fun _ _ => rfl)
  let t' : IntDelta m := ⟨⟨fun j => t.val (e j), fun j => t.property.1 (e j), hsum_t'⟩,
    fun j => by
      have hj := Finset.orderEmbOfFin_mem B.val hm j
      simp only [B, B_fin, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj⟩
  have ht' : stdSimplex.map ι.toOrderHom t'.val = t := by
    apply Subtype.ext; funext i
    change (stdSimplex.map e t'.val).val i = t.val i
    by_cases hi : i ∈ B.val
    · have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
      obtain ⟨j, rfl⟩ := hmem
      exact stdSimplex_map_apply_injective e.injective t'.val j
    · have hnot : i ∉ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
      rw [stdSimplex_map_apply_not_mem_range t'.val hnot]
      simp only [B, B_fin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact (le_antisymm hi (t.property.1 i)).symm
  let hnd := S.exists_nonDegenerate (S.map ι.op u₀)
  let p := hnd.choose
  let π : sc m ⟶ sc p := hnd.choose_spec.choose
  have : Epi π := hnd.choose_spec.choose_spec.choose
  let v : S.nonDegenerate p := hnd.choose_spec.choose_spec.choose_spec.choose
  have hv : S.map ι.op u₀ = S.map π.op v.val := hnd.choose_spec.choose_spec.choose_spec.choose_spec
  have hnc : norm S (Quot.mk (SSetRel S) ⟨n, u₀, t⟩) =
      ⟨p, v, ⟨stdSimplex.map π.toOrderHom t'.val,
        stdSimplex_map_pos_of_surjective ((SimplexCategory.epi_iff_surjective (f := π)).mp inferInstance) t'⟩⟩ :=
    normCell_eq_of_decomp S u₀ t ι t' ht' π v hv
  have hx : ∃ x ∈ A, normSimplex S x = ⟨p, v⟩ :=
    ⟨Quot.mk (SSetRel S) ⟨n, u₀, t⟩, htA, by unfold normSimplex; rw [hnc]⟩
  rw [dif_pos hx]
  have hx_eq : hx.choose = Quot.mk (SSetRel S) ⟨n, u₀, t⟩ :=
    hinj hx.choose_spec.1 htA (hx.choose_spec.2.trans (by unfold normSimplex; rw [hnc]))
  refine ⟨fun j hj => ?_, fun l => ?_⟩
  · simp only [B, B_fin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact le_antisymm hj (t.property.1 j)
  · have hval : ∀ (np : NormPoint S) (hnp : np = ⟨p, v, ⟨stdSimplex.map π.toOrderHom t'.val,
        stdSimplex_map_pos_of_surjective ((SimplexCategory.epi_iff_surjective (f := π)).mp inferInstance) t'⟩⟩)
        (hp : np.1 = p),
        np.2.2.val.val (Fin.cast (congrArg (· + 1) hp.symm) l) = (stdSimplex.map π.toOrderHom t'.val).val l := by
      intro np hnp hp; subst hnp; rfl
    rw [hval (norm S hx.choose) (by rw [hx_eq, hnc]) (congrArg Sigma.fst hx.choose_spec.2)]
    exact (stdSimplex_map_apply π.toOrderHom t'.val l).symm

lemma mem_of_mem_facePreimage (S : SSet.{0}) (A : Set (Quot (SSetRel S))) {n : ℕ} (u₀ : SObj S n)
    (B : {B : Finset (Fin (n + 1)) // B.Nonempty}) (t : Delta n)
    (htB : t ∈ facePreimage S A u₀ B) :
    Quot.mk (SSetRel S) ⟨n, u₀, t⟩ ∈ A := by
  unfold facePreimage at htB
  dsimp only at htB
  split_ifs at htB with hx
  · let m := B.val.card - 1
    have hm : B.val.card = m + 1 := by have := B.property.card_pos; omega
    let e : Fin (m + 1) ↪o Fin (n + 1) := B.val.orderEmbOfFin hm
    let ι : sc m ⟶ sc n := SimplexCategory.Hom.mk e.toOrderHom
    let hnd := S.exists_nonDegenerate (S.map ι.op u₀)
    let p := hnd.choose
    let π : sc m ⟶ sc p := hnd.choose_spec.choose
    let v : S.nonDegenerate p := hnd.choose_spec.choose_spec.choose_spec.choose
    have hv : S.map ι.op u₀ = S.map π.op v.val := hnd.choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨hzero, hmap⟩ := htB
    have hsum_B : ∑ i ∈ B.val, t.val i = 1 := by
      rw [← t.property.2]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
    have hsum_t' : ∑ j : Fin (m + 1), t.val (e j) = 1 := by
      rw [← hsum_B]
      refine Finset.sum_bij (fun j _ => e j) (fun j _ => Finset.orderEmbOfFin_mem _ hm j)
        (fun _ _ _ _ h => e.injective h) (fun i hi => by
          have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
          obtain ⟨j, rfl⟩ := hmem; exact ⟨j, Finset.mem_univ j, rfl⟩) (fun _ _ => rfl)
    let t' : Delta m := ⟨fun j => t.val (e j), fun j => t.property.1 (e j), hsum_t'⟩
    have ht' : stdSimplex.map ι.toOrderHom t' = t := by
      apply Subtype.ext; funext i
      change (stdSimplex.map e t').val i = t.val i
      by_cases hi : i ∈ B.val
      · have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨j, rfl⟩ := hmem
        exact stdSimplex_map_apply_injective e.injective t' j
      · have hnot : i ∉ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
        rw [stdSimplex_map_apply_not_mem_range t' hnot]
        exact (hzero i hi).symm
    have h1 : Quot.mk (SSetRel S) ⟨n, u₀, t⟩ = Quot.mk (SSetRel S) ⟨m, S.map ι.op u₀, t'⟩ := by
      rw [← ht']
      exact (Quot.sound ⟨m, n, ι, u₀, t', rfl, rfl⟩).symm
    have h2 : Quot.mk (SSetRel S) ⟨m, S.map ι.op u₀, t'⟩ =
        Quot.mk (SSetRel S) ⟨p, v.val, stdSimplex.map π.toOrderHom t'⟩ := by
      rw [hv]
      exact Quot.sound ⟨m, p, π, v.val, t', rfl, rfl⟩
    have hcell_aux : ∀ (np : NormPoint S) (hns : (⟨np.1, np.2.1⟩ : Σ k, S.nonDegenerate k) = ⟨p, v⟩),
        (∀ l : Fin (p + 1), (stdSimplex.map π.toOrderHom t').val l =
          np.2.2.val.val (Fin.cast (congrArg (· + 1) (congrArg Sigma.fst hns).symm) l)) →
        (⟨p, v.val, stdSimplex.map π.toOrderHom t'⟩ : SSetCells S) = ⟨np.1, np.2.1.val, np.2.2.val⟩ := by
      rintro ⟨p', v', tx'⟩ hns hmap'
      dsimp only at hns hmap'
      cases hns
      congr 1; congr 1
      apply Subtype.ext; funext l
      exact hmap' l
    have h3 : Quot.mk (SSetRel S) ⟨p, v.val, stdSimplex.map π.toOrderHom t'⟩ = hx.choose := by
      rw [← mk_norm S hx.choose]
      apply congrArg (Quot.mk (SSetRel S))
      exact hcell_aux (norm S hx.choose) hx.choose_spec.2 fun l => by
        rw [stdSimplex_map_apply]; exact hmap l
    rw [h1, h2, h3]
    exact hx.choose_spec.1
  · exact False.elim htB

lemma isClosed_of_injOn_normSimplex (S : SSet.{0}) (A : Set (Quot (SSetRel S)))
    (hinj : Set.InjOn (normSimplex S) A) : IsClosed A := by
  rw [← isOpen_compl_iff]
  change IsOpen (Quot.mk (SSetRel S) ⁻¹' Aᶜ)
  rw [isOpen_sigma_iff]
  intro n
  rw [isOpen_sigma_iff]
  intro u₀
  rw [← isClosed_compl_iff]
  simp only [← Set.preimage_compl, compl_compl]
  change IsClosed {t : Delta n | Quot.mk (SSetRel S) ⟨n, u₀, t⟩ ∈ A}
  have heq : {t : Delta n | Quot.mk (SSetRel S) ⟨n, u₀, t⟩ ∈ A} =
      ⋃ B : {B : Finset (Fin (n + 1)) // B.Nonempty}, facePreimage S A u₀ B := by
    ext t
    simp only [Set.mem_iUnion]
    exact ⟨mem_facePreimage_of_mem S A hinj u₀ t,
      fun ⟨B, htB⟩ => mem_of_mem_facePreimage S A u₀ B t htB⟩
  rw [heq]
  have : Finite {B : Finset (Fin (n + 1)) // B.Nonempty} := Subtype.finite
  exact isClosed_iUnion_of_finite fun B => isClosed_facePreimage S A u₀ B

lemma compact_covered_by_finite_simplices (S : SSet.{0}) {K : Set (Quot (SSetRel S))}
    (hK : IsCompact K) :
    ∃ (A : ℕ) (k : Fin A → ℕ) (u : ∀ a : Fin A, SObj S (k a)),
      K ⊆ ⋃ a : Fin A, Set.range (fun t : Delta (k a) => Quot.mk (SSetRel S) ⟨k a, u a, t⟩) := by
  let C : Set (Σ k : ℕ, S.nonDegenerate k) := normSimplex S '' K
  have hfin : C.Finite := by
    by_contra hinf
    have hinf' : Set.Infinite C := hinf
    let seq : ℕ ↪ C := Set.Infinite.natEmbedding C hinf'
    have hmem : ∀ m : ℕ, ∃ x ∈ K, normSimplex S x = (seq m).val := fun m => (seq m).property
    let x : ℕ → Quot (SSetRel S) := fun m => (hmem m).choose
    have hxK : ∀ m, x m ∈ K := fun m => (hmem m).choose_spec.1
    have hxs : ∀ m, normSimplex S (x m) = (seq m).val := fun m => (hmem m).choose_spec.2
    let D : Set (Quot (SSetRel S)) := Set.range x
    have hD_inj : ∀ B ⊆ D, Set.InjOn (normSimplex S) B := by
      intro B hBD a ha b hb hab
      obtain ⟨m, rfl⟩ := hBD ha
      obtain ⟨n, rfl⟩ := hBD hb
      rw [hxs m, hxs n] at hab
      have hmn : m = n := seq.injective (Subtype.ext hab)
      rw [hmn]
    have hD_closed : IsClosed D := isClosed_of_injOn_normSimplex S D (hD_inj D (Set.Subset.refl D))
    have hD_compact : IsCompact D := hK.of_isClosed_subset hD_closed (by rintro _ ⟨m, rfl⟩; exact hxK m)
    let U : ℕ → Set (Quot (SSetRel S)) := fun m => (D \ {x m})ᶜ
    have hU_open : ∀ m, IsOpen (U m) := fun m =>
      (isClosed_of_injOn_normSimplex S (D \ {x m}) (hD_inj _ Set.sdiff_subset)).isOpen_compl
    have hD_cov : D ⊆ ⋃ m : ℕ, U m := by
      rintro _ ⟨m, rfl⟩
      exact Set.mem_iUnion.mpr ⟨m, fun h => h.2 rfl⟩
    obtain ⟨s, hs⟩ := hD_compact.elim_finite_subcover U hU_open hD_cov
    let N := s.sup id + 1
    have hN_not : N ∉ s := fun h => by
      have := Finset.le_sup (f := id) h
      dsimp only [id, N] at this; omega
    have hxN : x N ∈ ⋃ m ∈ s, U m := hs ⟨N, rfl⟩
    simp only [Set.mem_iUnion, U, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hxN
    obtain ⟨m, hm, hnot⟩ := hxN
    have hxm : x N = x m := by
      by_contra hne
      exact hnot ⟨⟨N, rfl⟩, hne⟩
    have hNm : N = m := seq.injective (Subtype.ext (by rw [← hxs N, ← hxs m, hxm]))
    exact hN_not (hNm ▸ hm)
  let F := hfin.toFinset
  let e : Fin F.card ≃ F := (F.equivFin).symm
  refine ⟨F.card, fun a => (e a).val.1, fun a => (e a).val.2.val, ?_⟩
  intro z hz
  have hzC : normSimplex S z ∈ F := hfin.mem_toFinset.mpr ⟨z, hz, rfl⟩
  let a : Fin F.card := e.symm ⟨normSimplex S z, hzC⟩
  refine Set.mem_iUnion.mpr ⟨a, ?_⟩
  have hea : (e a).val = normSimplex S z := congrArg Subtype.val (e.apply_symm_apply ⟨normSimplex S z, hzC⟩)
  have hex : ∀ (c : Σ k : ℕ, S.nonDegenerate k), c = normSimplex S z →
      ∃ t : Delta c.1, Quot.mk (SSetRel S) ⟨c.1, c.2.val, t⟩ = z := by
    rintro ⟨k1, v1⟩ hceq
    rw [← mk_norm S z]
    rcases hnz : norm S z with ⟨k0, v0, t0⟩
    unfold normSimplex at hceq
    rw [hnz] at hceq
    dsimp only at hceq
    cases hceq
    exact ⟨t0.val, rfl⟩
  exact hex (e a).val hea

-- Radial extension on Delta (k + 1) and T2Space (Quot (SSetRel S))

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

def BdDelta (k : ℕ) : Set (Delta k) :=
  {t : Delta k | ∃ j : Fin (k + 1), t.val j = 0}

lemma isClosed_bdDelta (k : ℕ) : IsClosed (BdDelta k) := by
  have h : BdDelta k = ⋃ j : Fin (k + 1), {t : Delta k | t.val j = 0} := by
    ext t; simp [BdDelta]
  rw [h]
  exact isClosed_iUnion_of_finite fun j =>
    isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const

lemma compact_delta (k : ℕ) : CompactSpace (Delta k) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (k + 1)))

lemma extend_simplex {k : ℕ} (g : C(BdDelta (k + 1), ℝ)) (c : IntDelta (k + 1)) (v : ℝ) :
    ∃ f : C(Delta (k + 1), ℝ),
      (∀ t (ht : t ∈ BdDelta (k + 1)), f t = g ⟨t, ht⟩) ∧ f c.val = v := by
  let lam : Delta (k + 1) → ℝ := fun t =>
    Finset.univ.inf' Finset.univ_nonempty (fun j => t.val j / c.val.val j)
  have hlam_cont : Continuous lam :=
    continuous_finset_inf' Finset.univ_nonempty fun j _ =>
      ((continuous_apply j).comp (continuous_subtype_val : Continuous fun t : Delta (k + 1) => t.val)).div_const (c.val.val j)
  have hlam_nonneg : ∀ t, 0 ≤ lam t := fun t =>
    Finset.le_inf' _ _ fun j _ => div_nonneg (t.property.1 j) (c.property j).le
  have hlam_le_div : ∀ t j, lam t ≤ t.val j / c.val.val j := fun t j =>
    Finset.inf'_le (fun i => t.val i / c.val.val i) (Finset.mem_univ j)
  have hlam_mul_le : ∀ t j, lam t * c.val.val j ≤ t.val j := fun t j =>
    (le_div_iff₀ (c.property j)).mp (hlam_le_div t j)
  have hlam_le_one : ∀ t, lam t ≤ 1 := fun t => by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hlam_mul_le t j
    rw [← Finset.mul_sum, c.val.property.2, mul_one, t.property.2] at hsum
    exact hsum
  have hlam_c : lam c.val = 1 := by
    apply le_antisymm (hlam_le_one c.val)
    exact Finset.le_inf' _ _ fun j _ => by rw [div_self (c.property j).ne']
  have hlam_lt_one : ∀ t, t ≠ c.val → lam t < 1 := by
    intro t hne
    refine lt_of_le_of_ne (hlam_le_one t) fun heq => hne ?_
    apply Subtype.ext; funext j
    have hge : ∀ i, c.val.val i ≤ t.val i := fun i => by
      have h := hlam_mul_le t i; rw [heq, one_mul] at h; exact h
    by_contra hne_j
    have hlt_j : c.val.val j < t.val j := lt_of_le_of_ne (hge j) (Ne.symm hne_j)
    have hsum_lt : ∑ i : Fin (k + 2), c.val.val i < ∑ i : Fin (k + 2), t.val i :=
      Finset.sum_lt_sum (fun i _ => hge i) ⟨j, Finset.mem_univ j, hlt_j⟩
    rw [c.val.property.2, t.property.2] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  have hlam_bd : ∀ t, t ∈ BdDelta (k + 1) → lam t = 0 := by
    rintro t ⟨j, hj⟩
    apply le_antisymm _ (hlam_nonneg t)
    have h := hlam_le_div t j
    rw [hj, zero_div] at h
    exact h
  let proj : ∀ (t : Delta (k + 1)), t ≠ c.val → BdDelta (k + 1) := fun t hne =>
    have hpos : 0 < 1 - lam t := sub_pos.mpr (hlam_lt_one t hne)
    ⟨⟨fun j => (t.val j - lam t * c.val.val j) / (1 - lam t),
      fun j => div_nonneg (sub_nonneg.mpr (hlam_mul_le t j)) hpos.le, by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
          t.property.2, c.val.property.2, mul_one, div_self hpos.ne']⟩, by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i => t.val i / c.val.val i)
      refine ⟨j, ?_⟩
      change (t.val j - lam t * c.val.val j) / (1 - lam t) = 0
      have hlam_j : lam t = t.val j / c.val.val j := hj
      rw [hlam_j, div_mul_cancel₀ _ (c.property j).ne', sub_self, zero_div]⟩
  let f : Delta (k + 1) → ℝ := fun t =>
    if h : t = c.val then v else lam t * v + (1 - lam t) * g (proj t h)
  have hf_c : f c.val = v := by simp [f]
  have hf_bd : ∀ t (ht : t ∈ BdDelta (k + 1)), f t = g ⟨t, ht⟩ := by
    intro t ht
    have hne : t ≠ c.val := by
      rintro rfl
      obtain ⟨j, hj⟩ := ht
      exact (c.property j).ne' hj
    simp only [f, hne, ↓reduceDIte]
    have hl0 := hlam_bd t ht
    rw [hl0, zero_mul, zero_add, sub_zero, one_mul]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext j
    change (t.val j - lam t * c.val.val j) / (1 - lam t) = t.val j
    rw [hl0, zero_mul, sub_zero, sub_zero, div_one]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases htc : t = c.val
    · subst htc
      have : CompactSpace (Delta (k + 1)) := compact_delta (k + 1)
      have hbd_comp : IsCompact (BdDelta (k + 1)) := (isClosed_bdDelta (k + 1)).isCompact
      have : CompactSpace (BdDelta (k + 1)) := isCompact_iff_compactSpace.mp hbd_comp
      obtain ⟨B, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : BdDelta (k + 1), abs (g s - v) ≤ B := by
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
          (g.continuous.sub continuous_const).continuousOn
        refine ⟨max M 0, le_max_right _ _, fun s => ?_⟩
        exact le_trans (by simpa [Real.norm_eq_abs] using hM s (Set.mem_univ s)) (le_max_left _ _)
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hcont_at : ContinuousAt lam c.val := hlam_cont.continuousAt
      rw [Metric.continuousAt_iff] at hcont_at
      obtain ⟨δ, hδpos, hδ⟩ := hcont_at (ε / (B + 1)) (div_pos hε (by linarith [hB.1]))
      refine ⟨δ, hδpos, fun s hs => ?_⟩
      rw [Real.dist_eq, hf_c]
      by_cases hsc : s = c.val
      · rw [hsc, hf_c, sub_self, abs_zero]; exact hε
      · simp only [f, hsc, ↓reduceDIte]
        have hcalc : lam s * v + (1 - lam s) * g (proj s hsc) - v =
            (1 - lam s) * (g (proj s hsc) - v) := by ring
        rw [hcalc, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hlam_le_one s))]
        have hdist : abs (lam s - 1) < ε / (B + 1) := by
          simpa [Real.dist_eq, hlam_c] using hδ hs
        have h1m : 1 - lam s < ε / (B + 1) := by
          rw [abs_lt] at hdist; linarith
        have hB1 : (0 : ℝ) < B + 1 := by linarith [hB.1]
        have hstep : (1 - lam s) * abs (g (proj s hsc) - v) ≤ (1 - lam s) * B :=
          mul_le_mul_of_nonneg_left (hB.2 _) (sub_nonneg.mpr (hlam_le_one s))
        have hstep2 : (1 - lam s) * B ≤ (1 - lam s) * (B + 1) := by
          nlinarith [hlam_le_one s]
        have hstep3 : (1 - lam s) * (B + 1) < ε := by
          rwa [lt_div_iff₀ hB1] at h1m
        linarith
    · let U : Set (Delta (k + 1)) := {s | s ≠ c.val}
      have hU_open : IsOpen U := isOpen_ne
      have htU : t ∈ U := htc
      let projU : U → BdDelta (k + 1) := fun s => proj s.val s.property
      have hprojU_cont : Continuous projU := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
        exact (((continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)).sub
          ((hlam_cont.comp continuous_subtype_val).mul continuous_const)).div
          (continuous_const.sub (hlam_cont.comp continuous_subtype_val))
          (fun s => (sub_pos.mpr (hlam_lt_one s.val s.property)).ne')
      have hf_on : ContinuousOn f U := by
        have hcontU : Continuous (fun s : U => lam s.val * v + (1 - lam s.val) * g (projU s)) :=
          ((hlam_cont.comp continuous_subtype_val).mul continuous_const).add
            ((continuous_const.sub (hlam_cont.comp continuous_subtype_val)).mul
              (g.continuous.comp hprojU_cont))
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcontU.congr fun s => ?_
        have hne : s.val ≠ c.val := s.property
        change lam s.val * v + (1 - lam s.val) * g (proj s.val hne) = f s.val
        simp [f, hne]
      exact hf_on.continuousAt (hU_open.mem_nhds htU)
  exact ⟨⟨f, hf_cont⟩, hf_bd, hf_c⟩

lemma extend_simplex_two {k : ℕ} (g : C(BdDelta (k + 1), ℝ))
    (c₁ c₂ : IntDelta (k + 1)) (hne : c₁ ≠ c₂) (v₁ v₂ : ℝ) :
    ∃ f : C(Delta (k + 1), ℝ),
      (∀ t (ht : t ∈ BdDelta (k + 1)), f t = g ⟨t, ht⟩) ∧ f c₁.val = v₁ ∧ f c₂.val = v₂ := by
  obtain ⟨f₀, hf₀_bd, hf₀_c1⟩ := extend_simplex g c₁ v₁
  let bump : C(Delta (k + 1), ℝ) :=
    ⟨fun t => (∏ j : Fin (k + 2), t.val j) * ‖t.val - c₁.val.val‖,
      (continuous_finsetProd _ fun j _ => (continuous_apply j).comp continuous_subtype_val).mul
        (continuous_subtype_val.sub continuous_const).norm⟩
  have hbump_bd : ∀ t, t ∈ BdDelta (k + 1) → bump t = 0 := by
    rintro t ⟨j, hj⟩
    change (∏ i : Fin (k + 2), t.val i) * _ = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul]
  have hbump_c1 : bump c₁.val = 0 := by
    change _ * ‖c₁.val.val - c₁.val.val‖ = 0
    simp
  have hbump_c2_pos : 0 < bump c₂.val := by
    change 0 < (∏ j : Fin (k + 2), c₂.val.val j) * ‖c₂.val.val - c₁.val.val‖
    refine mul_pos (Finset.prod_pos fun j _ => c₂.property j) ?_
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    exact hne (Subtype.ext (Subtype.ext heq.symm))
  let coeff : ℝ := (v₂ - f₀ c₂.val) / bump c₂.val
  let f : C(Delta (k + 1), ℝ) :=
    ⟨fun t => f₀ t + coeff * bump t, f₀.continuous.add (continuous_const.mul bump.continuous)⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro t ht; change f₀ t + coeff * bump t = g ⟨t, ht⟩
    rw [hf₀_bd t ht, hbump_bd t ht, mul_zero, add_zero]
  · change f₀ c₁.val + coeff * bump c₁.val = v₁
    rw [hf₀_c1, hbump_c1, mul_zero, add_zero]
  · change f₀ c₂.val + coeff * bump c₂.val = v₂
    dsimp only [coeff]
    rw [div_mul_cancel₀ _ hbump_c2_pos.ne']
    ring

structure SkelFunc (S : SSet.{0}) (N : ℕ) where
  fn : ∀ (k : ℕ), k ≤ N → SObj S k → C(Delta k, ℝ)
  compat : ∀ (m k : ℕ) (hm : m ≤ N) (hk : k ≤ N) (α : sc m ⟶ sc k) (u : SObj S k) (t : Delta m),
    fn m hm (S.map α.op u) t = fn k hk u (stdSimplex.map α.toOrderHom t)

lemma dropFace_exists {k : ℕ} (j : Fin (k + 2)) (t : Delta (k + 1)) (hj : t.val j = 0) :
    ∃ s : Delta k, stdSimplex.map (SimplexCategory.δ j).toOrderHom s = t := by
  have hsum : ∑ i : Fin (k + 1), t.val (j.succAbove i) = 1 := by
    have h := Fin.sum_univ_succAbove (fun x => t.val x) j
    rw [hj, zero_add, t.property.2] at h
    exact h.symm
  refine ⟨⟨fun i => t.val (j.succAbove i), fun i => t.property.1 _, hsum⟩, ?_⟩
  apply Subtype.ext; funext x
  change (stdSimplex.map j.succAbove _).val x = t.val x
  by_cases hxj : x = j
  · rw [hxj, stdSimplex_map_apply_not_mem_range]
    · exact hj.symm
    · rintro ⟨i, hi⟩
      exact Fin.succAbove_ne j i hi
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
    exact stdSimplex_map_apply_injective (f := j.succAbove) Fin.succAbove_right_injective _ i

lemma extend_skelFunc (S : SSet.{0}) {N : ℕ} (P : SkelFunc S N)
    (x y : Quot (SSetRel S)) (hxy : x ≠ y) :
    ∃ Q : SkelFunc S (N + 1),
      (∀ (k : ℕ) (hk : k ≤ N) (u : SObj S k), Q.fn k (Nat.le_succ_of_le hk) u = P.fn k hk u) ∧
      (∀ (hx : (norm S x).1 = N + 1),
        Q.fn (N + 1) (le_refl _) (hx ▸ (norm S x).2.1.val) (hx ▸ (norm S x).2.2.val) = 0) ∧
      (∀ (hy : (norm S y).1 = N + 1),
        Q.fn (N + 1) (le_refl _) (hy ▸ (norm S y).2.1.val) (hy ▸ (norm S y).2.2.val) = 1) := by
  let ndFn (u : S.nonDegenerate (N + 1)) :
      {f : C(Delta (N + 1), ℝ) //
        (∀ (j : Fin (N + 2)) (s : Delta N),
          f (stdSimplex.map (SimplexCategory.δ j).toOrderHom s) =
            P.fn N (le_refl N) (S.map (SimplexCategory.δ j).op u.val) s) ∧
        (∀ (hx : (norm S x).1 = N + 1),
          (hx ▸ (norm S x).2.1) = u → f (hx ▸ (norm S x).2.2.val) = 0) ∧
        (∀ (hy : (norm S y).1 = N + 1),
          (hy ▸ (norm S y).2.1) = u → f (hy ▸ (norm S y).2.2.val) = 1)} := by
    let faceMap (j : Fin (N + 2)) : C({t : Delta (N + 1) // t.val j = 0}, ℝ) :=
      ⟨fun t => P.fn N (le_refl N) (S.map (SimplexCategory.δ j).op u.val)
          (dropFace_exists j t.val t.property).choose, by
        have hcont_s : Continuous (fun t : {t : Delta (N + 1) // t.val j = 0} =>
            (dropFace_exists j t.val t.property).choose) := by
          refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
          have hval : ∀ t : {t : Delta (N + 1) // t.val j = 0},
              (dropFace_exists j t.val t.property).choose.val i = t.val.val (j.succAbove i) := by
            intro t
            have hs := (dropFace_exists j t.val t.property).choose_spec
            have hi := stdSimplex_map_apply_injective (f := j.succAbove) Fin.succAbove_right_injective
              (dropFace_exists j t.val t.property).choose i
            change (stdSimplex.map (SimplexCategory.δ j).toOrderHom
              (dropFace_exists j t.val t.property).choose).val (j.succAbove i) = _ at hi
            rw [hs] at hi
            exact hi.symm
          exact ((continuous_apply (j.succAbove i)).comp
            (continuous_subtype_val.comp continuous_subtype_val)).congr fun t => (hval t).symm
        exact (P.fn N (le_refl N) (S.map (SimplexCategory.δ j).op u.val)).continuous.comp hcont_s⟩
    have hface_compat : ∀ (j₁ j₂ : Fin (N + 2)) (t : Delta (N + 1))
        (h1 : t.val j₁ = 0) (h2 : t.val j₂ = 0),
        faceMap j₁ ⟨t, h1⟩ = faceMap j₂ ⟨t, h2⟩ := by
      intro j₁ j₂ t h1 h2
      obtain ⟨m, ι, hmono, t', ht'⟩ := support_decomp t
      have hm_le : m ≤ N := by
        have hnot1 : j₁ ∉ Set.range ι.toOrderHom := by
          rintro ⟨a, ha⟩
          have hpos := t'.property a
          have hval := stdSimplex_map_apply_injective ((SimplexCategory.mono_iff_injective).mp hmono) t'.val a
          rw [ht', ha, h1] at hval; linarith
        have hcard : (Finset.univ.image ι.toOrderHom).card ≤ N + 1 := by
          have hsub : Finset.univ.image ι.toOrderHom ⊆ Finset.univ.erase j₁ := by
            intro z hz
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
            obtain ⟨a, rfl⟩ := hz
            exact Finset.mem_erase.mpr ⟨fun h => hnot1 ⟨a, h⟩, Finset.mem_univ _⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_fin] at this
          exact this
        rw [Finset.card_image_of_injective _ ((SimplexCategory.mono_iff_injective).mp hmono),
          Finset.card_fin] at hcard
        change m + 1 ≤ N + 1 at hcard
        omega
      have hfactor : ∀ (j : Fin (N + 2)) (hj : t.val j = 0),
          faceMap j ⟨t, hj⟩ = P.fn m hm_le (S.map ι.op u.val) t'.val := by
        intro j hj
        have hnotj : j ∉ Set.range ι.toOrderHom := by
          rintro ⟨a, ha⟩
          have hpos := t'.property a
          have hval := stdSimplex_map_apply_injective ((SimplexCategory.mono_iff_injective).mp hmono) t'.val a
          rw [ht', ha, hj] at hval; linarith
        obtain ⟨β, hβ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' ι j (fun a ha => hnotj ⟨a, ha⟩)
        have hs_eq : stdSimplex.map β.toOrderHom t'.val = (dropFace_exists j t hj).choose := by
          apply Subtype.ext; funext i
          have h1' := stdSimplex_map_apply_injective (f := j.succAbove) Fin.succAbove_right_injective
            (stdSimplex.map β.toOrderHom t'.val) i
          have h2' := stdSimplex_map_apply_injective (f := j.succAbove) Fin.succAbove_right_injective
            (dropFace_exists j t hj).choose i
          change (stdSimplex.map (SimplexCategory.δ j).toOrderHom
            (dropFace_exists j t hj).choose).val (j.succAbove i) = _ at h2'
          rw [(dropFace_exists j t hj).choose_spec] at h2'
          change (stdSimplex.map (SimplexCategory.δ j).toOrderHom (stdSimplex.map β.toOrderHom t'.val)).val
            (j.succAbove i) = _ at h1'
          rw [stdSimplex.map_comp_apply] at h1'
          have hcomp : (SimplexCategory.δ j).toOrderHom ∘ β.toOrderHom = ι.toOrderHom := by
            funext a; exact congrArg (fun f : sc m ⟶ sc (N + 1) => f.toOrderHom a) hβ.symm
          rw [hcomp, ht'] at h1'
          exact h1'.symm.trans h2'
        change P.fn N (le_refl N) (S.map (SimplexCategory.δ j).op u.val) (dropFace_exists j t hj).choose = _
        rw [← hs_eq, ← P.compat m N hm_le (le_refl N) β (S.map (SimplexCategory.δ j).op u.val) t'.val]
        rw [← comp_apply, ← Functor.map_comp, ← op_comp, ← hβ]
      rw [hfactor j₁ h1, hfactor j₂ h2]
    let gFun : BdDelta (N + 1) → ℝ := fun t => faceMap t.property.choose ⟨t.val, t.property.choose_spec⟩
    have hg_eq : ∀ (j : Fin (N + 2)) (t : BdDelta (N + 1)) (ht : t.val.val j = 0),
        gFun t = faceMap j ⟨t.val, ht⟩ := fun j t ht =>
      hface_compat t.property.choose j t.val t.property.choose_spec ht
    have hg_cont : Continuous gFun := by
      rw [continuous_iff_isClosed]
      intro F hF
      let faceClosed (j : Fin (N + 2)) : Set (BdDelta (N + 1)) :=
        {t : BdDelta (N + 1) | t.val.val j = 0}
      have hfc : ∀ j, IsClosed (faceClosed j) := fun j =>
        isClosed_eq ((continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
      let faceRestrict (j : Fin (N + 2)) : C(faceClosed j, ℝ) :=
        ⟨fun t => faceMap j ⟨t.val.val, t.property⟩,
          (faceMap j).continuous.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)⟩
      have hpre : gFun ⁻¹' F = ⋃ j : Fin (N + 2), Subtype.val '' ((faceRestrict j) ⁻¹' F) := by
        ext t
        constructor
        · intro ht
          obtain ⟨j, hj⟩ := t.property
          refine Set.mem_iUnion.mpr ⟨j, ⟨t, hj⟩, ?_, rfl⟩
          change faceMap j ⟨t.val, hj⟩ ∈ F
          rw [← hg_eq j t hj]
          exact ht
        · intro ht
          rw [Set.mem_iUnion] at ht
          obtain ⟨j, ⟨w, hj⟩, hw, rfl⟩ := ht
          change gFun w ∈ F
          rw [hg_eq j w hj]
          exact hw
      rw [hpre]
      exact isClosed_iUnion_of_finite fun j =>
        (hfc j).isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage (faceRestrict j).continuous)
    let g : C(BdDelta (N + 1), ℝ) := ⟨gFun, hg_cont⟩
    have hg_face : ∀ (f : C(Delta (N + 1), ℝ)),
        (∀ t (ht : t ∈ BdDelta (N + 1)), f t = g ⟨t, ht⟩) →
        ∀ (j : Fin (N + 2)) (s : Delta N),
          f (stdSimplex.map (SimplexCategory.δ j).toOrderHom s) =
            P.fn N (le_refl N) (S.map (SimplexCategory.δ j).op u.val) s := by
      intro f hf j s
      have hbd : (stdSimplex.map (SimplexCategory.δ j).toOrderHom s).val j = 0 :=
        stdSimplex_map_apply_not_mem_range s (fun ⟨i, hi⟩ => Fin.succAbove_ne j i hi)
      rw [hf _ ⟨j, hbd⟩]
      change gFun ⟨_, ⟨j, hbd⟩⟩ = _
      rw [hg_eq j ⟨_, ⟨j, hbd⟩⟩ hbd]
      change P.fn N (le_refl N) (S.map (SimplexCategory.δ j).op u.val)
        (dropFace_exists j _ hbd).choose = _
      congr 1
      apply Subtype.ext; funext i
      have h1 := stdSimplex_map_apply_injective (f := j.succAbove) Fin.succAbove_right_injective
        (dropFace_exists j _ hbd).choose i
      have h2 := stdSimplex_map_apply_injective (f := j.succAbove) Fin.succAbove_right_injective s i
      change (stdSimplex.map (SimplexCategory.δ j).toOrderHom
        (dropFace_exists j _ hbd).choose).val (j.succAbove i) = _ at h1
      rw [(dropFace_exists j _ hbd).choose_spec] at h1
      exact h1.symm.trans h2
    have hcast_val : ∀ (np : NormPoint S) (hz₁ hz₂ : np.1 = N + 1),
        (hz₁ ▸ np.2.2.val : Delta (N + 1)) = (hz₂ ▸ np.2.2).val := by
      rintro ⟨kz, vz, tz⟩ hz₁ hz₂
      dsimp only at hz₁ hz₂ ⊢
      subst hz₁; rfl
    have hne_aux : ∀ (np₁ np₂ : NormPoint S) (h1 : np₁.1 = N + 1) (h2 : np₂.1 = N + 1),
        np₁ ≠ np₂ → (h1 ▸ np₁.2.1) = (h2 ▸ np₂.2.1) → (h1 ▸ np₁.2.2) ≠ (h2 ▸ np₂.2.2) := by
      rintro ⟨k1, v1, t1⟩ ⟨k2, v2, t2⟩ h1 h2 hne hv ht
      dsimp only at h1 h2 hv ht
      subst h1; subst h2; subst hv; subst ht
      exact hne rfl
    by_cases hxu : ∃ (hx : (norm S x).1 = N + 1), (hx ▸ (norm S x).2.1) = u
    · by_cases hyu : ∃ (hy : (norm S y).1 = N + 1), (hy ▸ (norm S y).2.1) = u
      · let hx := hxu.choose
        let hxu' := hxu.choose_spec
        let hy := hyu.choose
        let hyu' := hyu.choose_spec
        let cx : IntDelta (N + 1) := hx ▸ (norm S x).2.2
        let cy : IntDelta (N + 1) := hy ▸ (norm S y).2.2
        have hne : cx ≠ cy :=
          hne_aux (norm S x) (norm S y) hx hy (fun h => hxy (norm_injective S h)) (hxu'.trans hyu'.symm)
        let hext := extend_simplex_two g cx cy hne 0 1
        refine ⟨hext.choose, hg_face _ hext.choose_spec.1, fun hx' _ => ?_, fun hy' _ => ?_⟩
        · rw [hcast_val (norm S x) hx' hx]; exact hext.choose_spec.2.1
        · rw [hcast_val (norm S y) hy' hy]; exact hext.choose_spec.2.2
      · let hx := hxu.choose
        let cx : IntDelta (N + 1) := hx ▸ (norm S x).2.2
        let hext := extend_simplex g cx 0
        refine ⟨hext.choose, hg_face _ hext.choose_spec.1, fun hx' _ => ?_,
          fun hy' hyu' => (hyu ⟨hy', hyu'⟩).elim⟩
        rw [hcast_val (norm S x) hx' hx]; exact hext.choose_spec.2
    · by_cases hyu : ∃ (hy : (norm S y).1 = N + 1), (hy ▸ (norm S y).2.1) = u
      · let hy := hyu.choose
        let cy : IntDelta (N + 1) := hy ▸ (norm S y).2.2
        let hext := extend_simplex g cy 1
        refine ⟨hext.choose, hg_face _ hext.choose_spec.1,
          fun hx' hxu' => (hxu ⟨hx', hxu'⟩).elim, fun hy' _ => ?_⟩
        rw [hcast_val (norm S y) hy' hy]; exact hext.choose_spec.2
      · let c0 : IntDelta (N + 1) :=
          ⟨stdSimplex.barycenter, fun _ => by simp [stdSimplex.barycenter]; positivity⟩
        let hext := extend_simplex g c0 0
        exact ⟨hext.choose, hg_face _ hext.choose_spec.1,
          fun hx' hxu' => (hxu ⟨hx', hxu'⟩).elim, fun hy' hyu' => (hyu ⟨hy', hyu'⟩).elim⟩
  have hdeg_dim_le : ∀ {u : SObj S (N + 1)} (hu : u ∉ S.nonDegenerate (N + 1))
      {p : ℕ} (π : sc (N + 1) ⟶ sc p) [Epi π] (v : S.nonDegenerate p),
      u = S.map π.op v.val → p ≤ N := by
    intro u hu p π _ v hv
    by_contra hgt
    have hpeq : p = N + 1 := by
      have := SimplexCategory.len_le_of_epi (f := π)
      dsimp at this; omega
    subst hpeq
    have heq_id : π = 𝟙 (sc (N + 1)) := SimplexCategory.eq_id_of_epi π
    rw [heq_id] at hv
    simp at hv
    exact hu (hv ▸ v.property)
  let topFn (u : SObj S (N + 1)) : C(Delta (N + 1), ℝ) :=
    if hu : u ∈ S.nonDegenerate (N + 1) then
      (ndFn ⟨u, hu⟩).val
    else
      let hnd := S.exists_nonDegenerate u
      let p := hnd.choose
      let π : sc (N + 1) ⟶ sc p := hnd.choose_spec.choose
      have : Epi π := hnd.choose_spec.choose_spec.choose
      let v : S.nonDegenerate p := hnd.choose_spec.choose_spec.choose_spec.choose
      have hp : p ≤ N := hdeg_dim_le hu π v hnd.choose_spec.choose_spec.choose_spec.choose_spec
      (P.fn p hp v.val).comp ⟨stdSimplex.map π.toOrderHom, stdSimplex.continuous_map _⟩
  have htop_of_le : ∀ {k : ℕ} (hk : k ≤ N) (α : sc (N + 1) ⟶ sc k) (u : SObj S k) (t : Delta (N + 1)),
      topFn (S.map α.op u) t = P.fn k hk u (stdSimplex.map α.toOrderHom t) := by
    intro k hk α u t
    have hnot_nd : S.map α.op u ∉ S.nonDegenerate (N + 1) := by
      intro hnd
      exact hnd ⟨k, by omega, α, u, rfl⟩
    dsimp only [topFn]
    rw [dif_neg hnot_nd]
    set hnd := S.exists_nonDegenerate (S.map α.op u)
    set p := hnd.choose
    set π : sc (N + 1) ⟶ sc p := hnd.choose_spec.choose
    have : Epi π := hnd.choose_spec.choose_spec.choose
    set v : S.nonDegenerate p := hnd.choose_spec.choose_spec.choose_spec.choose
    have hv : S.map α.op u = S.map π.op v.val := hnd.choose_spec.choose_spec.choose_spec.choose_spec
    let im := Limits.image α
    have him_eq : im = sc im.len := by rcases h : im with ⟨l⟩; rfl
    have him_le : im.len ≤ k := SimplexCategory.len_le_of_mono (Limits.image.ι α)
    let π_im : sc (N + 1) ⟶ sc im.len := Limits.factorThruImage α ≫ eqToHom him_eq
    let ι_im : sc im.len ⟶ sc k := eqToHom him_eq.symm ≫ Limits.image.ι α
    have : Epi π_im := epi_comp _ _
    have hfac_α : π_im ≫ ι_im = α := by
      simp [π_im, ι_im, Limits.image.fac]
    obtain ⟨q, π_q, hπq, w, hw⟩ := S.exists_nonDegenerate (S.map ι_im.op u)
    have hv' : S.map α.op u = S.map (π_im ≫ π_q).op w.val := by
      rw [← hfac_α, op_comp, Functor.map_comp, comp_apply, hw,
        ← comp_apply, ← Functor.map_comp, ← op_comp]
    have hpq : p = q := S.unique_nonDegenerate_dim (S.map α.op u) π v hv (π_im ≫ π_q) w hv'
    subst hpq
    have hvw : v = w := S.unique_nonDegenerate_simplex (S.map α.op u) π v hv (π_im ≫ π_q) w hv'
    have hπeq : π = π_im ≫ π_q := S.unique_nonDegenerate_map (S.map α.op u) π v hv (π_im ≫ π_q) w hv'
    subst hvw
    change P.fn p _ v.val (stdSimplex.map π.toOrderHom t) = _
    rw [hπeq]
    have hcomp : stdSimplex.map (π_im ≫ π_q).toOrderHom t =
        stdSimplex.map π_q.toOrderHom (stdSimplex.map π_im.toOrderHom t) := by
      rw [stdSimplex.map_comp_apply]; rfl
    rw [hcomp, ← P.compat im.len p (le_trans him_le hk) _ π_q v.val (stdSimplex.map π_im.toOrderHom t)]
    rw [← hw, P.compat im.len k (le_trans him_le hk) hk ι_im u (stdSimplex.map π_im.toOrderHom t)]
    rw [stdSimplex.map_comp_apply]
    congr 1; apply Subtype.ext; funext j
    have hcomp2 : ι_im.toOrderHom ∘ π_im.toOrderHom = α.toOrderHom := by
      funext a; exact congrArg (fun f : sc (N + 1) ⟶ sc k => f.toOrderHom a) hfac_α
    rw [hcomp2]
  let Qfn : ∀ (k : ℕ), k ≤ N + 1 → SObj S k → C(Delta k, ℝ) := fun k hk u =>
    if hkN : k ≤ N then P.fn k hkN u
    else
      have hkeq : k = N + 1 := by omega
      hkeq ▸ topFn (hkeq ▸ u)
  have hQ_le : ∀ (k : ℕ) (hk : k ≤ N) (u : SObj S k),
      Qfn k (Nat.le_succ_of_le hk) u = P.fn k hk u := fun k hk u => by
    dsimp only [Qfn]; rw [dif_pos hk]
  have hQ_top : ∀ (u : SObj S (N + 1)), Qfn (N + 1) (le_refl _) u = topFn u := fun u => by
    dsimp only [Qfn]; rw [dif_neg (by omega)]
  have hQ_compat : ∀ (m k : ℕ) (hm : m ≤ N + 1) (hk : k ≤ N + 1) (α : sc m ⟶ sc k)
      (u : SObj S k) (t : Delta m),
      Qfn m hm (S.map α.op u) t = Qfn k hk u (stdSimplex.map α.toOrderHom t) := by
    intro m k hm hk α u t
    by_cases hkN : k ≤ N
    · rw [hQ_le k hkN u]
      by_cases hmN : m ≤ N
      · rw [hQ_le m hmN]
        exact P.compat m k hmN hkN α u t
      · have hmeq : m = N + 1 := by omega
        subst hmeq
        rw [hQ_top]
        exact htop_of_le hkN α u t
    · have hkeq : k = N + 1 := by omega
      subst hkeq
      rw [hQ_top]
      by_cases hu : u ∈ S.nonDegenerate (N + 1)
      · by_cases hsurj : Function.Surjective α.toOrderHom
        · have : Epi α := (SimplexCategory.epi_iff_surjective).mpr hsurj
          have hle : N + 1 ≤ m := SimplexCategory.len_le_of_epi (f := α)
          have hmeq : m = N + 1 := by omega
          subst hmeq
          have hid : α = 𝟙 (sc (N + 1)) := SimplexCategory.eq_id_of_epi α
          subst hid
          rw [hQ_top]
          simp
        · obtain ⟨j, β, hβ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective α hsurj
          have htop_u : topFn u = (ndFn ⟨u, hu⟩).val := by dsimp only [topFn]; rw [dif_pos hu]
          rw [htop_u]
          have hcomp : stdSimplex.map α.toOrderHom t =
              stdSimplex.map (SimplexCategory.δ j).toOrderHom (stdSimplex.map β.toOrderHom t) := by
            rw [hβ, stdSimplex.map_comp_apply]; rfl
          rw [hcomp, (ndFn ⟨u, hu⟩).property.1 j (stdSimplex.map β.toOrderHom t)]
          have hmap_u : S.map α.op u = S.map β.op (S.map (SimplexCategory.δ j).op u) := by
            rw [hβ, op_comp, Functor.map_comp, comp_apply]
          rw [hmap_u]
          by_cases hmN : m ≤ N
          · rw [hQ_le m hmN]
            exact P.compat m N hmN (le_refl N) β (S.map (SimplexCategory.δ j).op u) t
          · have hmeq : m = N + 1 := by omega
            subst hmeq
            rw [hQ_top]
            exact htop_of_le (le_refl N) β (S.map (SimplexCategory.δ j).op u) t
      · obtain ⟨p, π, hπ, v, hv⟩ := S.exists_nonDegenerate u
        have hp : p ≤ N := hdeg_dim_le hu π v hv
        rw [hv, htop_of_le hp π v.val (stdSimplex.map α.toOrderHom t)]
        rw [← comp_apply, ← Functor.map_comp, ← op_comp, stdSimplex.map_comp_apply]
        by_cases hmN : m ≤ N
        · rw [hQ_le m hmN]
          exact P.compat m p hmN hp (α ≫ π) v.val t
        · have hmeq : m = N + 1 := by omega
          subst hmeq
          rw [hQ_top]
          exact htop_of_le hp (α ≫ π) v.val t
  have hcast_nd : ∀ (np : NormPoint S) (h : np.1 = N + 1),
      (h ▸ np.2.1.val : SObj S (N + 1)) = (h ▸ np.2.1 : S.nonDegenerate (N + 1)).val := by
    rintro ⟨k, v, t⟩ h; dsimp only at h ⊢; subst h; rfl
  refine ⟨⟨Qfn, hQ_compat⟩, hQ_le, ?_, ?_⟩
  · intro hx
    dsimp only
    rw [hQ_top]
    let u : S.nonDegenerate (N + 1) := hx ▸ (norm S x).2.1
    rw [hcast_nd (norm S x) hx]
    change (if h : u.val ∈ S.nonDegenerate (N + 1) then (ndFn ⟨u.val, h⟩).val else _) _ = 0
    rw [dif_pos u.property]
    exact (ndFn u).property.2.1 hx rfl
  · intro hy
    dsimp only
    rw [hQ_top]
    let u : S.nonDegenerate (N + 1) := hy ▸ (norm S y).2.1
    rw [hcast_nd (norm S y) hy]
    change (if h : u.val ∈ S.nonDegenerate (N + 1) then (ndFn ⟨u.val, h⟩).val else _) _ = 1
    rw [dif_pos u.property]
    exact (ndFn u).property.2.2 hy rfl

lemma exists_sep_fn (S : SSet.{0}) (x y : Quot (SSetRel S)) (hxy : x ≠ y) :
    ∃ f : C(Quot (SSetRel S), ℝ), f x = 0 ∧ f y = 1 := by
  let P0 : SkelFunc S 0 :=
    { fn := fun k hk u =>
        have hk0 : k = 0 := by omega
        if Quot.mk (SSetRel S) ⟨0, hk0 ▸ u, stdSimplex.vertex 0⟩ = y then
          ContinuousMap.const _ 1
        else
          ContinuousMap.const _ 0
      compat := fun m k hm hk α u t => by
        have hm0 : m = 0 := by omega
        have hk0 : k = 0 := by omega
        subst hm0; subst hk0
        have hid : α = 𝟙 (sc 0) := Subsingleton.elim _ _
        subst hid
        simp }
  let step : ∀ (N : ℕ) (P : SkelFunc S N),
      {Q : SkelFunc S (N + 1) //
        (∀ (k : ℕ) (hk : k ≤ N) (u : SObj S k), Q.fn k (Nat.le_succ_of_le hk) u = P.fn k hk u) ∧
        (∀ (hx : (norm S x).1 = N + 1),
          Q.fn (N + 1) (le_refl _) (hx ▸ (norm S x).2.1.val) (hx ▸ (norm S x).2.2.val) = 0) ∧
        (∀ (hy : (norm S y).1 = N + 1),
          Q.fn (N + 1) (le_refl _) (hy ▸ (norm S y).2.1.val) (hy ▸ (norm S y).2.2.val) = 1)} :=
    fun N P => let h := extend_skelFunc S P x y hxy; ⟨h.choose, h.choose_spec⟩
  let seq : ∀ N : ℕ, SkelFunc S N := Nat.rec P0 (fun N P => (step N P).val)
  have hseq_ext : ∀ {k N : ℕ} (hk : k ≤ N) (u : SObj S k),
      (seq N).fn k hk u = (seq k).fn k (le_refl k) u := by
    intro k N hk u
    induction N with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    | succ N ih =>
      by_cases hle : k ≤ N
      · exact ((step N (seq N)).property.1 k hle u).trans (ih hle)
      · have hkeq : k = N + 1 := by omega
        subst hkeq; rfl
  let f : C(Quot (SSetRel S), ℝ) :=
    ⟨Quot.lift (fun c : SSetCells S => (seq c.1).fn c.1 (le_refl c.1) c.2.1 c.2.2) (by
      rintro _ _ ⟨m, k, α, u, t, rfl, rfl⟩
      let N := max m k
      have hm : m ≤ N := le_max_left m k
      have hk : k ≤ N := le_max_right m k
      rw [← hseq_ext hm, ← hseq_ext hk]
      exact (seq N).compat m k hm hk α u t),
      continuous_quot_lift _ (continuous_sigma fun k => continuous_sigma fun u =>
        ((seq k).fn k (le_refl k) u).continuous)⟩
  have heval_cast : ∀ {N : ℕ} (Q : SkelFunc S (N + 1)) (np : NormPoint S)
      (v : S.nonDegenerate (N + 1)) (t : IntDelta (N + 1))
      (heq : np = ⟨N + 1, v, t⟩) (h : np.1 = N + 1),
      (Q.fn (N + 1) (le_refl _) (h ▸ np.2.1.val)) (h ▸ np.2.2.val) =
        (Q.fn (N + 1) (le_refl _) v.val) t.val := by
    intro N Q np v t heq h
    subst heq; rfl
  refine ⟨f, ?_, ?_⟩
  · rw [← mk_norm S x]
    change (seq (norm S x).1).fn (norm S x).1 (le_refl _) (norm S x).2.1.val (norm S x).2.2.val = 0
    rcases hnorm : norm S x with ⟨kx, vx, tx⟩
    cases kx with
    | zero =>
      change (P0.fn 0 (le_refl 0) vx.val) tx.val = 0
      dsimp only [P0]
      rw [if_neg]
      · rfl
      · intro hyeq
        apply hxy
        rw [← mk_norm S x, hnorm, ← hyeq]
        exact congrArg (fun t => Quot.mk (SSetRel S) ⟨0, vx.val, t⟩)
          (Subsingleton.elim tx.val (stdSimplex.vertex 0))
    | succ N =>
      have hnx : (norm S x).1 = N + 1 := by rw [hnorm]
      have h := (step N (seq N)).property.2.1 hnx
      exact (heval_cast (step N (seq N)).val (norm S x) vx tx hnorm hnx).symm.trans h
  · rw [← mk_norm S y]
    change (seq (norm S y).1).fn (norm S y).1 (le_refl _) (norm S y).2.1.val (norm S y).2.2.val = 1
    rcases hnorm : norm S y with ⟨ky, vy, ty⟩
    cases ky with
    | zero =>
      change (P0.fn 0 (le_refl 0) vy.val) ty.val = 1
      dsimp only [P0]
      rw [if_pos]
      · rfl
      · rw [← mk_norm S y, hnorm]
        exact congrArg (fun t => Quot.mk (SSetRel S) ⟨0, vy.val, t⟩)
          (Subsingleton.elim (stdSimplex.vertex 0) ty.val)
    | succ N =>
      have hny : (norm S y).1 = N + 1 := by rw [hnorm]
      have h := (step N (seq N)).property.2.2 hny
      exact (heval_cast (step N (seq N)).val (norm S y) vy ty hnorm hny).symm.trans h

lemma t2Space_ssetReal (S : SSet.{0}) : T2Space (Quot (SSetRel S)) := by
  rw [t2Space_iff_disjoint_nhds]
  intro x y hxy
  obtain ⟨f, hfx, hfy⟩ := exists_sep_fn S x y hxy
  rw [Filter.disjoint_iff]
  refine ⟨f ⁻¹' Set.Iio (1 / 2), ?_, f ⁻¹' Set.Ioi (1 / 2), ?_, ?_⟩
  · exact (isOpen_Iio.preimage f.continuous).mem_nhds (by show f x < 1 / 2; rw [hfx]; norm_num)
  · exact (isOpen_Ioi.preimage f.continuous).mem_nhds (by show 1 / 2 < f y; rw [hfy]; norm_num)
  · rw [Set.disjoint_left]
    intro z h1 h2
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at h1 h2
    linarith

-- Part 6: Compact Lifting through prodRealMap and Main Theorem

lemma compact_lift_prodReal {E M : SSet.{0}} {K : Type} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, Quot (SSetRel E) × Quot (SSetRel M))) :
    ∃ L : C(K, Quot (SSetRel (E ⊗ M))),
      ∀ x : K, prodRealMap E M (L x) = f x := by
  have hK1 : IsCompact (Set.range (fun x => (f x).1)) :=
    isCompact_range (continuous_fst.comp f.continuous)
  have hK2 : IsCompact (Set.range (fun x => (f x).2)) :=
    isCompact_range (continuous_snd.comp f.continuous)
  obtain ⟨A, p, u, hcov1⟩ := compact_covered_by_finite_simplices E hK1
  obtain ⟨B, q, v, hcov2⟩ := compact_covered_by_finite_simplices M hK2
  let X₁ := Σ a : Fin A, Delta (p a)
  let X₂ := Σ b : Fin B, Delta (q b)
  have : ∀ a, CompactSpace (Delta (p a)) := fun a => compact_delta (p a)
  have : ∀ b, CompactSpace (Delta (q b)) := fun b => compact_delta (q b)
  have : CompactSpace X₁ := inferInstance
  have : CompactSpace X₂ := inferInstance
  let π₁ : C(X₁, Quot (SSetRel E)) :=
    ⟨fun x => Quot.mk (SSetRel E) ⟨p x.1, u x.1, x.2⟩,
      continuous_sigma fun a => by
        change Continuous fun s : Delta (p a) => Quot.mk (SSetRel E) (⟨p a, u a, s⟩ : SSetCells E)
        exact continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := u a)))⟩
  let π₂ : C(X₂, Quot (SSetRel M)) :=
    ⟨fun y => Quot.mk (SSetRel M) ⟨q y.1, v y.1, y.2⟩,
      continuous_sigma fun b => by
        change Continuous fun t : Delta (q b) => Quot.mk (SSetRel M) (⟨q b, v b, t⟩ : SSetCells M)
        exact continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := v b)))⟩
  let Ψ : C(X₁ × X₂, Quot (SSetRel (E ⊗ M))) :=
    ⟨fun xy => shuffleMap (u xy.1.1) (v xy.2.1) (xy.1.2, xy.2.2), by
      rw [continuous_def]
      intro W hW
      rw [isOpen_prod_iff]
      rintro ⟨a, s⟩ ⟨b, t⟩ hmem
      have hopen_ab : IsOpen ((shuffleMap (u a) (v b)) ⁻¹' W) :=
        hW.preimage (shuffleMap (u a) (v b)).continuous
      obtain ⟨V₁, V₂, hV₁, hV₂, hsV₁, htV₂, hsub⟩ := isOpen_prod_iff.mp hopen_ab s t hmem
      refine ⟨Sigma.mk a '' V₁, Sigma.mk b '' V₂, ?_, ?_, ⟨s, hsV₁, rfl⟩, ⟨t, htV₂, rfl⟩, ?_⟩
      · rw [isOpen_sigma_iff]
        intro a'
        by_cases h : a' = a
        · subst h; convert hV₁; ext s'; simp
        · convert isOpen_empty; ext s'
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro _ _ heq; exact h (congrArg Sigma.fst heq).symm
      · rw [isOpen_sigma_iff]
        intro b'
        by_cases h : b' = b
        · subst h; convert hV₂; ext t'; simp
        · convert isOpen_empty; ext t'
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro _ _ heq; exact h (congrArg Sigma.fst heq).symm
      · rintro ⟨x₁, x₂⟩ ⟨⟨s', hs', rfl⟩, ⟨t', ht', rfl⟩⟩
        exact hsub ⟨hs', ht'⟩⟩
  have hΨ_proj : ∀ xy : X₁ × X₂, prodRealMap E M (Ψ xy) = (π₁ xy.1, π₂ xy.2) := fun xy =>
    prodRealMap_shuffleMap (u xy.1.1) (v xy.2.1) (xy.1.2, xy.2.2)
  have hcov : ∀ x : K, ∃ xy : X₁ × X₂, (π₁ xy.1, π₂ xy.2) = f x := by
    intro x
    have h1 := hcov1 ⟨x, rfl⟩
    have h2 := hcov2 ⟨x, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_range] at h1 h2
    obtain ⟨a, s, hs⟩ := h1
    obtain ⟨b, t, ht⟩ := h2
    exact ⟨(⟨a, s⟩, ⟨b, t⟩), Prod.ext hs ht⟩
  let Lfun : K → Quot (SSetRel (E ⊗ M)) := fun x => Ψ (hcov x).choose
  have hL_proj : ∀ x : K, prodRealMap E M (Lfun x) = f x := fun x =>
    (hΨ_proj (hcov x).choose).trans (hcov x).choose_spec
  have hL_cont : Continuous Lfun := by
    have : T2Space (Quot (SSetRel E)) := t2Space_ssetReal E
    have : T2Space (Quot (SSetRel M)) := t2Space_ssetReal M
    rw [continuous_iff_isClosed]
    intro F hF
    let π12 : X₁ × X₂ → Quot (SSetRel E) × Quot (SSetRel M) := fun xy => (π₁ xy.1, π₂ xy.2)
    have hπ12_cont : Continuous π12 :=
      (π₁.continuous.comp continuous_fst).prodMk (π₂.continuous.comp continuous_snd)
    have hpre : Lfun ⁻¹' F = f ⁻¹' (π12 '' (Ψ ⁻¹' F)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx
        exact ⟨(hcov x).choose, hx, (hcov x).choose_spec⟩
      · rintro ⟨xy, hxy, hfeq⟩
        have heq : Lfun x = Ψ xy := prodRealMap_injective E M (by
          rw [hL_proj x, hΨ_proj xy, ← hfeq])
        rw [heq]; exact hxy
    rw [hpre]
    have hcomp_pre : IsCompact (Ψ ⁻¹' F) := (hF.preimage Ψ.continuous).isCompact
    have hclosed_im : IsClosed (π12 '' (Ψ ⁻¹' F)) := (hcomp_pre.image hπ12_cont).isClosed
    exact hclosed_im.preimage f.continuous
  exact ⟨⟨Lfun, hL_cont⟩, hL_proj⟩

theorem main_proof :
    ∀ (E M : SSet.{0}) (r : E ⟶ M),
      SSet.modelCategoryQuillen.I.rlp r →
      ∀ (n : ℕ) (g : C(I^Fin n, Quot (SSetRel E))) (h : C(I × (I^Fin n), Quot (SSetRel M))),
        (∀ t, h (0, t) = ssetMapReal r (g t)) →
        (∀ s t, t ∈ Cube.boundary (Fin n) → h (s, t) = ssetMapReal r (g t)) →
        ∃ l : C(I × (I^Fin n), Quot (SSetRel E)),
          (∀ t, l (0, t) = g t) ∧
          (∀ s t, t ∈ Cube.boundary (Fin n) → l (s, t) = g t) ∧
          (∀ s t, ssetMapReal r (l (s, t)) = h (s, t)) := by
  intro E M r hr n g h h0 hbd
  obtain ⟨ρ, hρ_left, hρ_right⟩ := retract_of_trivial_kan r hr
  let i : E ⟶ E ⊗ M := lift (𝟙 E) r
  let fProd : C(I × (I^Fin n), Quot (SSetRel E) × Quot (SSetRel M)) :=
    (g.comp ContinuousMap.snd).prodMk h
  obtain ⟨L, hL⟩ := compact_lift_prodReal fProd
  let l : C(I × (I^Fin n), Quot (SSetRel E)) := (ssetMapReal ρ).comp L
  have hL_on_graph : ∀ (p : I × (I^Fin n)),
      h p = ssetMapReal r (g p.2) → L p = ssetMapReal i (g p.2) := by
    intro p hp
    apply prodRealMap_injective E M
    rw [hL p]
    apply Prod.ext
    · change g p.2 = ssetMapReal (fst E M) (ssetMapReal i (g p.2))
      rw [← ssetMapReal_comp, lift_fst, ssetMapReal_id]
    · change h p = ssetMapReal (snd E M) (ssetMapReal i (g p.2))
      rw [← ssetMapReal_comp, lift_snd, hp]
  refine ⟨l, ?_, ?_, ?_⟩
  · intro t
    change ssetMapReal ρ (L (0, t)) = g t
    rw [hL_on_graph (0, t) (h0 t), ← ssetMapReal_comp, hρ_left, ssetMapReal_id]
  · intro s t ht
    change ssetMapReal ρ (L (s, t)) = g t
    rw [hL_on_graph (s, t) (hbd s t ht), ← ssetMapReal_comp, hρ_left, ssetMapReal_id]
  · intro s t
    change ssetMapReal r (ssetMapReal ρ (L (s, t))) = h (s, t)
    rw [← ssetMapReal_comp, hρ_right]
    exact congrArg Prod.snd (hL (s, t))

end

end OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2
  dsimp only
  exact OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2.main_proof
