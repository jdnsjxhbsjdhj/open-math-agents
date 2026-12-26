import OMAStatements.S_mo_178833
import Mathlib

/-!
# Proof of mo-178833: Foundations of Shelah's PCF Theory
-/

open Cardinal

universe u

namespace OMA.P_mo_178833

open OMA.S_mo_178833

section PCFProof

variable {I : Type u} (X : I → Type u) [∀ i, LinearOrder (X i)]

/-! ### Part 1: Ultraproduct Linear Preorder -/

lemma leMod_refl (D : Ultrafilter I) (f : ∀ i, X i) : leMod X D f f := by
  have heq : {i : I | f i ≤ f i} = Set.univ := by ext i; simp
  unfold leMod
  rw [heq]
  exact Filter.univ_mem

lemma leMod_trans (D : Ultrafilter I) {f g h : ∀ i, X i}
    (hfg : leMod X D f g) (hgh : leMod X D g h) : leMod X D f h := by
  have hsub : {i : I | f i ≤ g i} ∩ {i : I | g i ≤ h i} ⊆ {i : I | f i ≤ h i} :=
    fun _ ⟨h1, h2⟩ => le_trans h1 h2
  exact Filter.mem_of_superset (D.inter_mem hfg hgh) hsub

lemma leMod_total (D : Ultrafilter I) (f g : ∀ i, X i) :
    leMod X D f g ∨ leMod X D g f := by
  rcases Ultrafilter.mem_or_compl_mem D {i : I | f i ≤ g i} with h | h
  · exact Or.inl h
  · right
    refine Filter.mem_of_superset h fun i hi => ?_
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hi
    exact le_of_lt hi

lemma ltMod_iff_not_leMod (D : Ultrafilter I) (f g : ∀ i, X i) :
    ltMod X D f g ↔ ¬ leMod X D g f := by
  have hcompl : {i : I | f i < g i} = {i : I | g i ≤ f i}ᶜ := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
  unfold ltMod leMod
  rw [hcompl]
  constructor
  · intro h1 h2
    have hempty : (∅ : Set I) ∈ D := by
      have := D.inter_mem h2 h1
      rwa [Set.inter_compl_self] at this
    exact D.empty_notMem hempty
  · intro hnot
    rcases Ultrafilter.mem_or_compl_mem D {i : I | g i ≤ f i} with h | h
    · exact absurd h hnot
    · exact h

lemma ltMod_of_leMod_of_ltMod (D : Ultrafilter I) {f g h : ∀ i, X i}
    (hfg : leMod X D f g) (hgh : ltMod X D g h) : ltMod X D f h := by
  have hsub : {i : I | f i ≤ g i} ∩ {i : I | g i < h i} ⊆ {i : I | f i < h i} :=
    fun _ ⟨h1, h2⟩ => lt_of_le_of_lt h1 h2
  exact Filter.mem_of_superset (D.inter_mem hfg hgh) hsub

lemma ltMod_trans (D : Ultrafilter I) {f g h : ∀ i, X i}
    (hfg : ltMod X D f g) (hgh : ltMod X D g h) : ltMod X D f h := by
  have hsub : {i : I | f i < g i} ∩ {i : I | g i < h i} ⊆ {i : I | f i < h i} :=
    fun _ ⟨h1, h2⟩ => lt_trans h1 h2
  exact Filter.mem_of_superset (D.inter_mem hfg hgh) hsub

lemma eqMod_iff (D : Ultrafilter I) (f g : ∀ i, X i) :
    eqMod X D f g ↔ leMod X D f g ∧ leMod X D g f := by
  have heq : {i : I | f i = g i} = {i : I | f i ≤ g i} ∩ {i : I | g i ≤ f i} := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, le_antisymm_iff]
  unfold eqMod leMod
  rw [heq]
  exact Filter.inter_mem_iff

/-! ### Part 2: Existence and Uniqueness of True Cofinality -/

lemma hasTrueCof_unique {D : Ultrafilter I} {κ₁ κ₂ : Cardinal.{u}}
    (h₁ : HasTrueCof X D κ₁) (h₂ : HasTrueCof X D κ₂) : κ₁ = κ₂ := by
  rcases h₁.1 with ⟨C₁, rfl, hC₁⟩
  rcases h₂.1 with ⟨C₂, rfl, hC₂⟩
  exact le_antisymm (h₁.2 C₂ hC₂) (h₂.2 C₁ hC₁)

lemma exists_unique_hasTrueCof (D : Ultrafilter I) :
    ∃! κ : Cardinal.{u}, HasTrueCof X D κ := by
  let S : Set Cardinal.{u} := {c | ∃ C : Set (∀ i, X i), #C = c ∧ IsCofinalMod X D C}
  have hS_ne : S.Nonempty :=
    ⟨#(Set.univ : Set (∀ i, X i)), Set.univ, rfl, fun f => ⟨f, Set.mem_univ f, leMod_refl X D f⟩⟩
  let κ := WellFounded.min wellFounded_lt S hS_ne
  have hκ_mem : κ ∈ S := WellFounded.min_mem wellFounded_lt S hS_ne
  have hκ_min : ∀ c ∈ S, κ ≤ c := fun c hc =>
    not_lt.mp (WellFounded.not_lt_min wellFounded_lt S hc)
  refine ⟨κ, ⟨hκ_mem, fun C hC => hκ_min #C ⟨C, rfl, hC⟩⟩, ?_⟩
  intro κ' hκ'
  exact hasTrueCof_unique X hκ' ⟨hκ_mem, fun C hC => hκ_min #C ⟨C, rfl, hC⟩⟩

/-! ### Part 3: Regularity and Infiniteness of PCF Elements -/

/-- If `C` is not cofinal modulo `D`, then there exists `b` strictly above every element of `C`. -/
lemma exists_strict_upper_of_not_cofinal {D : Ultrafilter I} {C : Set (∀ i, X i)}
    (hnot : ¬ IsCofinalMod X D C) :
    ∃ b : ∀ i, X i, ∀ f ∈ C, ltMod X D f b := by
  unfold IsCofinalMod at hnot
  push Not at hnot
  rcases hnot with ⟨b, hb⟩
  refine ⟨b, fun f hf => ?_⟩
  exact (ltMod_iff_not_leMod X D f b).mpr (hb f hf)

lemma pcf_aleph0_le (hne : ∀ i, Nonempty (X i)) (hnomax : ∀ i (x : X i), ∃ y : X i, x < y)
    {lam : Cardinal.{u}} (hlam : lam ∈ pcf X) :
    aleph0 ≤ lam := by
  classical
  rcases hlam with ⟨D, ⟨C, hC_card, hC_cof⟩, _⟩
  by_contra hlt
  push Not at hlt
  have hfin : C.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hC_card.symm ▸ hlt)
  -- Every finite subset of a total preorder with no maximum has a strict upper bound!
  have hbound : ∀ (F : Finset (∀ i, X i)), ∃ b : ∀ i, X i, ∀ f ∈ F, ltMod X D f b := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨fun i => Classical.choice (hne i), fun f hf => absurd hf (Finset.notMem_empty f)⟩
    | @insert a s ha ih =>
      rcases ih with ⟨b, hb⟩
      -- Pick `c` that is `≥_D` both `a` and `b`, then step strictly above `c` pointwise!
      have hex_ab : ∃ c : ∀ i, X i, leMod X D a c ∧ leMod X D b c := by
        rcases leMod_total X D a b with hab | hba
        · exact ⟨b, hab, leMod_refl X D b⟩
        · exact ⟨a, leMod_refl X D a, hba⟩
      rcases hex_ab with ⟨c, hac, hbc⟩
      let c' : ∀ i, X i := fun i => Classical.choose (hnomax i (c i))
      have hcc' : ltMod X D c c' := by
        have heq : {i : I | c i < c' i} = Set.univ := by
          ext i
          simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          exact Classical.choose_spec (hnomax i (c i))
        unfold ltMod
        rw [heq]
        exact Filter.univ_mem
      refine ⟨c', fun f hf => ?_⟩
      rcases Finset.mem_insert.mp hf with rfl | hfs
      · exact ltMod_of_leMod_of_ltMod X D hac hcc'
      · exact ltMod_trans X D (hb f hfs) (ltMod_of_leMod_of_ltMod X D hbc hcc')
  rcases hbound hfin.toFinset with ⟨b, hb⟩
  rcases hC_cof b with ⟨g, hgC, hbg⟩
  have hgb : ltMod X D g b := hb g (hfin.mem_toFinset.mpr hgC)
  exact (ltMod_iff_not_leMod X D g b).mp hgb hbg

lemma pcf_isSumRegular {lam : Cardinal.{u}} (hlam : lam ∈ pcf X) :
    IsSumRegular lam := by
  rcases hlam with ⟨D, ⟨C, hC_card, hC_cof⟩, hC_min⟩
  intro J f hJ hf
  by_contra hle
  push Not at hle
  have hcard_le : #C ≤ #(Σ j : J, (f j).out) := by
    rw [hC_card, Cardinal.mk_sigma]
    have hsum : (Cardinal.sum fun j => #(f j).out) = Cardinal.sum f := by
      congr 1; ext j; exact Cardinal.mk_out (f j)
    rw [hsum]
    exact hle
  have hne : Nonempty (C ↪ Σ j : J, (f j).out) := hcard_le
  rcases hne with ⟨e⟩
  let Cj : J → Set (∀ i, X i) := fun j => {g : ∀ i, X i | ∃ h : g ∈ C, (e ⟨g, h⟩).1 = j}
  have hCj_small : ∀ j : J, #(Cj j) < lam := by
    intro j
    let φ : Cj j → (f j).out := fun x =>
      cast (congrArg (fun k => (f k).out) x.2.choose_spec) (e ⟨x.1, x.2.choose⟩).2
    have hinj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      have he_eq : e ⟨x.1, x.2.choose⟩ = e ⟨y.1, y.2.choose⟩ := by
        apply Sigma.ext
        · exact x.2.choose_spec.trans y.2.choose_spec.symm
        · have hx : HEq (φ x) (e ⟨x.1, x.2.choose⟩).2 := cast_heq _ _
          have hy : HEq (φ y) (e ⟨y.1, y.2.choose⟩).2 := cast_heq _ _
          exact hx.symm.trans ((heq_of_eq hxy).trans hy)
      have hsub := e.injective he_eq
      exact congrArg (Subtype.val : C → ∀ i, X i) hsub
    have hle_j : #(Cj j) ≤ #((f j).out) := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_out] at hle_j
    exact lt_of_le_of_lt hle_j (hf j)
  have hCj_not_cof : ∀ j : J, ¬ IsCofinalMod X D (Cj j) := fun j hcof =>
    not_lt_of_ge (hC_min (Cj j) hcof) (hCj_small j)
  choose b hb using fun j => exists_strict_upper_of_not_cofinal X (hCj_not_cof j)
  let B : Set (∀ i, X i) := Set.range b
  have hB_small : #B < lam := lt_of_le_of_lt (Cardinal.mk_range_le) hJ
  have hB_not_cof : ¬ IsCofinalMod X D B := fun hcof =>
    not_lt_of_ge (hC_min B hcof) hB_small
  rcases exists_strict_upper_of_not_cofinal X hB_not_cof with ⟨bstar, hbstar⟩
  rcases hC_cof bstar with ⟨g, hgC, hbg⟩
  set j₀ : J := (e ⟨g, hgC⟩).1
  have hgCj : g ∈ Cj j₀ := ⟨hgC, rfl⟩
  have hgb : ltMod X D g (b j₀) := hb j₀ g hgCj
  have hbbstar : ltMod X D (b j₀) bstar := hbstar (b j₀) ⟨j₀, rfl⟩
  have hgbstar : ltMod X D g bstar := ltMod_trans X D hgb hbbstar
  exact (ltMod_iff_not_leMod X D g bstar).mp hgbstar hbg

/-! ### Part 4: Principal Ultrafilters (`A ⊆ pcf(A)`) -/

lemma mem_pcf_of_hasOrderCof (hne : ∀ i, Nonempty (X i))
    (i₀ : I) {κ : Cardinal.{u}} (hκ : HasOrderCof (Y := X i₀) κ) :
    κ ∈ pcf X := by
  classical
  refine ⟨pure i₀, ?_, ?_⟩
  · rcases hκ.1 with ⟨C₀, hC₀_card, hC₀_cof⟩
    let base : ∀ i, X i := fun i => Classical.choice (hne i)
    let embed : X i₀ → (∀ i, X i) := fun y i => if h : i = i₀ then h ▸ y else base i
    have hembed_i₀ : ∀ y : X i₀, embed y i₀ = y := fun y => by simp [embed]
    have hembed_inj : Function.Injective embed := by
      intro y₁ y₂ heq
      have := congr_fun heq i₀
      rwa [hembed_i₀, hembed_i₀] at this
    refine ⟨embed '' C₀, ?_, ?_⟩
    · rw [Cardinal.mk_image_eq hembed_inj, hC₀_card]
    · intro f
      rcases hC₀_cof (f i₀) with ⟨c, hc, hfc⟩
      refine ⟨embed c, ⟨c, hc, rfl⟩, ?_⟩
      show i₀ ∈ {i : I | f i ≤ embed c i}
      simp only [Set.mem_setOf_eq, hembed_i₀]
      exact hfc
  · intro C hC
    let C₀ : Set (X i₀) := (fun f : ∀ i, X i => f i₀) '' C
    have hC₀_cof : ∀ y : X i₀, ∃ c ∈ C₀, y ≤ c := by
      intro y
      let base : ∀ i, X i := fun i => Classical.choice (hne i)
      let f : ∀ i, X i := fun i => if h : i = i₀ then h ▸ y else base i
      have hfi₀ : f i₀ = y := by simp [f]
      rcases hC f with ⟨g, hgC, hfg⟩
      have hle : f i₀ ≤ g i₀ := hfg
      rw [hfi₀] at hle
      exact ⟨g i₀, ⟨g, hgC, rfl⟩, hle⟩
    exact le_trans (hκ.2 C₀ hC₀_cof) Cardinal.mk_image_le

/-! ### Part 5: Cardinal Bounds on Elements of `pcf(X)` -/

lemma pcf_le_prod {lam : Cardinal.{u}} (hlam : lam ∈ pcf X) :
    lam ≤ Cardinal.prod (fun i => #(X i)) := by
  rcases hlam with ⟨D, _, hmin⟩
  have huniv : IsCofinalMod X D Set.univ := fun f => ⟨f, Set.mem_univ f, leMod_refl X D f⟩
  have hle := hmin Set.univ huniv
  rwa [Cardinal.mk_univ, Cardinal.mk_pi] at hle

lemma le_pcf_of_coord_cof_ge (μ : Cardinal.{u})
    (hμ : ∀ i (S : Set (X i)), #S < μ → ∃ y : X i, ∀ x ∈ S, x < y)
    {lam : Cardinal.{u}} (hlam : lam ∈ pcf X) :
    μ ≤ lam := by
  classical
  rcases hlam with ⟨D, ⟨C, hC_card, hC_cof⟩, _⟩
  by_contra hlt
  push Not at hlt
  have hC_lt : #C < μ := hC_card.symm ▸ hlt
  have hcoord_small : ∀ i : I, #((fun f : ∀ j, X j => f i) '' C) < μ := fun i =>
    lt_of_le_of_lt Cardinal.mk_image_le hC_lt
  let g : ∀ i, X i := fun i => Classical.choose (hμ i _ (hcoord_small i))
  have hg_gt : ∀ i (f : ∀ j, X j), f ∈ C → f i < g i := fun i f hf =>
    Classical.choose_spec (hμ i _ (hcoord_small i)) (f i) ⟨f, hf, rfl⟩
  rcases hC_cof g with ⟨f, hfC, hgf⟩
  have hfg : ltMod X D f g := by
    have heq : {i : I | f i < g i} = Set.univ := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact hg_gt i f hfC
    unfold ltMod
    rw [heq]
    exact Filter.univ_mem
  exact (ltMod_iff_not_leMod X D f g).mp hfg hgf

/-! ### Part 6: Global Cardinality Bound `#(pcf X) ≤ 2 ^ (2 ^ #I)` -/

lemma mk_pcf_le_double_exp :
    #(pcf X) ≤ Cardinal.lift.{u + 1, u} ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #I)) := by
  classical
  let toUlt : pcf X → ULift.{u + 1, u} (Ultrafilter I) := fun lam => ULift.up (Classical.choose lam.2)
  have htoUlt_inj : Function.Injective toUlt := by
    intro a b hab
    apply Subtype.ext
    have hab' : Classical.choose a.2 = Classical.choose b.2 := congrArg ULift.down hab
    have ha : HasTrueCof X (Classical.choose a.2) a.1 := Classical.choose_spec a.2
    have hb : HasTrueCof X (Classical.choose b.2) b.1 := Classical.choose_spec b.2
    rw [hab'] at ha
    exact hasTrueCof_unique X ha hb
  have h1 : #(pcf X) ≤ Cardinal.lift.{u + 1, u} #(Ultrafilter I) := by
    simpa [Cardinal.mk_uLift] using Cardinal.mk_le_of_injective htoUlt_inj
  let toSets : Ultrafilter I → Set (Set I) := fun D => {s : Set I | s ∈ D}
  have htoSets_inj : Function.Injective toSets := by
    intro D₁ D₂ heq
    apply Ultrafilter.ext
    intro s
    exact Set.ext_iff.mp heq s
  have h2 : #(Ultrafilter I) ≤ #(Set (Set I)) := Cardinal.mk_le_of_injective htoSets_inj
  have h3 : #(Set (Set I)) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #I) := by
    rw [Cardinal.mk_set, Cardinal.mk_set]
  have h23 : #(Ultrafilter I) ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #I) :=
    le_trans h2 (le_of_eq h3)
  exact le_trans h1 (Cardinal.lift_le.mpr h23)

end PCFProof

theorem main_proof :
    ∀ (I : Type u) (X : I → Type u) [∀ i, LinearOrder (X i)],
      (∀ D : Ultrafilter I,
        (∀ f, leMod X D f f) ∧
        (∀ f g h, leMod X D f g → leMod X D g h → leMod X D f h) ∧
        (∀ f g, leMod X D f g ∨ leMod X D g f) ∧
        (∀ f g, ltMod X D f g ↔ ¬ leMod X D g f) ∧
        (∀ f g, eqMod X D f g ↔ leMod X D f g ∧ leMod X D g f)) ∧
      (∀ D : Ultrafilter I, ∃! κ : Cardinal.{u}, HasTrueCof X D κ) ∧
      ((∀ i, Nonempty (X i)) → (∀ i (x : X i), ∃ y : X i, x < y) →
        ∀ lam ∈ pcf X, aleph0 ≤ lam ∧ IsSumRegular lam) ∧
      ((∀ i, Nonempty (X i)) →
        ∀ (i₀ : I) (κ : Cardinal.{u}), HasOrderCof (Y := X i₀) κ → κ ∈ pcf X) ∧
      (∀ lam ∈ pcf X, lam ≤ Cardinal.prod (fun i => #(X i))) ∧
      (∀ (μ : Cardinal.{u}),
        (∀ i (S : Set (X i)), #S < μ → ∃ y : X i, ∀ x ∈ S, x < y) →
        ∀ lam ∈ pcf X, μ ≤ lam) ∧
      #(pcf X) ≤ Cardinal.lift.{u + 1, u} ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #I)) := by
  intro I X _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D
    exact ⟨leMod_refl X D, fun f g h => leMod_trans X D, leMod_total X D,
      ltMod_iff_not_leMod X D, eqMod_iff X D⟩
  · exact exists_unique_hasTrueCof X
  · intro hne hnomax lam hlam
    exact ⟨pcf_aleph0_le X hne hnomax hlam, pcf_isSumRegular X hlam⟩
  · intro hne i₀ κ hκ
    exact mem_pcf_of_hasOrderCof X hne i₀ hκ
  · intro lam hlam
    exact pcf_le_prod X hlam
  · intro μ hμ lam hlam
    exact le_pcf_of_coord_cof_ge X μ hμ hlam
  · exact mk_pcf_le_double_exp X

end OMA.P_mo_178833

theorem OMA.solution : type_of% @OMA.S_mo_178833.main :=
  OMA.P_mo_178833.main_proof
