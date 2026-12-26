import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

-- Credit: @bigdegenenergy
open OMA.S_mo_106971
open scoped Topology unitInterval Classical

namespace OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H2

noncomputable section

private abbrev PathSpace (X : Type) [TopologicalSpace X] (x0 : X) : Type :=
  {γ : C(I, X) // γ 0 = x0}

private abbrev LoopSpace (X : Type) [TopologicalSpace X] (x0 : X) : Type :=
  {γ : C(I, X) // γ 0 = x0 ∧ γ 1 = x0}

private abbrev SingCells (Y : Type) [TopologicalSpace Y] : Type :=
  Σ k : ℕ, Σ _ : C(Delta k, Y), Delta k

private abbrev SingRel (Y : Type) [TopologicalSpace Y] (a b : SingCells Y) : Prop :=
  ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : C(Delta k, Y)) (t : Delta m),
    a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
    b = ⟨k, u, stdSimplex.map f t⟩

private def t0 : Delta 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

private def pEnd {X : Type} [TopologicalSpace X] (x0 : X) : C(PathSpace X x0, X) :=
  ⟨fun γ => γ.val 1, (continuous_eval_const (1 : I)).comp continuous_subtype_val⟩

private def iΩ {X : Type} [TopologicalSpace X] (x0 : X) : C(LoopSpace X x0, PathSpace X x0) :=
  ⟨fun γ => ⟨γ.val, γ.property.1⟩, continuous_subtype_val.subtype_mk _⟩

private def liftMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (φ : C(A, B)) :
    C(Quot (SingRel A), Quot (SingRel B)) :=
  ⟨Quot.map (fun c => ⟨c.1, φ.comp c.2.1, c.2.2⟩) (by
    rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
    exact ⟨m, k, f, φ.comp u, t, rfl, rfl⟩),
    continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
      change Continuous fun t : Delta k => (⟨k, φ.comp u, t⟩ : SingCells B)
      exact continuous_sigmaMk.comp (continuous_sigmaMk (i := φ.comp u)))⟩

private lemma map_const_zero {k : ℕ} (s : Delta k) :
    stdSimplex.map (⟨fun _ : Fin (k + 1) => (0 : Fin 1), fun _ _ _ => le_rfl⟩ : Fin (k + 1) →o Fin 1) s = t0 := by
  apply Subtype.ext
  ext i
  rw [Fin.eq_zero i]
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (k + 1) => (0 : Fin 1)) s.val 0 = 1
  rw [FunOnFinite.linearMap_apply_apply]
  simpa using s.property.2

private lemma quot_const_eq {Y : Type} [TopologicalSpace Y] (y0 : Y) {k : ℕ} (w : Delta k) :
    Quot.mk (SingRel Y) ⟨k, ContinuousMap.const _ y0, w⟩ =
      Quot.mk (SingRel Y) ⟨0, ContinuousMap.const _ y0, t0⟩ := by
  let c0 : Fin (k + 1) →o Fin 1 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  refine Quot.sound ⟨k, 0, c0, ContinuousMap.const _ y0, w, ?_, ?_⟩
  · exact congrArg (fun u' : C(Delta k, Y) => (⟨k, u', w⟩ : SingCells Y))
      (ContinuousMap.ext fun _ => rfl)
  · rw [map_const_zero]

private def GoodX {X : Type} [TopologicalSpace X] (x0 : X) (c : SingCells X) : Prop :=
  ∀ y : Delta c.1, (∀ i : Fin (c.1 + 1), c.2.2.val i = 0 → y.val i = 0) → c.2.1 y = x0

private lemma map_apply_eq_zero_iff {m k : ℕ} (f : Fin (m + 1) →o Fin (k + 1)) (t : Delta m)
    (j : Fin (k + 1)) :
    (stdSimplex.map f t).val j = 0 ↔ ∀ i : Fin (m + 1), f i = j → t.val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ f t.val j = 0 ↔ _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => t.property.1 i)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma goodX_iff_of_rel {X : Type} [TopologicalSpace X] (x0 : X)
    {a b : SingCells X} (hab : SingRel X a b) : GoodX x0 a ↔ GoodX x0 b := by
  classical
  rcases hab with ⟨m, k, f, u, t, rfl, rfl⟩
  constructor
  · intro ha y hy
    have hpre : ∀ j : Fin (k + 1), y.val j ≠ 0 → ∃ i : Fin (m + 1), f i = j ∧ t.val i ≠ 0 := by
      intro j hj
      by_contra hnone
      push_neg at hnone
      have h0 : (stdSimplex.map f t).val j = 0 := (map_apply_eq_zero_iff f t j).mpr hnone
      exact hj (hy j h0)
    let pick (j : Fin (k + 1)) : Option (Fin (m + 1)) :=
      if h : y.val j ≠ 0 then some (hpre j h).choose else none
    let zFun : Fin (m + 1) → ℝ := fun i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => pick j = some i), y.val j
    have hz_nonneg : ∀ i, 0 ≤ zFun i := fun i =>
      Finset.sum_nonneg fun j _ => y.property.1 j
    have hz_sum : ∑ i : Fin (m + 1), zFun i = 1 := by
      have h1 : ∑ i : Fin (m + 1), zFun i =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => y.val j ≠ 0), y.val j := by
        unfold zFun
        rw [← Finset.sum_biUnion]
        · congr 1; ext j
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨i, hi⟩
            by_contra h0
            dsimp [pick] at hi
            rw [dif_neg (not_not.mpr h0)] at hi
            cases hi
          · intro hj
            exact ⟨(hpre j hj).choose, dif_pos hj⟩
        · intro i1 _ i2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          exact hne (Option.some.inj (hj1.symm.trans hj2))
      rw [h1]
      have hsplit : ∑ j : Fin (k + 1), y.val j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => y.val j ≠ 0), y.val j := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        exact hj
      rw [← hsplit, y.property.2]
    let z : Delta m := ⟨zFun, hz_nonneg, hz_sum⟩
    have hz_supp : ∀ i : Fin (m + 1), t.val i = 0 → z.val i = 0 := by
      intro i hi
      dsimp [z, zFun]
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hy0 : y.val j = 0
      · exact hy0
      · dsimp [pick] at hj
        rw [dif_pos hy0] at hj
        have hne := (hpre j hy0).choose_spec.2
        rw [Option.some.inj hj] at hne
        exact absurd hi hne
    have hmapz : stdSimplex.map f z = y := by
      apply Subtype.ext; ext j
      change FunOnFinite.linearMap ℝ ℝ f zFun j = y.val j
      rw [FunOnFinite.linearMap_apply_apply]
      unfold zFun
      rw [← Finset.sum_biUnion]
      · by_cases hy0 : y.val j = 0
        · rw [hy0]
          apply Finset.sum_eq_zero; intro j' hj'
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
          rcases hj' with ⟨i, hfi, hpick⟩
          by_cases hy' : y.val j' = 0
          · exact hy'
          · dsimp [pick] at hpick
            rw [dif_pos hy'] at hpick
            have hfj' := (hpre j' hy').choose_spec.1
            rw [Option.some.inj hpick, hfi] at hfj'
            subst hfj'
            exact hy0
        · have hfilt : (Finset.univ.filter (fun i : Fin (m + 1) => f i = j)).biUnion
              (fun i => Finset.univ.filter (fun j' : Fin (k + 1) => pick j' = some i)) = {j} := by
            ext j'
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨i, hfi, hpick⟩
              by_cases hy' : y.val j' = 0
              · dsimp [pick] at hpick
                rw [dif_neg (not_not.mpr hy')] at hpick
                cases hpick
              · dsimp [pick] at hpick
                rw [dif_pos hy'] at hpick
                have hfj' := (hpre j' hy').choose_spec.1
                rw [Option.some.inj hpick, hfi] at hfj'
                exact hfj'.symm
            · rintro rfl
              exact ⟨(hpre j' hy0).choose, (hpre j' hy0).choose_spec.1, dif_pos hy0⟩
          rw [hfilt, Finset.sum_singleton]
      · intro i1 _ i2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro j' hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        exact hne (Option.some.inj (hj1.symm.trans hj2))
    have hval := ha z hz_supp
    change u (stdSimplex.map f z) = x0 at hval
    rwa [hmapz] at hval
  · intro hb z hz
    change u (stdSimplex.map f z) = x0
    apply hb (stdSimplex.map f z)
    intro j hj
    rw [map_apply_eq_zero_iff] at hj ⊢
    intro i hfi
    exact hz i (hj i hfi)

private def goodXQuot {X : Type} [TopologicalSpace X] (x0 : X) : Quot (SingRel X) → Prop :=
  Quot.lift (GoodX x0) (fun _ _ h => propext (goodX_iff_of_rel x0 h))

private lemma goodX_of_eq_base {X : Type} [TopologicalSpace X] (x0 : X) (c : SingCells X)
    (h : Quot.mk (SingRel X) c = Quot.mk (SingRel X) ⟨0, ContinuousMap.const _ x0, t0⟩) :
    GoodX x0 c := by
  have h1 : goodXQuot x0 (Quot.mk (SingRel X) c) =
      goodXQuot x0 (Quot.mk (SingRel X) ⟨0, ContinuousMap.const _ x0, t0⟩) := congrArg _ h
  have hbase : GoodX x0 ⟨0, ContinuousMap.const _ x0, t0⟩ := fun _ _ => rfl
  exact h1.mpr hbase

private def GoodP {X : Type} [TopologicalSpace X] (x0 : X) (c : SingCells (PathSpace X x0)) : Prop :=
  GoodX x0 ⟨c.1, (pEnd x0).comp c.2.1, c.2.2⟩

private lemma goodP_of_fiber {X : Type} [TopologicalSpace X] (x0 : X) (c : SingCells (PathSpace X x0))
    (h : liftMap (pEnd x0) (Quot.mk (SingRel (PathSpace X x0)) c) =
      Quot.mk (SingRel X) ⟨0, ContinuousMap.const _ x0, t0⟩) :
    GoodP x0 c :=
  goodX_of_eq_base x0 ⟨c.1, (pEnd x0).comp c.2.1, c.2.2⟩ h

private def suppFinset {k : ℕ} (t : Delta k) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun i : Fin (k + 1) => t.val i ≠ 0)

private lemma suppFinset_nonempty {k : ℕ} (t : Delta k) : (suppFinset t).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 : ∀ i : Fin (k + 1), t.val i = 0 := by
    intro i
    by_contra hne
    have hmem : i ∈ suppFinset t := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  have hsum := t.property.2
  simp [h0] at hsum

private def restrictDelta {k : ℕ} (J : Finset (Fin (k + 1))) (hJ : J.Nonempty)
    (t : Delta k) (ht : ∀ i : Fin (k + 1), i ∉ J → t.val i = 0) : Delta (J.card - 1) :=
  let hm : J.card = (J.card - 1) + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hJ)).symm
  let emb : Fin ((J.card - 1) + 1) ↪o Fin (k + 1) := J.orderEmbOfFin hm
  ⟨fun a => t.val (emb a), fun a => t.property.1 _, by
    have hsum1 : ∑ a : Fin ((J.card - 1) + 1), t.val (emb a) = ∑ i ∈ J, t.val i := by
      refine Finset.sum_bij (fun a _ => emb a) (fun a _ => Finset.orderEmbOfFin_mem J hm a)
        (fun _ _ _ _ h => emb.injective h) (fun i hi => by
          have hmem : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
          rcases hmem with ⟨a, rfl⟩; exact ⟨a, Finset.mem_univ a, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum1]
    have hsum2 : ∑ i ∈ J, t.val i = ∑ i : Fin (k + 1), t.val i := by
      apply Finset.sum_subset (Finset.subset_univ J)
      intro i _ hi
      exact ht i hi
    rw [hsum2, t.property.2]⟩

private lemma map_emb_restrictDelta {k : ℕ} (J : Finset (Fin (k + 1))) (hJ : J.Nonempty)
    (t : Delta k) (ht : ∀ i : Fin (k + 1), i ∉ J → t.val i = 0) :
    stdSimplex.map (J.orderEmbOfFin (Nat.sub_add_cancel (Finset.Nonempty.card_pos hJ)).symm).toOrderHom
      (restrictDelta J hJ t ht) = t := by
  let hm : J.card = (J.card - 1) + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hJ)).symm
  let emb := J.orderEmbOfFin hm
  apply Subtype.ext; ext i
  change FunOnFinite.linearMap ℝ ℝ emb (fun a => t.val (emb a)) i = t.val i
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hi : i ∈ J
  · have hmem : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
    rcases hmem with ⟨a, rfl⟩
    have hfilt : Finset.univ.filter (fun x => emb x = emb a) = {a} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact emb.injective.eq_iff
    rw [hfilt, Finset.sum_singleton]
  · rw [ht i hi]
    apply Finset.sum_eq_zero; intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hmem : emb a ∈ J := Finset.orderEmbOfFin_mem J hm a
    rw [ha] at hmem
    exact absurd hmem hi

private def restrictLoop {X : Type} [TopologicalSpace X] (x0 : X) {k : ℕ}
    (u : C(Delta k, PathSpace X x0)) (J : Finset (Fin (k + 1))) (hJ : J.Nonempty)
    (hgood : ∀ y : Delta k, (∀ i, i ∉ J → y.val i = 0) → pEnd x0 (u y) = x0) :
    C(Delta (J.card - 1), LoopSpace X x0) :=
  let hm : J.card = (J.card - 1) + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hJ)).symm
  let emb := J.orderEmbOfFin hm
  ⟨fun w => ⟨(u (stdSimplex.map emb.toOrderHom w)).val,
    (u (stdSimplex.map emb.toOrderHom w)).property,
    hgood (stdSimplex.map emb.toOrderHom w) (fun i hi => by
      rw [map_apply_eq_zero_iff]
      intro a ha
      have hmem : emb a ∈ J := Finset.orderEmbOfFin_mem J hm a
      have ha' : emb a = i := ha
      rw [ha'] at hmem
      exact absurd hmem hi)⟩,
    (continuous_subtype_val.comp (u.continuous.comp (stdSimplex.continuous_map emb.toOrderHom))).subtype_mk _⟩

private lemma liftMap_iΩ_restrict {X : Type} [TopologicalSpace X] (x0 : X) {k : ℕ}
    (u : C(Delta k, PathSpace X x0)) (J : Finset (Fin (k + 1))) (hJ : J.Nonempty)
    (hgood : ∀ y : Delta k, (∀ i, i ∉ J → y.val i = 0) → pEnd x0 (u y) = x0)
    (t : Delta k) (ht : ∀ i, i ∉ J → t.val i = 0) :
    liftMap (iΩ x0) (Quot.mk (SingRel (LoopSpace X x0))
      ⟨J.card - 1, restrictLoop x0 u J hJ hgood, restrictDelta J hJ t ht⟩) =
      Quot.mk (SingRel (PathSpace X x0)) ⟨k, u, t⟩ := by
  let hm : J.card = (J.card - 1) + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hJ)).symm
  let emb := J.orderEmbOfFin hm
  have hu : (iΩ x0).comp (restrictLoop x0 u J hJ hgood) =
      ⟨fun w => u (stdSimplex.map emb.toOrderHom w), u.continuous.comp (stdSimplex.continuous_map emb.toOrderHom)⟩ := by
    apply ContinuousMap.ext; intro w; apply Subtype.ext; rfl
  change Quot.mk (SingRel (PathSpace X x0)) ⟨J.card - 1, (iΩ x0).comp (restrictLoop x0 u J hJ hgood),
    restrictDelta J hJ t ht⟩ = Quot.mk (SingRel (PathSpace X x0)) ⟨k, u, t⟩
  rw [hu]
  refine (Quot.sound ⟨J.card - 1, k, emb.toOrderHom, u, restrictDelta J hJ t ht, rfl, rfl⟩).trans ?_
  exact congrArg (fun y => Quot.mk (SingRel (PathSpace X x0)) ⟨k, u, y⟩) (map_emb_restrictDelta J hJ t ht)

private def toLoopCell {X : Type} [TopologicalSpace X] (x0 : X)
    (c : SingCells (PathSpace X x0)) (hc : GoodP x0 c) : Quot (SingRel (LoopSpace X x0)) :=
  Quot.mk (SingRel (LoopSpace X x0))
    ⟨(suppFinset c.2.2).card - 1,
     restrictLoop x0 c.2.1 (suppFinset c.2.2) (suppFinset_nonempty c.2.2)
       (fun y hy => hc y (fun i hi => hy i (by dsimp only at hi; simp [suppFinset, hi]))),
     restrictDelta (suppFinset c.2.2) (suppFinset_nonempty c.2.2) c.2.2
       (fun i hi => by simp only [suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi)⟩

private lemma toLoopCell_respects {X : Type} [TopologicalSpace X] (x0 : X)
    {a b : SingCells (PathSpace X x0)} (hab : SingRel (PathSpace X x0) a b)
    (ha : GoodP x0 a) (hb : GoodP x0 b) :
    toLoopCell x0 a ha = toLoopCell x0 b hb := by
  classical
  rcases hab with ⟨m0, k0, f, u, t, rfl, rfl⟩
  let Ja := suppFinset t
  let Jb := suppFinset (stdSimplex.map f t)
  have hJa : Ja.Nonempty := suppFinset_nonempty t
  have hJb : Jb.Nonempty := suppFinset_nonempty (stdSimplex.map f t)
  let ma := Ja.card - 1
  let mb := Jb.card - 1
  have hma : Ja.card = ma + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hJa)).symm
  have hmb : Jb.card = mb + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hJb)).symm
  let emba : Fin (ma + 1) ↪o Fin (m0 + 1) := Ja.orderEmbOfFin hma
  let embb : Fin (mb + 1) ↪o Fin (k0 + 1) := Jb.orderEmbOfFin hmb
  have hmaps : ∀ x : Fin (ma + 1), f (emba x) ∈ Jb := by
    intro x
    have hx : emba x ∈ Ja := Finset.orderEmbOfFin_mem Ja hma x
    simp only [Ja, Jb, suppFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro h0
    exact hx ((map_apply_eq_zero_iff f t (f (emba x))).mp h0 (emba x) rfl)
  have hex : ∀ x : Fin (ma + 1), ∃ y : Fin (mb + 1), embb y = f (emba x) := by
    intro x
    have hmem : f (emba x) ∈ Set.range embb := by rw [Finset.range_orderEmbOfFin]; exact hmaps x
    exact hmem
  let f' : Fin (ma + 1) →o Fin (mb + 1) :=
    ⟨fun x => (hex x).choose, by
      intro x1 x2 hx
      rw [← embb.le_iff_le, (hex x1).choose_spec, (hex x2).choose_spec]
      exact f.monotone (emba.monotone hx)⟩
  have hf'_comm : ∀ x : Fin (ma + 1), embb (f' x) = f (emba x) := fun x => (hex x).choose_spec
  have hcomp_map : ∀ w : Delta ma,
      stdSimplex.map embb.toOrderHom (stdSimplex.map f' w) =
      stdSimplex.map f (stdSimplex.map emba.toOrderHom w) := by
    intro w
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    congr 1; funext x; exact hf'_comm x
  let ta := restrictDelta Ja hJa t (fun i hi => by
    simp only [Ja, suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi)
  let tb := restrictDelta Jb hJb (stdSimplex.map f t) (fun i hi => by
    simp only [Jb, suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi)
  have hmap_t : stdSimplex.map f' ta = tb := by
    apply Subtype.ext; ext y
    change FunOnFinite.linearMap ℝ ℝ f' (fun x => t.val (emba x)) y =
      FunOnFinite.linearMap ℝ ℝ f t.val (embb y)
    rw [FunOnFinite.linearMap_apply_apply, FunOnFinite.linearMap_apply_apply]
    have hrhs : ∑ i ∈ Finset.univ.filter (fun i : Fin (m0 + 1) => f i = embb y), t.val i =
        ∑ i ∈ Ja.filter (fun i : Fin (m0 + 1) => f i = embb y), t.val i := by
      symm
      apply Finset.sum_subset
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      · intro i hi hni
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hni
        have hnotJa : i ∉ Ja := fun h => hni ⟨h, hi⟩
        simp only [Ja, suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotJa
        exact hnotJa
    rw [hrhs]
    refine Finset.sum_bij (fun x _ => emba x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨Finset.orderEmbOfFin_mem Ja hma x, (hf'_comm x).symm.trans (congrArg embb hx)⟩
    · intro x1 _ x2 _ h; exact emba.injective h
    · intro i hi
      simp only [Finset.mem_filter] at hi
      have hmem : i ∈ Set.range emba := by rw [Finset.range_orderEmbOfFin]; exact hi.1
      rcases hmem with ⟨x, rfl⟩
      refine ⟨x, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact embb.injective ((hf'_comm x).trans hi.2)
    · intro _ _; rfl
  let ub := restrictLoop x0 u Jb hJb (fun y hy => hb y (fun i hi => hy i (by dsimp only at hi; simp [Jb, suppFinset, hi])))
  let ua := restrictLoop x0 ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩
    Ja hJa (fun y hy => ha y (fun i hi => hy i (by dsimp only at hi; simp [Ja, suppFinset, hi])))
  have hua : ua = ⟨fun w => ub (stdSimplex.map f' w), ub.continuous.comp (stdSimplex.continuous_map f')⟩ := by
    apply ContinuousMap.ext; intro w; apply Subtype.ext
    change (u (stdSimplex.map f (stdSimplex.map emba.toOrderHom w))).val =
      (u (stdSimplex.map embb.toOrderHom (stdSimplex.map f' w))).val
    rw [hcomp_map w]
  unfold toLoopCell
  change Quot.mk (SingRel (LoopSpace X x0)) ⟨ma, ua, ta⟩ = Quot.mk (SingRel (LoopSpace X x0)) ⟨mb, ub, tb⟩
  rw [hua, ← hmap_t]
  exact Quot.sound ⟨ma, mb, f', ub, ta, rfl, rfl⟩

private def toLoopFiber {X : Type} [TopologicalSpace X] (x0 : X) :
    {z : Quot (SingRel (PathSpace X x0)) //
      liftMap (pEnd x0) z = Quot.mk (SingRel X) ⟨0, ContinuousMap.const _ x0, t0⟩} →
    Quot (SingRel (LoopSpace X x0)) :=
  fun z =>
    Quot.lift (fun c => if h : GoodP x0 c then toLoopCell x0 c h
      else Quot.mk (SingRel (LoopSpace X x0)) ⟨0, ContinuousMap.const _ ⟨ContinuousMap.const I x0, rfl, rfl⟩, t0⟩)
      (by
        intro a b hab
        have hiff : GoodP x0 a ↔ GoodP x0 b :=
          goodX_iff_of_rel x0 (by
            rcases hab with ⟨m, k, f, u, t, rfl, rfl⟩
            exact ⟨m, k, f, (pEnd x0).comp u, t, rfl, rfl⟩)
        by_cases ha : GoodP x0 a
        · have hb : GoodP x0 b := hiff.mp ha
          rw [dif_pos ha, dif_pos hb]
          exact toLoopCell_respects x0 hab ha hb
        · have hb : ¬ GoodP x0 b := fun h => ha (hiff.mpr h)
          rw [dif_neg ha, dif_neg hb])
      z.val

private lemma liftMap_pEnd_iΩ {X : Type} [TopologicalSpace X] (x0 : X)
    (z : Quot (SingRel (LoopSpace X x0))) :
    liftMap (pEnd x0) (liftMap (iΩ x0) z) =
      Quot.mk (SingRel X) ⟨0, ContinuousMap.const _ x0, t0⟩ := by
  refine Quot.inductionOn z fun c => ?_
  rcases c with ⟨k, u, t⟩
  have hu : (pEnd x0).comp ((iΩ x0).comp u) = ContinuousMap.const _ x0 :=
    ContinuousMap.ext fun y => (u y).property.2
  change Quot.mk (SingRel X) ⟨k, (pEnd x0).comp ((iΩ x0).comp u), t⟩ = _
  rw [hu]
  exact quot_const_eq x0 t

private lemma toLoopFiber_left_inv {X : Type} [TopologicalSpace X] (x0 : X)
    (z : Quot (SingRel (LoopSpace X x0))) :
    toLoopFiber x0 ⟨liftMap (iΩ x0) z, liftMap_pEnd_iΩ x0 z⟩ = z := by
  refine Quot.inductionOn z fun c => ?_
  rcases c with ⟨k, u, t⟩
  have hgood : GoodP x0 ⟨k, (iΩ x0).comp u, t⟩ := fun y _ => (u y).property.2
  change (if h : GoodP x0 ⟨k, (iΩ x0).comp u, t⟩ then toLoopCell x0 ⟨k, (iΩ x0).comp u, t⟩ h else _) = _
  rw [dif_pos hgood]
  unfold toLoopCell
  let J := suppFinset t
  have hJ : J.Nonempty := suppFinset_nonempty t
  let hm : J.card = (J.card - 1) + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hJ)).symm
  let emb := J.orderEmbOfFin hm
  let tJ := restrictDelta J hJ t (fun i hi => by
    simp only [J, suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi)
  have hu : restrictLoop x0 ((iΩ x0).comp u) J hJ
      (fun y hy => hgood y (fun i hi => hy i (by dsimp only at hi; simp [J, suppFinset, hi]))) =
      ⟨fun w => u (stdSimplex.map emb.toOrderHom w), u.continuous.comp (stdSimplex.continuous_map emb.toOrderHom)⟩ := by
    apply ContinuousMap.ext; intro w; apply Subtype.ext; rfl
  change Quot.mk (SingRel (LoopSpace X x0)) ⟨J.card - 1, _, tJ⟩ = Quot.mk (SingRel (LoopSpace X x0)) ⟨k, u, t⟩
  rw [hu]
  refine (Quot.sound ⟨J.card - 1, k, emb.toOrderHom, u, tJ, rfl, rfl⟩).trans ?_
  exact congrArg (fun y => Quot.mk (SingRel (LoopSpace X x0)) ⟨k, u, y⟩)
    (map_emb_restrictDelta J hJ t (fun i hi => by
      simp only [J, suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi))

private lemma toLoopFiber_right_inv {X : Type} [TopologicalSpace X] (x0 : X)
    (z : {z : Quot (SingRel (PathSpace X x0)) //
      liftMap (pEnd x0) z = Quot.mk (SingRel X) ⟨0, ContinuousMap.const _ x0, t0⟩}) :
    (⟨liftMap (iΩ x0) (toLoopFiber x0 z), liftMap_pEnd_iΩ x0 _⟩ :
      {z : Quot (SingRel (PathSpace X x0)) //
        liftMap (pEnd x0) z = Quot.mk (SingRel X) ⟨0, ContinuousMap.const _ x0, t0⟩}) = z := by
  apply Subtype.ext
  rcases z with ⟨z, hz⟩
  revert hz
  refine Quot.inductionOn z fun c hz => ?_
  have hgood : GoodP x0 c := goodP_of_fiber x0 c hz
  change liftMap (iΩ x0) (if h : GoodP x0 c then toLoopCell x0 c h else _) = Quot.mk (SingRel (PathSpace X x0)) c
  rw [dif_pos hgood]
  exact liftMap_iΩ_restrict x0 c.2.1 (suppFinset c.2.2) (suppFinset_nonempty c.2.2)
    (fun y hy => hgood y (fun i hi => hy i (by dsimp only at hi; simp [suppFinset, hi]))) c.2.2
    (fun i hi => by simp only [suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi)

private lemma liftMap_iΩ_injective {X : Type} [TopologicalSpace X] (x0 : X) :
    Function.Injective (liftMap (iΩ x0)) := by
  intro a b hab
  have h1 := toLoopFiber_left_inv x0 a
  have h2 := toLoopFiber_left_inv x0 b
  rw [← h1, ← h2]
  congr 1
  exact Subtype.ext hab

private lemma isClosed_image_liftMap_iΩ {X : Type} [TopologicalSpace X] (x0 : X)
    (C : Set (Quot (SingRel (LoopSpace X x0)))) (hC : IsClosed C) :
    IsClosed (liftMap (iΩ x0) '' C) := by
  classical
  rw [isClosed_coinduced, isClosed_sigma_iff]
  intro k
  rw [isClosed_sigma_iff]
  intro u
  let A : Set (Delta k) := {t | Quot.mk (SingRel (PathSpace X x0)) ⟨k, u, t⟩ ∈ liftMap (iΩ x0) '' C}
  change IsClosed A
  let GoodJ (J : Finset (Fin (k + 1))) : Prop :=
    J.Nonempty ∧ ∀ y : Delta k, (∀ i, i ∉ J → y.val i = 0) → pEnd x0 (u y) = x0
  let B (J : Finset (Fin (k + 1))) : Set (Delta k) :=
    if hJ : GoodJ J then
      {t | ∃ ht : ∀ i, i ∉ J → t.val i = 0,
        Quot.mk (SingRel (LoopSpace X x0))
          ⟨J.card - 1, restrictLoop x0 u J hJ.1 hJ.2, restrictDelta J hJ.1 t ht⟩ ∈ C}
    else ∅
  have hB_closed : ∀ J : Finset (Fin (k + 1)), IsClosed (B J) := by
    intro J
    dsimp only [B]
    split_ifs with hJ
    · let FJ : Set (Delta k) := {t | ∀ i, i ∉ J → t.val i = 0}
      have hFJ_closed : IsClosed FJ := by
        have heq : FJ = ⋂ i ∈ (Finset.univ \ J), {t : Delta k | t.val i = 0} := by
          ext t; simp [FJ]
        rw [heq]
        refine isClosed_biInter fun i _ => isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
      let rJ : C(FJ, Delta (J.card - 1)) :=
        ⟨fun t => restrictDelta J hJ.1 t.1 t.2, by
          refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
          exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)⟩
      let mJ : C(FJ, Quot (SingRel (LoopSpace X x0))) :=
        ⟨fun t => Quot.mk (SingRel (LoopSpace X x0)) ⟨J.card - 1, restrictLoop x0 u J hJ.1 hJ.2, rJ t⟩,
          continuous_quot_mk.comp (continuous_sigmaMk.comp
            ((continuous_sigmaMk (i := restrictLoop x0 u J hJ.1 hJ.2)).comp rJ.continuous))⟩
      have hpre_closed : IsClosed (mJ ⁻¹' C) := hC.preimage mJ.continuous
      have hval_closed : IsClosed ((Subtype.val : FJ → Delta k) '' (mJ ⁻¹' C)) :=
        hFJ_closed.isClosedMap_subtype_val _ hpre_closed
      have hset_eq : (Subtype.val : FJ → Delta k) '' (mJ ⁻¹' C) =
          {t | ∃ ht : ∀ i, i ∉ J → t.val i = 0,
            Quot.mk (SingRel (LoopSpace X x0))
              ⟨J.card - 1, restrictLoop x0 u J hJ.1 hJ.2, restrictDelta J hJ.1 t ht⟩ ∈ C} := by
        ext t
        constructor
        · rintro ⟨⟨t', ht'⟩, hmem, rfl⟩; exact ⟨ht', hmem⟩
        · rintro ⟨ht', hmem⟩; exact ⟨⟨t, ht'⟩, hmem, rfl⟩
      rwa [← hset_eq]
    · exact isClosed_empty
  have hA_eq : A = ⋃ J : Finset (Fin (k + 1)), B J := by
    ext t
    simp only [Set.mem_iUnion, A, Set.mem_setOf_eq]
    constructor
    · rintro ⟨z, hzC, hzEq⟩
      have hfib : liftMap (pEnd x0) (Quot.mk (SingRel (PathSpace X x0)) ⟨k, u, t⟩) =
          Quot.mk (SingRel X) ⟨0, ContinuousMap.const _ x0, t0⟩ := by
        rw [← hzEq]; exact liftMap_pEnd_iΩ x0 z
      have hgood : GoodP x0 ⟨k, u, t⟩ := goodP_of_fiber x0 ⟨k, u, t⟩ hfib
      let J := suppFinset t
      have hJ : GoodJ J := ⟨suppFinset_nonempty t, fun y hy => hgood y (fun i hi => hy i (by dsimp only at hi; simp [J, suppFinset, hi]))⟩
      refine ⟨J, ?_⟩
      dsimp only [B]
      rw [dif_pos hJ]
      have ht : ∀ i, i ∉ J → t.val i = 0 := fun i hi => by
        simp only [J, suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
      refine ⟨ht, ?_⟩
      have hlift_eq : liftMap (iΩ x0) (Quot.mk (SingRel (LoopSpace X x0))
          ⟨J.card - 1, restrictLoop x0 u J hJ.1 hJ.2, restrictDelta J hJ.1 t ht⟩) = liftMap (iΩ x0) z :=
        (liftMap_iΩ_restrict x0 u J hJ.1 hJ.2 t ht).trans hzEq.symm
      rw [liftMap_iΩ_injective x0 hlift_eq]
      exact hzC
    · rintro ⟨J, hmem⟩
      dsimp only [B] at hmem
      split_ifs at hmem with hJ
      · rcases hmem with ⟨ht, hCmem⟩
        exact ⟨_, hCmem, liftMap_iΩ_restrict x0 u J hJ.1 hJ.2 t ht⟩
      · exact False.elim hmem
  rw [hA_eq]
  exact isClosed_iUnion_of_finite hB_closed

private lemma continuous_toLoopFiber {X : Type} [TopologicalSpace X] (x0 : X) :
    Continuous (toLoopFiber x0) := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hcl := isClosed_image_liftMap_iΩ x0 C hC
  have hpre : toLoopFiber x0 ⁻¹' C = Subtype.val ⁻¹' (liftMap (iΩ x0) '' C) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hz
      refine ⟨toLoopFiber x0 z, hz, ?_⟩
      exact congrArg Subtype.val (toLoopFiber_right_inv x0 z)
    · rintro ⟨w, hw, heq⟩
      have hz_eq : z = ⟨liftMap (iΩ x0) w, liftMap_pEnd_iΩ x0 w⟩ := Subtype.ext heq.symm
      rw [hz_eq, toLoopFiber_left_inv x0 w]
      exact hw
  rw [hpre]
  exact hcl.preimage continuous_subtype_val

end

end OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1.H2
  dsimp only
  intro X _ x0
  refine ⟨{
    toFun := fun z => ⟨OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H2.liftMap
        (OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H2.iΩ x0) z,
      OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H2.liftMap_pEnd_iΩ x0 z⟩
    invFun := OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H2.toLoopFiber x0
    left_inv := OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H2.toLoopFiber_left_inv x0
    right_inv := OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H2.toLoopFiber_right_inv x0
    continuous_toFun :=
      (OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H2.liftMap
        (OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H2.iΩ x0)).continuous.subtype_mk _
    continuous_invFun := OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H2.continuous_toLoopFiber x0
  }, fun _ => rfl⟩
