import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @bigdegenenergy
open OMA.S_mo_106971
open scoped Topology unitInterval

namespace OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H1

noncomputable section

private abbrev PathSpace (X : Type) [TopologicalSpace X] (x0 : X) : Type :=
  {γ : C(I, X) // γ 0 = x0}

private abbrev SingCells (Y : Type) [TopologicalSpace Y] : Type :=
  Σ k : ℕ, Σ _ : C(Delta k, Y), Delta k

private abbrev SingRel (Y : Type) [TopologicalSpace Y] (a b : SingCells Y) : Prop :=
  ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : C(Delta k, Y)) (t : Delta m),
    a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
    b = ⟨k, u, stdSimplex.map f t⟩

private def t0 : Delta 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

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

private def scaleI (s r : I) : I :=
  ⟨(1 - (s : ℝ)) * (r : ℝ),
    ⟨mul_nonneg (sub_nonneg.mpr s.2.2) r.2.1,
     mul_le_one₀ (by linarith [s.2.1]) r.2.1 r.2.2⟩⟩

private lemma scaleI_zero_right (s : I) : scaleI s 0 = 0 := by
  apply Subtype.ext; change (1 - (s : ℝ)) * (0 : ℝ) = 0; ring

private lemma scaleI_zero_left (r : I) : scaleI 0 r = r := by
  apply Subtype.ext; change (1 - (0 : ℝ)) * (r : ℝ) = (r : ℝ); ring

private lemma scaleI_one_left (r : I) : scaleI 1 r = 0 := by
  apply Subtype.ext; change (1 - (1 : ℝ)) * (r : ℝ) = 0; ring

private def pathContract {X : Type} [TopologicalSpace X] (x0 : X) :
    C(I × PathSpace X x0, PathSpace X x0) :=
  ⟨fun p =>
    ⟨⟨fun r => p.2.val (scaleI p.1 r),
      p.2.val.continuous.comp (Continuous.subtype_mk
        (continuous_const.mul continuous_subtype_val) _)⟩,
      by
        change p.2.val (scaleI p.1 0) = x0
        rw [scaleI_zero_right]
        exact p.2.property⟩,
    Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ (by
      have heval : Continuous (fun q : C(I, X) × I => q.1 q.2) := continuous_eval
      refine heval.comp (f := fun q : (I × PathSpace X x0) × I => (q.1.2.val, scaleI q.1.1 q.2))
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk ?_)
      exact Continuous.subtype_mk
        ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd)) _)) _⟩

private lemma pathContract_zero {X : Type} [TopologicalSpace X] (x0 : X) (γ : PathSpace X x0) :
    pathContract x0 (0, γ) = γ := by
  apply Subtype.ext; apply ContinuousMap.ext; intro r
  change γ.val (scaleI 0 r) = γ.val r
  rw [scaleI_zero_left]

private lemma pathContract_one {X : Type} [TopologicalSpace X] (x0 : X) (γ : PathSpace X x0) :
    pathContract x0 (1, γ) = ⟨ContinuousMap.const I x0, rfl⟩ := by
  apply Subtype.ext; apply ContinuousMap.ext; intro r
  change γ.val (scaleI 1 r) = x0
  rw [scaleI_one_left]
  exact γ.property

private lemma pathContract_base {X : Type} [TopologicalSpace X] (x0 : X) (s : I) :
    pathContract x0 (s, ⟨ContinuousMap.const I x0, rfl⟩) = ⟨ContinuousMap.const I x0, rfl⟩ := by
  apply Subtype.ext; apply ContinuousMap.ext; intro r
  rfl

private def prismS {k : ℕ} (i : Fin (k + 1)) (w : Delta (k + 1)) : I :=
  ⟨∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.val < j.val), w.val j,
    ⟨Finset.sum_nonneg fun j _ => w.property.1 j,
     (Finset.sum_le_univ_sum_of_nonneg fun j => w.property.1 j).trans_eq w.property.2⟩⟩

private lemma continuous_prismS {k : ℕ} (i : Fin (k + 1)) : Continuous (prismS i) :=
  Continuous.subtype_mk
    (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val) _

private def prismPred {k : ℕ} (i : Fin (k + 1)) : Fin (k + 2) →o Fin (k + 1) :=
  ⟨fun j => if h : j.val ≤ i.val then ⟨j.val, Nat.lt_of_le_of_lt h i.isLt⟩
            else ⟨j.val - 1, by omega⟩,
   by
     intro a b hab
     change a.val ≤ b.val at hab
     simp only [Fin.le_iff_val_le_val]
     split_ifs <;> dsimp <;> omega⟩

private def prismMap {k : ℕ} (i : Fin (k + 1)) : C(Delta (k + 1), I × Delta k) :=
  ⟨fun w => (prismS i w, stdSimplex.map (prismPred i) w),
    (continuous_prismS i).prodMk (stdSimplex.continuous_map (prismPred i))⟩

private def prevSum {k : ℕ} (t : Delta k) (i : Fin (k + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val), t.val j

private def currSum {k : ℕ} (t : Delta k) (i : Fin (k + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val ≤ i.val), t.val j

private lemma continuous_prevSum {k : ℕ} (i : Fin (k + 1)) : Continuous (fun t : Delta k => prevSum t i) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val

private lemma continuous_currSum {k : ℕ} (i : Fin (k + 1)) : Continuous (fun t : Delta k => currSum t i) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val

private lemma currSum_eq_prevSum_add {k : ℕ} (t : Delta k) (i : Fin (k + 1)) :
    currSum t i = prevSum t i + t.val i := by
  unfold currSum prevSum
  have hfilt : Finset.univ.filter (fun j : Fin (k + 1) => j.val ≤ i.val) =
      insert i (Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val) := by
    simp
  rw [hfilt, Finset.sum_insert hnotmem, add_comm]

private lemma prevSum_zero {k : ℕ} (t : Delta k) : prevSum t 0 = 0 := by
  unfold prevSum
  apply Finset.sum_eq_zero
  intro j hj
  simp at hj

private lemma currSum_last {k : ℕ} (t : Delta k) : currSum t (Fin.last k) = 1 := by
  unfold currSum
  have hfilt : Finset.univ.filter (fun j : Fin (k + 1) => j.val ≤ (Fin.last k).val) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.val_last]
    omega
  rw [hfilt]
  exact t.property.2

private lemma prevSum_succ {k : ℕ} (t : Delta k) (i : Fin (k + 1)) (hi : i.val + 1 < k + 1) :
    prevSum t ⟨i.val + 1, hi⟩ = currSum t i := by
  unfold prevSum currSum
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private lemma currSum_mono {k : ℕ} (t : Delta k) {i j : Fin (k + 1)} (hij : i.val ≤ j.val) :
    currSum t i ≤ currSum t j := by
  unfold currSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => t.property.1 x)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  omega

private lemma currSum_le_prevSum {k : ℕ} (t : Delta k) {i j : Fin (k + 1)} (hij : i.val < j.val) :
    currSum t i ≤ prevSum t j := by
  unfold currSum prevSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => t.property.1 x)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  omega

private lemma exists_prism_slot {k : ℕ} (t : Delta k) (s : I) :
    ∃ i : Fin (k + 1), prevSum t i ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t i := by
  have hmem : ∃ n : ℕ, ∃ hn : n < k + 1, 1 - (s : ℝ) ≤ currSum t ⟨n, hn⟩ :=
    ⟨k, Nat.lt_succ_self k, by rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from rfl, currSum_last]; linarith [s.2.1]⟩
  classical
  let m := Nat.find hmem
  have hm_spec := Nat.find_spec hmem
  obtain ⟨hm_lt, hm_le⟩ := hm_spec
  refine ⟨⟨m, hm_lt⟩, ?_, hm_le⟩
  by_cases hm0 : m = 0
  · have hzero : (⟨m, hm_lt⟩ : Fin (k + 1)) = 0 := Fin.ext hm0
    rw [hzero, prevSum_zero]
    linarith [s.2.2]
  · have hlt : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos
    have hnot := Nat.find_min hmem hlt
    push Not at hnot
    have hprev := hnot (by omega)
    have hstep : prevSum t ⟨m, hm_lt⟩ = currSum t ⟨m - 1, by omega⟩ := by
      have heq : (⟨m, hm_lt⟩ : Fin (k + 1)) = ⟨(⟨m - 1, by omega⟩ : Fin (k + 1)).val + 1, by dsimp; omega⟩ := by
        ext; dsimp; omega
      rw [heq, prevSum_succ]
    rw [hstep]
    exact le_of_lt hprev

private def prismCoordsRaw {k : ℕ} (i : Fin (k + 1)) (t : Delta k) (s : I) (j : Fin (k + 2)) : ℝ :=
  if h1 : j.val < i.val then t.val ⟨j.val, by omega⟩
  else if h2 : j.val = i.val then (1 - (s : ℝ)) - prevSum t i
  else if h3 : j.val = i.val + 1 then currSum t i - (1 - (s : ℝ))
  else t.val ⟨j.val - 1, by omega⟩

private lemma prismCoordsRaw_sum {k : ℕ} (i : Fin (k + 1)) (t : Delta k) (s : I) :
    ∑ j : Fin (k + 2), prismCoordsRaw i t s j = 1 := by
  let j0 : Fin (k + 2) := ⟨i.val, by omega⟩
  let j1 : Fin (k + 2) := ⟨i.val + 1, by omega⟩
  have hj0_val : j0.val = i.val := rfl
  have hj1_val : j1.val = i.val + 1 := rfl
  have hjne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; rw [hj0_val, hj1_val] at this; omega
  have hsum : ∑ j : Fin (k + 2), prismCoordsRaw i t s j =
      prismCoordsRaw i t s j0 + prismCoordsRaw i t s j1 +
      ∑ j ∈ (Finset.univ.erase j1).erase j0, prismCoordsRaw i t s j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
    have hmem0 : j0 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j0⟩
    rw [← Finset.add_sum_erase _ _ hmem0]
    ring
  have hv0 : prismCoordsRaw i t s j0 = (1 - (s : ℝ)) - prevSum t i := by
    unfold prismCoordsRaw; rw [dif_neg (by rw [hj0_val]; omega), dif_pos hj0_val]
  have hv1 : prismCoordsRaw i t s j1 = currSum t i - (1 - (s : ℝ)) := by
    unfold prismCoordsRaw
    rw [dif_neg (by rw [hj1_val]; omega), dif_neg (by rw [hj1_val]; omega), dif_pos hj1_val]
  have hmid : prismCoordsRaw i t s j0 + prismCoordsRaw i t s j1 = t.val i := by
    rw [hv0, hv1, currSum_eq_prevSum_add]; ring
  have hrest : ∑ j ∈ (Finset.univ.erase j1).erase j0, prismCoordsRaw i t s j =
      ∑ m ∈ Finset.univ.erase i, t.val m := by
    refine Finset.sum_bij (fun j _ => if h : j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, hj0_val, hj1_val] at hj ⊢
      split_ifs <;> dsimp <;> omega
    · intro a ha b hb hab
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, hj0_val, hj1_val] at ha hb
      have hval := congrArg Fin.val hab
      ext
      split_ifs at hval <;> dsimp at hval <;> omega
    · intro m hm
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff] at hm
      by_cases hlt : m.val < i.val
      · refine ⟨⟨m.val, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, hj0_val, hj1_val]
          omega
        · ext; simp [hlt]
      · refine ⟨⟨m.val + 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, hj0_val, hj1_val]
          omega
        · ext; have hnot : ¬ (m.val + 1 < i.val) := by omega
          simp [hnot]
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, hj0_val, hj1_val] at hj
      unfold prismCoordsRaw
      by_cases h1 : j.val < i.val
      · rw [dif_pos h1, dif_pos h1]
      · rw [dif_neg h1, dif_neg hj.1, dif_neg hj.2, dif_neg h1]
  rw [hsum, hmid, hrest, Finset.add_sum_erase _ _ (Finset.mem_univ i), t.property.2]

private def prismCoords {k : ℕ} (i : Fin (k + 1)) (t : Delta k) (s : I)
    (h : prevSum t i ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t i) : Delta (k + 1) :=
  ⟨prismCoordsRaw i t s, by
    constructor
    · intro j
      unfold prismCoordsRaw
      split_ifs
      · exact t.property.1 _
      · linarith [h.1]
      · linarith [h.2]
      · exact t.property.1 _
    · exact prismCoordsRaw_sum i t s⟩

private def prismCell {X : Type} [TopologicalSpace X] (x0 : X) {k : ℕ}
    (u : C(Delta k, PathSpace X x0)) (i : Fin (k + 1)) : C(Delta (k + 1), PathSpace X x0) :=
  (pathContract x0).comp
    ((ContinuousMap.fst.comp (prismMap i)).prodMk (u.comp (ContinuousMap.snd.comp (prismMap i))))

private lemma prism_adj_eq {X : Type} [TopologicalSpace X] (x0 : X) {k : ℕ}
    (u : C(Delta k, PathSpace X x0)) (i : Fin (k + 1)) (hi : i.val + 1 < k + 1)
    (t : Delta k) (s : I)
    (h1 : prevSum t i ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t i)
    (h2 : prevSum t ⟨i.val + 1, hi⟩ ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t ⟨i.val + 1, hi⟩) :
    Quot.mk (SingRel (PathSpace X x0)) ⟨k + 1, prismCell x0 u i, prismCoords i t s h1⟩ =
      Quot.mk (SingRel (PathSpace X x0)) ⟨k + 1, prismCell x0 u ⟨i.val + 1, hi⟩, prismCoords ⟨i.val + 1, hi⟩ t s h2⟩ := by
  have heq_u : 1 - (s : ℝ) = currSum t i := by
    have hp := h2.1
    rw [prevSum_succ] at hp
    linarith [h1.2]
  let idx : Fin (k + 2) := ⟨i.val + 1, by omega⟩
  let face : Fin (k + 1) →o Fin (k + 2) := (Fin.succAboveOrderEmb idx).toOrderHom
  have hface_val : ∀ x : Fin (k + 1), (face x).val = if x.val ≤ i.val then x.val else x.val + 1 := by
    intro x
    change (idx.succAbove x).val = _
    by_cases hx : x.val ≤ i.val
    · have hlt : x.castSucc < idx := by rw [Fin.lt_def]; dsimp [idx]; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt, if_pos hx]; rfl
    · have hge : idx ≤ x.castSucc := by rw [Fin.le_iff_val_le_val]; dsimp [idx]; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hge, if_neg hx]; rfl
  have hmap_eq : ∀ w : Delta k,
      prismMap i (stdSimplex.map face w) = prismMap ⟨i.val + 1, hi⟩ (stdSimplex.map face w) := by
    intro w
    apply Prod.ext
    · apply Subtype.ext
      change ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.val < j.val),
          FunOnFinite.linearMap ℝ ℝ face w.val j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.val + 1 < j.val),
          FunOnFinite.linearMap ℝ ℝ face w.val j
      have hfilt : Finset.univ.filter (fun j : Fin (k + 2) => i.val < j.val) =
          insert idx (Finset.univ.filter (fun j : Fin (k + 2) => i.val + 1 < j.val)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
        omega
      have hnotmem : idx ∉ Finset.univ.filter (fun j : Fin (k + 2) => i.val + 1 < j.val) := by
        simp [idx]
      rw [hfilt, Finset.sum_insert hnotmem]
      have hzero : FunOnFinite.linearMap ℝ ℝ face w.val idx = 0 := by
        rw [FunOnFinite.linearMap_apply_apply]
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact absurd hx (idx.succAbove_ne x)
      rw [hzero, zero_add]
    · change stdSimplex.map (prismPred i) (stdSimplex.map face w) =
          stdSimplex.map (prismPred ⟨i.val + 1, hi⟩) (stdSimplex.map face w)
      rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
      congr 1
      ext x
      have hfx := hface_val x
      change (if h : (face x).val ≤ i.val then (⟨(face x).val, Nat.lt_of_le_of_lt h i.isLt⟩ : Fin (k + 1))
        else ⟨(face x).val - 1, by omega⟩).val =
        (if h : (face x).val ≤ i.val + 1 then (⟨(face x).val, Nat.lt_of_le_of_lt h hi⟩ : Fin (k + 1))
        else ⟨(face x).val - 1, by omega⟩).val
      by_cases hx : x.val ≤ i.val
      · rw [if_pos hx] at hfx
        rw [dif_pos (by omega), dif_pos (by omega)]
      · rw [if_neg hx] at hfx
        rw [dif_neg (by omega), dif_neg (by omega)]
  have hcoords : ∀ (j' : Fin (k + 1)) (h' : prevSum t j' ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t j'),
      (j' = i ∨ j' = ⟨i.val + 1, hi⟩) →
      stdSimplex.map face t = prismCoords j' t s h' := by
    intro j' h' hj'
    apply Subtype.ext; ext j
    change FunOnFinite.linearMap ℝ ℝ face t.val j = prismCoordsRaw j' t s j
    rw [FunOnFinite.linearMap_apply_apply]
    by_cases hjeq : j = idx
    · subst hjeq
      have hsum0 : ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) => face x = idx), t.val x = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact absurd hx (idx.succAbove_ne x)
      rw [hsum0]
      rcases hj' with hj_eq | hj_eq
      · rw [hj_eq]; unfold prismCoordsRaw
        have h1' : ¬ (idx.val < i.val) := by dsimp [idx]; omega
        have h2' : ¬ (idx.val = i.val) := by dsimp [idx]; omega
        rw [dif_neg h1', dif_neg h2', dif_pos rfl]; linarith
      · rw [hj_eq]; unfold prismCoordsRaw
        have h1' : ¬ (idx.val < (⟨i.val + 1, hi⟩ : Fin (k + 1)).val) := by dsimp [idx]; omega
        have h2' : idx.val = (⟨i.val + 1, hi⟩ : Fin (k + 1)).val := rfl
        rw [dif_neg h1', dif_pos h2', prevSum_succ]; linarith
    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hjeq
      have hfilt : Finset.univ.filter (fun y : Fin (k + 1) => face y = idx.succAbove x) = {x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact idx.succAbove_right_injective.eq_iff
      rw [hfilt, Finset.sum_singleton]
      have hfx := hface_val x
      change (idx.succAbove x).val = if x.val ≤ i.val then x.val else x.val + 1 at hfx
      rcases hj' with hj_eq | hj_eq
      · rw [hj_eq]; unfold prismCoordsRaw
        by_cases hxlt : x.val < i.val
        · rw [if_pos (le_of_lt hxlt)] at hfx
          have h1' : (idx.succAbove x).val < i.val := by omega
          rw [dif_pos h1']; exact congrArg t.val (Fin.ext (by dsimp; omega))
        · by_cases hxeq : x.val = i.val
          · rw [if_pos (le_of_eq hxeq)] at hfx
            have h1' : ¬ ((idx.succAbove x).val < i.val) := by omega
            have h2' : (idx.succAbove x).val = i.val := by omega
            rw [dif_neg h1', dif_pos h2', heq_u, currSum_eq_prevSum_add]
            have hxi : x = i := Fin.ext hxeq
            rw [hxi]; ring
          · rw [if_neg (by omega)] at hfx
            have h1' : ¬ ((idx.succAbove x).val < i.val) := by omega
            have h2' : ¬ ((idx.succAbove x).val = i.val) := by omega
            have h3' : ¬ ((idx.succAbove x).val = i.val + 1) := by omega
            rw [dif_neg h1', dif_neg h2', dif_neg h3']; exact congrArg t.val (Fin.ext (by dsimp; omega))
      · rw [hj_eq]; unfold prismCoordsRaw
        by_cases hxle : x.val ≤ i.val
        · rw [if_pos hxle] at hfx
          have h1' : (idx.succAbove x).val < (⟨i.val + 1, hi⟩ : Fin (k + 1)).val := by dsimp; omega
          rw [dif_pos h1']; exact congrArg t.val (Fin.ext (by dsimp; omega))
        · rw [if_neg hxle] at hfx
          by_cases hxeq : x.val = i.val + 1
          · have h1' : ¬ ((idx.succAbove x).val < (⟨i.val + 1, hi⟩ : Fin (k + 1)).val) := by dsimp; omega
            have h2' : ¬ ((idx.succAbove x).val = (⟨i.val + 1, hi⟩ : Fin (k + 1)).val) := by dsimp; omega
            have h3' : (idx.succAbove x).val = (⟨i.val + 1, hi⟩ : Fin (k + 1)).val + 1 := by dsimp; omega
            rw [dif_neg h1', dif_neg h2', dif_pos h3', heq_u, currSum_eq_prevSum_add, prevSum_succ]
            have hxi : x = ⟨i.val + 1, hi⟩ := Fin.ext hxeq
            rw [hxi]; ring
          · have h1' : ¬ ((idx.succAbove x).val < (⟨i.val + 1, hi⟩ : Fin (k + 1)).val) := by dsimp; omega
            have h2' : ¬ ((idx.succAbove x).val = (⟨i.val + 1, hi⟩ : Fin (k + 1)).val) := by dsimp; omega
            have h3' : ¬ ((idx.succAbove x).val = (⟨i.val + 1, hi⟩ : Fin (k + 1)).val + 1) := by dsimp; omega
            rw [dif_neg h1', dif_neg h2', dif_neg h3']; exact congrArg t.val (Fin.ext (by dsimp; omega))
  let shared : C(Delta k, PathSpace X x0) :=
    ⟨fun w => prismCell x0 u i (stdSimplex.map face w),
      (prismCell x0 u i).continuous.comp (stdSimplex.continuous_map face)⟩
  have hshared2 : (⟨fun w => prismCell x0 u ⟨i.val + 1, hi⟩ (stdSimplex.map face w),
      (prismCell x0 u ⟨i.val + 1, hi⟩).continuous.comp (stdSimplex.continuous_map face)⟩ :
      C(Delta k, PathSpace X x0)) = shared :=
    ContinuousMap.ext fun w => by
      change pathContract x0 ((prismMap ⟨i.val + 1, hi⟩ (stdSimplex.map face w)).1,
        u (prismMap ⟨i.val + 1, hi⟩ (stdSimplex.map face w)).2) =
        pathContract x0 ((prismMap i (stdSimplex.map face w)).1,
          u (prismMap i (stdSimplex.map face w)).2)
      rw [hmap_eq w]
  have hleft : Quot.mk (SingRel (PathSpace X x0)) ⟨k, shared, t⟩ =
      Quot.mk (SingRel (PathSpace X x0)) ⟨k + 1, prismCell x0 u i, prismCoords i t s h1⟩ := by
    rw [← hcoords i h1 (Or.inl rfl)]
    exact Quot.sound ⟨k, k + 1, face, prismCell x0 u i, t, rfl, rfl⟩
  have hright : Quot.mk (SingRel (PathSpace X x0)) ⟨k, shared, t⟩ =
      Quot.mk (SingRel (PathSpace X x0)) ⟨k + 1, prismCell x0 u ⟨i.val + 1, hi⟩, prismCoords ⟨i.val + 1, hi⟩ t s h2⟩ := by
    rw [← hcoords ⟨i.val + 1, hi⟩ h2 (Or.inr rfl)]
    refine Quot.sound ⟨k, k + 1, face, prismCell x0 u ⟨i.val + 1, hi⟩, t, ?_, rfl⟩
    exact congrArg (fun v : C(Delta k, PathSpace X x0) => (⟨k, v, t⟩ : SingCells (PathSpace X x0))) hshared2.symm
  exact hleft.symm.trans hright

private lemma prism_slot_indep {X : Type} [TopologicalSpace X] (x0 : X) {k : ℕ}
    (u : C(Delta k, PathSpace X x0)) (t : Delta k) (s : I)
    (i j : Fin (k + 1))
    (hi : prevSum t i ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t i)
    (hj : prevSum t j ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t j) :
    Quot.mk (SingRel (PathSpace X x0)) ⟨k + 1, prismCell x0 u i, prismCoords i t s hi⟩ =
      Quot.mk (SingRel (PathSpace X x0)) ⟨k + 1, prismCell x0 u j, prismCoords j t s hj⟩ := by
  have haux : ∀ (d : ℕ) (a b : Fin (k + 1))
      (ha : prevSum t a ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t a)
      (hb : prevSum t b ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t b),
      b.val - a.val = d → a.val ≤ b.val →
      Quot.mk (SingRel (PathSpace X x0)) ⟨k + 1, prismCell x0 u a, prismCoords a t s ha⟩ =
        Quot.mk (SingRel (PathSpace X x0)) ⟨k + 1, prismCell x0 u b, prismCoords b t s hb⟩ := by
    intro d
    induction d with
    | zero =>
      intro a b ha hb hdiff hle
      have hab : a = b := Fin.ext (by omega)
      subst hab; rfl
    | succ d ih =>
      intro a b ha hb hdiff hle
      have hlt : a.val + 1 < k + 1 := by omega
      let a' : Fin (k + 1) := ⟨a.val + 1, hlt⟩
      have ha' : prevSum t a' ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t a' := by
        constructor
        · rw [prevSum_succ]
          have h1 : currSum t a ≤ prevSum t b := currSum_le_prevSum t (by omega)
          linarith [hb.1]
        · have h2 : currSum t a ≤ currSum t a' := currSum_mono t (by dsimp [a']; omega)
          linarith [ha.2]
      exact (prism_adj_eq x0 u a hlt t s ha ha').trans (ih a' b ha' hb (by dsimp [a']; omega) (by dsimp [a']; omega))
  by_cases hle : i.val ≤ j.val
  · exact haux (j.val - i.val) i j hi hj rfl hle
  · exact (haux (i.val - j.val) j i hj hi rfl (by omega)).symm

private def prismEval {X : Type} [TopologicalSpace X] (x0 : X)
    (c : SingCells (PathSpace X x0)) (s : I) : Quot (SingRel (PathSpace X x0)) :=
  let h := exists_prism_slot c.2.2 s
  Quot.mk (SingRel (PathSpace X x0)) ⟨c.1 + 1, prismCell x0 c.2.1 h.choose, prismCoords h.choose c.2.2 s h.choose_spec⟩

private lemma prismEval_eq {X : Type} [TopologicalSpace X] (x0 : X) {k : ℕ}
    (u : C(Delta k, PathSpace X x0)) (t : Delta k) (s : I) (i : Fin (k + 1))
    (hi : prevSum t i ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t i) :
    prismEval x0 ⟨k, u, t⟩ s =
      Quot.mk (SingRel (PathSpace X x0)) ⟨k + 1, prismCell x0 u i, prismCoords i t s hi⟩ :=
  prism_slot_indep x0 u t s _ i _ hi

private lemma continuous_prismEval_cell {X : Type} [TopologicalSpace X] (x0 : X) {k : ℕ}
    (u : C(Delta k, PathSpace X x0)) :
    Continuous (fun p : Delta k × I => prismEval x0 ⟨k, u, p.1⟩ p.2) := by
  let S : Fin (k + 1) → Set (Delta k × I) := fun i =>
    {p | prevSum p.1 i ≤ 1 - (p.2 : ℝ) ∧ 1 - (p.2 : ℝ) ≤ currSum p.1 i}
  have hclosed : ∀ i, IsClosed (S i) := fun i =>
    (isClosed_le (continuous_prevSum i |>.comp continuous_fst)
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).inter
    (isClosed_le (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
      (continuous_currSum i |>.comp continuous_fst))
  have hcover : (⋃ i : Fin (k + 1), S i) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact exists_prism_slot p.1 p.2
  have hcontOn : ∀ i, ContinuousOn (fun p : Delta k × I => prismEval x0 ⟨k, u, p.1⟩ p.2) (S i) := by
    intro i
    let rawMap : Delta k × I → Fin (k + 2) → ℝ := fun p j => prismCoordsRaw i p.1 p.2 j
    have hraw_cont : Continuous rawMap := by
      refine continuous_pi fun j => ?_
      unfold rawMap prismCoordsRaw
      split_ifs
      · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
      · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).sub
          ((continuous_prevSum i).comp continuous_fst)
      · exact ((continuous_currSum i).comp continuous_fst).sub
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
      · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
    have hsub_cont : Continuous (fun p : S i => prismCoords i p.1.1 p.1.2 p.2) :=
      Continuous.subtype_mk (hraw_cont.comp continuous_subtype_val) _
    have hq_cont : Continuous (fun p : S i =>
        Quot.mk (SingRel (PathSpace X x0)) ⟨k + 1, prismCell x0 u i, prismCoords i p.1.1 p.1.2 p.2⟩) :=
      continuous_quot_mk.comp (continuous_sigmaMk.comp ((continuous_sigmaMk (i := prismCell x0 u i)).comp hsub_cont))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hq_cont.congr fun p => (prismEval_eq x0 u p.1.1 p.1.2 i p.2).symm
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : (fun p : Delta k × I => prismEval x0 ⟨k, u, p.1⟩ p.2) ⁻¹' C =
      ⋃ i : Fin (k + 1), ((Subtype.val : S i → Delta k × I) ''
        ((fun p : S i => prismEval x0 ⟨k, u, p.1.1⟩ p.1.2) ⁻¹' C)) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Subtype.exists]
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := exists_prism_slot p.1 p.2
      exact ⟨i, p, hi, hp, rfl⟩
    · rintro ⟨i, p', _, hp', rfl⟩
      exact hp'
  rw [hpre]
  refine isClosed_iUnion_of_finite fun i => ?_
  have hcont_i : Continuous (fun p : S i => prismEval x0 ⟨k, u, p.1.1⟩ p.1.2) :=
    continuousOn_iff_continuous_domRestrict.mp (hcontOn i)
  exact (hclosed i).isClosedMap_subtype_val _ (hC.preimage hcont_i)

private lemma prismEval_respects {X : Type} [TopologicalSpace X] (x0 : X)
    {a b : SingCells (PathSpace X x0)} (hab : SingRel (PathSpace X x0) a b) (s : I) :
    prismEval x0 a s = prismEval x0 b s := by
  rcases hab with ⟨m, k, f, u, t, rfl, rfl⟩
  let u' : C(Delta m, PathSpace X x0) :=
    ⟨fun y => u (stdSimplex.map f y), u.continuous.comp (stdSimplex.continuous_map f)⟩
  obtain ⟨i, hi⟩ := exists_prism_slot t s
  let t' := stdSimplex.map f t
  have hprev_le : prevSum t' (f i) ≤ prevSum t i := by
    unfold prevSum
    have h1 : ∑ b ∈ Finset.univ.filter (fun b : Fin (k + 1) => b.val < (f i).val), t'.val b =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => (f a).val < (f i).val), t.val a := by
      simp_rw [show ∀ b, t'.val b = ∑ a ∈ Finset.univ.filter (fun a => f a = b), t.val a from
        fun b => FunOnFinite.linearMap_apply_apply ℝ ℝ f t.val b]
      rw [← Finset.sum_biUnion]
      · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨b, hb, hfa⟩ => hfa.symm ▸ hb, fun h => ⟨f a, h, rfl⟩⟩
      · intro b1 _ b2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro a ha1 ha2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
        exact hne (ha1.symm.trans ha2)
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => t.property.1 a)
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    by_contra hge
    have hle : i ≤ a := Fin.le_iff_val_le_val.mpr (by omega)
    have hfle : (f i).val ≤ (f a).val := Fin.le_iff_val_le_val.mp (f.monotone hle)
    omega
  have hcurr_ge : currSum t i ≤ currSum t' (f i) := by
    unfold currSum
    have h1 : ∑ b ∈ Finset.univ.filter (fun b : Fin (k + 1) => b.val ≤ (f i).val), t'.val b =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => (f a).val ≤ (f i).val), t.val a := by
      simp_rw [show ∀ b, t'.val b = ∑ a ∈ Finset.univ.filter (fun a => f a = b), t.val a from
        fun b => FunOnFinite.linearMap_apply_apply ℝ ℝ f t.val b]
      rw [← Finset.sum_biUnion]
      · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨b, hb, hfa⟩ => hfa.symm ▸ hb, fun h => ⟨f a, h, rfl⟩⟩
      · intro b1 _ b2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro a ha1 ha2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
        exact hne (ha1.symm.trans ha2)
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => t.property.1 a)
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Fin.le_iff_val_le_val.mp (f.monotone (Fin.le_iff_val_le_val.mpr ha))
  have hfi : prevSum t' (f i) ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t' (f i) :=
    ⟨hprev_le.trans hi.1, hi.2.trans hcurr_ge⟩
  rw [prismEval_eq x0 u' t s i hi, prismEval_eq x0 u t' s (f i) hfi]
  let fp : Fin (m + 2) →o Fin (k + 2) :=
    ⟨fun j => if h : j.val ≤ i.val then (f ⟨j.val, by omega⟩).castSucc
              else (f ⟨j.val - 1, by omega⟩).succ,
     by
       intro a b hab
       change a.val ≤ b.val at hab
       simp only [Fin.le_iff_val_le_val]
       split_ifs with ha hb hb
       · exact Fin.le_iff_val_le_val.mp (f.monotone (Fin.le_iff_val_le_val.mpr hab))
       · have h1 : (f ⟨a.val, by omega⟩).val ≤ (f ⟨b.val - 1, by omega⟩).val :=
           Fin.le_iff_val_le_val.mp (f.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
         dsimp; omega
       · omega
       · have h1 : (f ⟨a.val - 1, by omega⟩).val ≤ (f ⟨b.val - 1, by omega⟩).val :=
           Fin.le_iff_val_le_val.mp (f.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
         dsimp; omega⟩
  have hfp_le_val : ∀ (j : Fin (m + 2)) (hj : j.val ≤ i.val),
      (fp j).val = (f ⟨j.val, by omega⟩).val := by
    intro j hj
    change (if h : j.val ≤ i.val then (f ⟨j.val, by omega⟩).castSucc
      else (f ⟨j.val - 1, by omega⟩).succ).val = (f ⟨j.val, by omega⟩).val
    rw [dif_pos hj]; rfl
  have hfp_gt_val : ∀ (j : Fin (m + 2)) (hj : i.val < j.val),
      (fp j).val = (f ⟨j.val - 1, by omega⟩).val + 1 := by
    intro j hj
    change (if h : j.val ≤ i.val then (f ⟨j.val, by omega⟩).castSucc
      else (f ⟨j.val - 1, by omega⟩).succ).val = (f ⟨j.val - 1, by omega⟩).val + 1
    rw [dif_neg (by omega)]; rfl
  have hfp_gt : ∀ j : Fin (m + 2), (f i).val < (fp j).val ↔ i.val < j.val := by
    intro j
    by_cases h : j.val ≤ i.val
    · rw [hfp_le_val j h]
      have hle : (f ⟨j.val, by omega⟩).val ≤ (f i).val :=
        Fin.le_iff_val_le_val.mp (f.monotone (Fin.le_iff_val_le_val.mpr h))
      omega
    · rw [hfp_gt_val j (by omega)]
      have hge : (f i).val ≤ (f ⟨j.val - 1, by omega⟩).val :=
        Fin.le_iff_val_le_val.mp (f.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
      omega
  have hcell : (⟨fun w => prismCell x0 u (f i) (stdSimplex.map fp w),
      (prismCell x0 u (f i)).continuous.comp (stdSimplex.continuous_map fp)⟩ :
      C(Delta (m + 1), PathSpace X x0)) = prismCell x0 u' i := by
    apply ContinuousMap.ext; intro w
    have hS : prismS (f i) (stdSimplex.map fp w) = prismS i w := by
      apply Subtype.ext
      change ∑ b ∈ Finset.univ.filter (fun b : Fin (k + 2) => (f i).val < b.val),
          FunOnFinite.linearMap ℝ ℝ fp w.val b =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i.val < j.val), w.val j
      simp_rw [FunOnFinite.linearMap_apply_apply]
      rw [← Finset.sum_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨b, hb, hfj⟩ => (hfp_gt j).mp (hfj.symm ▸ hb),
               fun h => ⟨fp j, (hfp_gt j).mpr h, rfl⟩⟩
      · intro b1 _ b2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        exact hne (hj1.symm.trans hj2)
    have hP : stdSimplex.map (prismPred (f i)) (stdSimplex.map fp w) =
        stdSimplex.map f (stdSimplex.map (prismPred i) w) := by
      rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
      congr 1; ext j
      change (prismPred (f i) (fp j)).val = (f (prismPred i j)).val
      unfold prismPred
      by_cases hj : j.val ≤ i.val
      · have hfj := hfp_le_val j hj
        have hle : (fp j).val ≤ (f i).val := by
          rw [hfj]
          exact Fin.le_iff_val_le_val.mp (f.monotone (Fin.le_iff_val_le_val.mpr hj))
        change (if h : (fp j).val ≤ (f i).val then (⟨(fp j).val, _⟩ : Fin (k + 1)) else _).val =
          (f (if h : j.val ≤ i.val then ⟨j.val, _⟩ else _)).val
        rw [dif_pos hle, dif_pos hj]
        exact hfj
      · have hfj := hfp_gt_val j (by omega)
        have hge : (f i).val ≤ (f ⟨j.val - 1, by omega⟩).val :=
          Fin.le_iff_val_le_val.mp (f.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
        have hnot : ¬ ((fp j).val ≤ (f i).val) := by omega
        change (if h : (fp j).val ≤ (f i).val then (⟨(fp j).val, _⟩ : Fin (k + 1)) else _).val =
          (f (if h : j.val ≤ i.val then ⟨j.val, _⟩ else _)).val
        rw [dif_neg hnot, dif_neg hj]
        dsimp; omega
    change pathContract x0 (prismS (f i) (stdSimplex.map fp w),
        u (stdSimplex.map (prismPred (f i)) (stdSimplex.map fp w))) =
      pathContract x0 (prismS i w, u (stdSimplex.map f (stdSimplex.map (prismPred i) w)))
    rw [hS, hP]
  have hmap_coords : stdSimplex.map fp (prismCoords i t s hi) = prismCoords (f i) t' s hfi := by
    apply Subtype.ext; ext b
    change FunOnFinite.linearMap ℝ ℝ fp (prismCoordsRaw i t s) b = prismCoordsRaw (f i) t' s b
    rw [FunOnFinite.linearMap_apply_apply]
    by_cases hb1 : b.val < (f i).val
    · have hrhs : prismCoordsRaw (f i) t' s b = t'.val ⟨b.val, by omega⟩ := by
        unfold prismCoordsRaw; rw [dif_pos hb1]
      rw [hrhs]
      change _ = FunOnFinite.linearMap ℝ ℝ f t.val ⟨b.val, by omega⟩
      rw [FunOnFinite.linearMap_apply_apply]
      refine Finset.sum_bij (fun j hj => ⟨j.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hnotgt : ¬ (i.val < j.val) := by
            intro hgt; have := (hfp_gt j).mpr hgt; rw [hj] at this; omega
          omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hle : j.val ≤ i.val := by
          by_contra hgt; have := (hfp_gt j).mpr (by omega); rw [hj] at this; omega
        have hfj := hfp_le_val j hle
        ext; dsimp; rw [← hfj, hj]
      · intro a _ b' _ hab
        have hval := congrArg Fin.val hab; dsimp at hval; exact Fin.ext hval
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have halt : a.val < i.val := by
          by_contra hge
          have hfle : (f i).val ≤ (f a).val :=
            Fin.le_iff_val_le_val.mp (f.monotone (show i ≤ a from Fin.le_iff_val_le_val.mpr (by omega)))
          have hfa := congrArg Fin.val ha; dsimp at hfa; omega
        refine ⟨⟨a.val, by omega⟩, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext
        rw [hfp_le_val ⟨a.val, by omega⟩ (by dsimp; omega)]
        exact congrArg Fin.val ha
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hle : j.val ≤ i.val := by
          by_contra hgt; have := (hfp_gt j).mpr (by omega); rw [hj] at this; omega
        have hlt : j.val < i.val := by
          by_contra heq
          have hji : (⟨j.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
          have hfj : (fp j).val = (f i).val := by rw [hfp_le_val j hle, hji]
          rw [hj] at hfj; omega
        unfold prismCoordsRaw; rw [dif_pos hlt]
    · by_cases hb2 : b.val = (f i).val
      · have hrhs : prismCoordsRaw (f i) t' s b = (1 - (s : ℝ)) - prevSum t' (f i) := by
          unfold prismCoordsRaw; rw [dif_neg hb1, dif_pos hb2]
        rw [hrhs]
        let j0 : Fin (m + 2) := ⟨i.val, by omega⟩
        have hj0_val : j0.val = i.val := rfl
        have hj0_mem : j0 ∈ Finset.univ.filter (fun j : Fin (m + 2) => fp j = b) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext
          rw [hfp_le_val j0 (by rw [hj0_val])]
          have hi' : (⟨j0.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext hj0_val
          rw [hi']; exact hb2.symm
        rw [← Finset.add_sum_erase _ _ hj0_mem]
        have hv0 : prismCoordsRaw i t s j0 = (1 - (s : ℝ)) - prevSum t i := by
          unfold prismCoordsRaw; rw [dif_neg (by rw [hj0_val]; omega), dif_pos hj0_val]
        rw [hv0]
        have herase : ∑ j ∈ (Finset.univ.filter (fun j : Fin (m + 2) => fp j = b)).erase j0,
            prismCoordsRaw i t s j =
            ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => a.val < i.val ∧ f a = f i), t.val a := by
          refine Finset.sum_bij (fun j hj => ⟨j.val, by
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hle : j.val ≤ i.val := by
                by_contra hgt; have := (hfp_gt j).mpr (by omega); rw [hj.2] at this; omega
              omega⟩) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, hj0_val] at hj ⊢
            have hle : j.val ≤ i.val := by
              by_contra hgt; have := (hfp_gt j).mpr (by omega); rw [hj.2] at this; omega
            have hfj := hfp_le_val j hle
            exact ⟨by omega, by rw [← hfj, hj.2, hb2]⟩
          · intro a _ b' _ hab
            have hval := congrArg Fin.val hab; dsimp at hval; exact Fin.ext hval
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            refine ⟨⟨a.val, by omega⟩, ?_, by ext; rfl⟩
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, hj0_val]
            refine ⟨by omega, ?_⟩
            rw [hfp_le_val ⟨a.val, by omega⟩ (by dsimp; omega)]
            exact (congrArg Fin.val ha.2).trans hb2.symm
          · intro j hj
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, hj0_val] at hj
            have hle : j.val ≤ i.val := by
              by_contra hgt; have := (hfp_gt j).mpr (by omega); rw [hj.2] at this; omega
            have hlt : j.val < i.val := by omega
            unfold prismCoordsRaw; rw [dif_pos hlt]
        rw [herase]
        have hsplit : prevSum t i = prevSum t' (f i) +
            ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => a.val < i.val ∧ f a = f i), t.val a := by
          unfold prevSum
          have h1 : ∑ b' ∈ Finset.univ.filter (fun b' : Fin (k + 1) => b'.val < (f i).val), t'.val b' =
              ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => a.val < i.val ∧ (f a).val < (f i).val), t.val a := by
            simp_rw [show ∀ b', t'.val b' = ∑ a ∈ Finset.univ.filter (fun a => f a = b'), t.val a from
              fun b' => FunOnFinite.linearMap_apply_apply ℝ ℝ f t.val b']
            rw [← Finset.sum_biUnion]
            · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨b', hb', hfa⟩
                have halt : a.val < i.val := by
                  by_contra hge
                  have := Fin.le_iff_val_le_val.mp (f.monotone (show i ≤ a from Fin.le_iff_val_le_val.mpr (by omega)))
                  rw [hfa] at this; omega
                exact ⟨halt, hfa.symm ▸ hb'⟩
              · rintro ⟨_, hlt⟩; exact ⟨f a, hlt, rfl⟩
            · intro b1 _ b2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro a ha1 ha2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
              exact hne (ha1.symm.trans ha2)
          rw [h1, ← Finset.sum_union]
          · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
            constructor
            · intro halt
              have hle := Fin.le_iff_val_le_val.mp (f.monotone (show a ≤ i from Fin.le_iff_val_le_val.mpr (le_of_lt halt)))
              by_cases hlt : (f a).val < (f i).val
              · exact Or.inl ⟨halt, hlt⟩
              · exact Or.inr ⟨halt, by omega⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · rw [Finset.disjoint_left]; intro a ha1 ha2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at ha1 ha2
            omega
        linarith
      · by_cases hb3 : b.val = (f i).val + 1
        · have hrhs : prismCoordsRaw (f i) t' s b = currSum t' (f i) - (1 - (s : ℝ)) := by
            unfold prismCoordsRaw; rw [dif_neg hb1, dif_neg hb2, dif_pos hb3]
          rw [hrhs]
          let j1 : Fin (m + 2) := ⟨i.val + 1, by omega⟩
          have hj1_val : j1.val = i.val + 1 := rfl
          have hj1_mem : j1 ∈ Finset.univ.filter (fun j : Fin (m + 2) => fp j = b) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            ext
            rw [hfp_gt_val j1 (by rw [hj1_val]; omega)]
            have hi' : (⟨j1.val - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp [hj1_val])
            rw [hi']; omega
          rw [← Finset.add_sum_erase _ _ hj1_mem]
          have hv1 : prismCoordsRaw i t s j1 = currSum t i - (1 - (s : ℝ)) := by
            unfold prismCoordsRaw
            rw [dif_neg (by rw [hj1_val]; omega), dif_neg (by rw [hj1_val]; omega), dif_pos hj1_val]
          rw [hv1]
          have herase : ∑ j ∈ (Finset.univ.filter (fun j : Fin (m + 2) => fp j = b)).erase j1,
              prismCoordsRaw i t s j =
              ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => i.val < a.val ∧ f a = f i), t.val a := by
            refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by
                simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                omega⟩) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, hj1_val] at hj ⊢
              have hgt : i.val < j.val := (hfp_gt j).mp (by rw [hj.2]; omega)
              have hfj := hfp_gt_val j hgt
              exact ⟨by omega, by omega⟩
            · intro a ha b' hb' hab
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
              have hga : i.val < a.val := (hfp_gt a).mp (by rw [ha.2]; omega)
              have hgb : i.val < b'.val := (hfp_gt b').mp (by rw [hb'.2]; omega)
              have hval := congrArg Fin.val hab; dsimp at hval; ext; omega
            · intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              refine ⟨⟨a.val + 1, by omega⟩, ?_, by ext; simp⟩
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, hj1_val]
              refine ⟨by omega, ?_⟩
              rw [hfp_gt_val ⟨a.val + 1, by omega⟩ (by dsimp; omega)]
              have ha' : (⟨a.val + 1 - 1, by omega⟩ : Fin (m + 1)) = a := Fin.ext (by simp)
              rw [ha']
              have hfa := congrArg Fin.val ha.2; omega
            · intro j hj
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, hj1_val] at hj
              have hgt : i.val < j.val := (hfp_gt j).mp (by rw [hj.2]; omega)
              unfold prismCoordsRaw
              rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          rw [herase]
          have hsplit : currSum t' (f i) = currSum t i +
              ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => i.val < a.val ∧ f a = f i), t.val a := by
            unfold currSum
            have h1 : ∑ b' ∈ Finset.univ.filter (fun b' : Fin (k + 1) => b'.val ≤ (f i).val), t'.val b' =
                ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => (f a).val ≤ (f i).val), t.val a := by
              simp_rw [show ∀ b', t'.val b' = ∑ a ∈ Finset.univ.filter (fun a => f a = b'), t.val a from
                fun b' => FunOnFinite.linearMap_apply_apply ℝ ℝ f t.val b']
              rw [← Finset.sum_biUnion]
              · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨b', hb', hfa⟩ => hfa.symm ▸ hb', fun h => ⟨f a, h, rfl⟩⟩
              · intro b1 _ b2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro a ha1 ha2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
                exact hne (ha1.symm.trans ha2)
            rw [h1, ← Finset.sum_union]
            · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
              constructor
              · intro hfle
                by_cases hale : a.val ≤ i.val
                · exact Or.inl hale
                · have hge : (f i).val ≤ (f a).val :=
                    Fin.le_iff_val_le_val.mp (f.monotone (show i ≤ a from Fin.le_iff_val_le_val.mpr (by omega)))
                  exact Or.inr ⟨by omega, by omega⟩
              · rintro (hale | ⟨_, hfeq⟩)
                · exact Fin.le_iff_val_le_val.mp (f.monotone (Fin.le_iff_val_le_val.mpr hale))
                · omega
            · rw [Finset.disjoint_left]; intro a ha1 ha2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
              omega
          linarith
        · unfold prismCoordsRaw
          rw [dif_neg hb1, dif_neg hb2, dif_neg hb3]
          change _ = FunOnFinite.linearMap ℝ ℝ f t.val ⟨b.val - 1, by omega⟩
          rw [FunOnFinite.linearMap_apply_apply]
          refine Finset.sum_bij (fun j _ => ⟨j.val - 1, by omega⟩) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hgt : i.val < j.val := (hfp_gt j).mp (by rw [hj]; omega)
            have hfj : (fp j).val = (f ⟨j.val - 1, by omega⟩).val + 1 := by
              change (if h : j.val ≤ i.val then (f ⟨j.val, by omega⟩).castSucc
                else (f ⟨j.val - 1, by omega⟩).succ).val = (f ⟨j.val - 1, by omega⟩).val + 1
              rw [dif_neg (by omega)]; rfl
            ext; dsimp; omega
          · intro a ha b' hb' hab
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
            have hga : i.val < a.val := (hfp_gt a).mp (by rw [ha]; omega)
            have hgb : i.val < b'.val := (hfp_gt b').mp (by rw [hb']; omega)
            have hval := congrArg Fin.val hab; dsimp at hval; ext; omega
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            have hgt : i.val < a.val := by
              by_contra hle
              have hle' : a ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
              have hfle := Fin.le_iff_val_le_val.mp (f.monotone hle')
              have hfa := congrArg Fin.val ha; dsimp at hfa; omega
            refine ⟨⟨a.val + 1, by omega⟩, ?_, by ext; simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            ext
            change (if h : a.val + 1 ≤ i.val then (f ⟨a.val + 1, by omega⟩).castSucc
              else (f ⟨a.val + 1 - 1, by omega⟩).succ).val = b.val
            rw [dif_neg (by omega)]
            have ha' : (⟨a.val + 1 - 1, by omega⟩ : Fin (m + 1)) = a := Fin.ext (by simp)
            rw [ha']
            have hfa := congrArg Fin.val ha; dsimp at hfa ⊢; omega
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hgt : i.val < j.val := (hfp_gt j).mp (by rw [hj]; omega)
            have hgt1 : i.val + 1 < j.val := by
              by_contra hle
              have hjeq : j.val - 1 = i.val := by omega
              have hfj : (fp j).val = (f i).val + 1 := by
                change (if h : j.val ≤ i.val then (f ⟨j.val, by omega⟩).castSucc
                  else (f ⟨j.val - 1, by omega⟩).succ).val = (f i).val + 1
                rw [dif_neg (by omega)]
                have hji : (⟨j.val - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext hjeq
                rw [hji]; rfl
              rw [hj] at hfj; omega
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  rw [← hmap_coords]
  refine Quot.sound ⟨m + 1, k + 1, fp, prismCell x0 u (f i), prismCoords i t s hi, ?_, rfl⟩
  exact congrArg (fun v : C(Delta (m + 1), PathSpace X x0) =>
    (⟨m + 1, v, prismCoords i t s hi⟩ : SingCells (PathSpace X x0))) hcell.symm

private lemma prismEval_zero {X : Type} [TopologicalSpace X] (x0 : X)
    (c : SingCells (PathSpace X x0)) :
    prismEval x0 c 0 = Quot.mk (SingRel (PathSpace X x0)) c := by
  rcases c with ⟨k, u, t⟩
  have hlast : prevSum t (Fin.last k) ≤ 1 - ((0 : I) : ℝ) ∧ 1 - ((0 : I) : ℝ) ≤ currSum t (Fin.last k) := by
    rw [currSum_last]
    have hprev : prevSum t (Fin.last k) ≤ 1 := by
      have := currSum_eq_prevSum_add t (Fin.last k)
      rw [currSum_last] at this
      linarith [t.property.1 (Fin.last k)]
    change prevSum t (Fin.last k) ≤ 1 - (0 : ℝ) ∧ 1 - (0 : ℝ) ≤ 1
    exact ⟨by linarith, by norm_num⟩
  rw [prismEval_eq x0 u t 0 (Fin.last k) hlast]
  let face : Fin (k + 1) →o Fin (k + 2) := (Fin.succAboveOrderEmb (Fin.last (k + 1))).toOrderHom
  have hface_val : ∀ x : Fin (k + 1), (face x).val = x.val := fun x => by
    change ((Fin.last (k + 1)).succAbove x).val = x.val
    rw [Fin.succAbove_last]; rfl
  have hcell : (⟨fun w => prismCell x0 u (Fin.last k) (stdSimplex.map face w),
      (prismCell x0 u (Fin.last k)).continuous.comp (stdSimplex.continuous_map face)⟩ :
      C(Delta k, PathSpace X x0)) = u := by
    apply ContinuousMap.ext; intro w
    have hS0 : prismS (Fin.last k) (stdSimplex.map face w) = 0 := by
      apply Subtype.ext
      change ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => k < j.val),
          FunOnFinite.linearMap ℝ ℝ face w.val j = 0
      apply Finset.sum_eq_zero; intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [FunOnFinite.linearMap_apply_apply]
      apply Finset.sum_eq_zero; intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have := hface_val x; rw [hx] at this; omega
    have hPid : stdSimplex.map (prismPred (Fin.last k)) (stdSimplex.map face w) = w := by
      rw [stdSimplex.map_comp_apply]
      have hid : (prismPred (Fin.last k) : Fin (k + 2) → Fin (k + 1)) ∘ face = id := by
        ext x
        change (if h : (face x).val ≤ (Fin.last k).val then (⟨(face x).val, Nat.lt_of_le_of_lt h (Fin.last k).isLt⟩ : Fin (k + 1))
          else ⟨(face x).val - 1, by omega⟩).val = x.val
        rw [dif_pos (by rw [hface_val]; exact Nat.le_of_lt_succ x.isLt)]
        exact hface_val x
      rw [hid, stdSimplex.map_id_apply]
    change pathContract x0 (prismS (Fin.last k) (stdSimplex.map face w),
      u (stdSimplex.map (prismPred (Fin.last k)) (stdSimplex.map face w))) = u w
    rw [hS0, hPid, pathContract_zero]
  have hcoords : stdSimplex.map face t = prismCoords (Fin.last k) t 0 hlast := by
    apply Subtype.ext; ext j
    change FunOnFinite.linearMap ℝ ℝ face t.val j = prismCoordsRaw (Fin.last k) t 0 j
    rw [FunOnFinite.linearMap_apply_apply]
    by_cases hjeq : j = Fin.last (k + 1)
    · subst hjeq
      have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) => face x = Fin.last (k + 1)), t.val x = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact absurd hx ((Fin.last (k + 1)).succAbove_ne x)
      rw [h0]; unfold prismCoordsRaw
      rw [dif_neg (by simp), dif_neg (by simp), dif_pos (by simp), currSum_last]; norm_num
    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hjeq
      have hfilt : Finset.univ.filter (fun y : Fin (k + 1) => face y = (Fin.last (k + 1)).succAbove x) = {x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact (Fin.last (k + 1)).succAbove_right_injective.eq_iff
      rw [hfilt, Finset.sum_singleton]
      have hval : ((Fin.last (k + 1)).succAbove x).val = x.val := by rw [Fin.succAbove_last]; rfl
      unfold prismCoordsRaw
      by_cases hxlt : x.val < k
      · rw [dif_pos (by simp [hxlt])]; exact congrArg t.val (Fin.ext hval.symm)
      · have hxk : x = Fin.last k := Fin.ext (by dsimp; omega)
        rw [dif_neg (by simp [hxlt]), dif_pos (by simp [hxk]), hxk]
        have := currSum_eq_prevSum_add t (Fin.last k)
        rw [currSum_last] at this
        change t.val (Fin.last k) = 1 - (0 : ℝ) - prevSum t (Fin.last k)
        linarith
  rw [← hcoords]
  exact (Quot.sound ⟨k, k + 1, face, prismCell x0 u (Fin.last k), t,
    congrArg (fun v : C(Delta k, PathSpace X x0) => (⟨k, v, t⟩ : SingCells (PathSpace X x0))) hcell.symm,
    rfl⟩).symm

private lemma prismEval_one {X : Type} [TopologicalSpace X] (x0 : X)
    (c : SingCells (PathSpace X x0)) :
    prismEval x0 c 1 = Quot.mk (SingRel (PathSpace X x0)) ⟨0, ContinuousMap.const _ ⟨ContinuousMap.const I x0, rfl⟩, t0⟩ := by
  rcases c with ⟨k, u, t⟩
  have hzero : prevSum t 0 ≤ 1 - ((1 : I) : ℝ) ∧ 1 - ((1 : I) : ℝ) ≤ currSum t 0 := by
    rw [prevSum_zero, currSum_eq_prevSum_add, prevSum_zero, zero_add]
    change (0 : ℝ) ≤ 1 - (1 : ℝ) ∧ 1 - (1 : ℝ) ≤ t.val 0
    exact ⟨by norm_num, by linarith [t.property.1 0]⟩
  rw [prismEval_eq x0 u t 1 0 hzero]
  let face : Fin (k + 1) →o Fin (k + 2) := (Fin.succAboveOrderEmb (0 : Fin (k + 2))).toOrderHom
  have hface_val : ∀ x : Fin (k + 1), (face x).val = x.val + 1 := fun x => by
    change ((0 : Fin (k + 2)).succAbove x).val = x.val + 1
    rw [Fin.succAbove_zero]; rfl
  have hcell : (⟨fun w => prismCell x0 u 0 (stdSimplex.map face w),
      (prismCell x0 u 0).continuous.comp (stdSimplex.continuous_map face)⟩ :
      C(Delta k, PathSpace X x0)) = ContinuousMap.const _ ⟨ContinuousMap.const I x0, rfl⟩ := by
    apply ContinuousMap.ext; intro w
    have hS1 : prismS (0 : Fin (k + 1)) (stdSimplex.map face w) = 1 := by
      apply Subtype.ext
      change ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => 0 < j.val),
          FunOnFinite.linearMap ℝ ℝ face w.val j = 1
      have h0 : FunOnFinite.linearMap ℝ ℝ face w.val 0 = 0 := by
        rw [FunOnFinite.linearMap_apply_apply]
        apply Finset.sum_eq_zero; intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact absurd hx ((0 : Fin (k + 2)).succAbove_ne x)
      have hfilt : Finset.univ.filter (fun j : Fin (k + 2) => 0 < j.val) = Finset.univ.erase 0 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq, Fin.ext_iff, Fin.val_zero]
        exact Nat.pos_iff_ne_zero
      rw [hfilt]
      have hsum := Finset.add_sum_erase Finset.univ (fun j => (stdSimplex.map face w).val j) (Finset.mem_univ 0)
      rw [(stdSimplex.map face w).property.2] at hsum
      have hsum' : (stdSimplex.map face w).val 0 +
          ∑ j ∈ Finset.univ.erase 0, FunOnFinite.linearMap ℝ ℝ face w.val j = 1 := hsum
      have h0' : (stdSimplex.map face w).val 0 = 0 := h0
      linarith
    change pathContract x0 (prismS 0 (stdSimplex.map face w), _) = _
    rw [hS1, pathContract_one]
    rfl
  have hcoords : stdSimplex.map face t = prismCoords 0 t 1 hzero := by
    apply Subtype.ext; ext j
    change FunOnFinite.linearMap ℝ ℝ face t.val j = prismCoordsRaw 0 t 1 j
    rw [FunOnFinite.linearMap_apply_apply]
    by_cases hjeq : j = 0
    · subst hjeq
      have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) => face x = 0), t.val x = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact absurd hx ((0 : Fin (k + 2)).succAbove_ne x)
      rw [h0]; unfold prismCoordsRaw
      rw [dif_neg (by simp), dif_pos (by simp), prevSum_zero]; norm_num
    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hjeq
      have hfilt : Finset.univ.filter (fun y : Fin (k + 1) => face y = (0 : Fin (k + 2)).succAbove x) = {x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact (0 : Fin (k + 2)).succAbove_right_injective.eq_iff
      rw [hfilt, Finset.sum_singleton]
      have hval : ((0 : Fin (k + 2)).succAbove x).val = x.val + 1 := by rw [Fin.succAbove_zero]; rfl
      unfold prismCoordsRaw
      by_cases hx0 : x = 0
      · subst hx0
        rw [dif_neg (by simp), dif_neg (by simp), dif_pos (by simp),
          currSum_eq_prevSum_add, prevSum_zero]
        change t.val 0 = 0 + t.val 0 - (1 - (1 : ℝ))
        ring
      · have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
        rw [dif_neg (by simp), dif_neg (by simp), dif_neg (by simp; omega)]
        exact congrArg t.val (Fin.ext (by simp))
  rw [← hcoords]
  have hstep : Quot.mk (SingRel (PathSpace X x0)) ⟨k + 1, prismCell x0 u 0, stdSimplex.map face t⟩ =
      Quot.mk (SingRel (PathSpace X x0)) ⟨k, ContinuousMap.const _ ⟨ContinuousMap.const I x0, rfl⟩, t⟩ :=
    (Quot.sound ⟨k, k + 1, face, prismCell x0 u 0, t,
      congrArg (fun v : C(Delta k, PathSpace X x0) => (⟨k, v, t⟩ : SingCells (PathSpace X x0))) hcell.symm,
      rfl⟩).symm
  exact hstep.trans (quot_const_eq (⟨ContinuousMap.const I x0, rfl⟩ : PathSpace X x0) t)

private lemma prismEval_base {X : Type} [TopologicalSpace X] (x0 : X) (s : I) :
    prismEval x0 ⟨0, ContinuousMap.const _ ⟨ContinuousMap.const I x0, rfl⟩, t0⟩ s =
      Quot.mk (SingRel (PathSpace X x0)) ⟨0, ContinuousMap.const _ ⟨ContinuousMap.const I x0, rfl⟩, t0⟩ := by
  have h0 : prevSum t0 (0 : Fin 1) ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ currSum t0 (0 : Fin 1) := by
    rw [prevSum_zero, show (0 : Fin 1) = Fin.last 0 from rfl, currSum_last]
    exact ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  rw [prismEval_eq x0 _ t0 s 0 h0]
  have hcell : prismCell x0 (ContinuousMap.const (Delta 0) ⟨ContinuousMap.const I x0, rfl⟩) (0 : Fin 1) =
      ContinuousMap.const _ ⟨ContinuousMap.const I x0, rfl⟩ :=
    ContinuousMap.ext fun w => pathContract_base x0 _
  rw [hcell]
  exact quot_const_eq (⟨ContinuousMap.const I x0, rfl⟩ : PathSpace X x0) _

private lemma continuous_prismEval_slice {X : Type} [TopologicalSpace X] (x0 : X) {k : ℕ}
    (u : C(Delta k, PathSpace X x0)) (t : Delta k) :
    Continuous (fun s : I => prismEval x0 ⟨k, u, t⟩ s) := by
  have h1 : Continuous (fun s : I => (t, s)) :=
    continuous_const.prodMk continuous_id
  exact (continuous_prismEval_cell x0 u).comp (f := fun s : I => (t, s)) h1

private def curriedCell {X : Type} [TopologicalSpace X] (x0 : X) :
    SingCells (PathSpace X x0) → C(I, Quot (SingRel (PathSpace X x0))) :=
  fun c => ⟨fun s => prismEval x0 c s, continuous_prismEval_slice x0 c.2.1 c.2.2⟩

private lemma continuous_curriedCell {X : Type} [TopologicalSpace X] (x0 : X) :
    Continuous (curriedCell x0) := by
  rw [continuous_sigma_iff]
  intro k
  rw [continuous_sigma_iff]
  intro u
  exact ContinuousMap.continuous_of_continuous_uncurry
    (fun t : Delta k => curriedCell x0 ⟨k, u, t⟩) (continuous_prismEval_cell x0 u)

private theorem solve_H1 {X : Type} [TopologicalSpace X] (x0 : X) (n : ℕ)
    (g : GenLoop (Fin n) (Quot (SingRel (PathSpace X x0)))
      (Quot.mk (SingRel (PathSpace X x0)) ⟨0, ContinuousMap.const _ ⟨ContinuousMap.const I x0, rfl⟩, t0⟩)) :
    g.val.HomotopicRel
      (ContinuousMap.const _ (Quot.mk (SingRel (PathSpace X x0))
        ⟨0, ContinuousMap.const _ ⟨ContinuousMap.const I x0, rfl⟩, t0⟩))
      (Cube.boundary (Fin n)) := by
  let PX := PathSpace X x0
  let p0 : PX := ⟨ContinuousMap.const I x0, rfl⟩
  let rP := SingRel PX
  let TP := Quot rP
  let y0P : TP := Quot.mk rP ⟨0, ContinuousMap.const _ p0, t0⟩
  let Hcurried : C(TP, C(I, TP)) :=
    ⟨Quot.lift (curriedCell x0) (fun a b hab => ContinuousMap.ext fun s => prismEval_respects x0 hab s),
      continuous_quot_lift _ (continuous_curriedCell x0)⟩
  let Hunc : C(TP × I, TP) := ContinuousMap.uncurry Hcurried
  let H : C(I × (I^Fin n), TP) :=
    ⟨fun p => Hunc (g.val p.2, p.1),
      Hunc.continuous.comp (f := fun p : I × (I^Fin n) => (g.val p.2, p.1))
        ((g.val.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  refine ⟨{
    toHomotopy := ⟨H, ?_, ?_⟩
    prop' := ?_ }⟩
  · intro t
    change Hunc (g.val t, 0) = g.val t
    refine Quot.inductionOn (g.val t) fun c => prismEval_zero x0 c
  · intro t
    change Hunc (g.val t, 1) = y0P
    refine Quot.inductionOn (g.val t) fun c => prismEval_one x0 c
  · intro s t ht
    have hgbd : g.val t = y0P := GenLoop.boundary g t ht
    change Hunc (g.val t, s) = g.val t
    rw [hgbd]
    exact prismEval_base x0 s

end

end OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1.H1 :=
  fun _ _ x0 n g => OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H1.solve_H1 x0 n g
